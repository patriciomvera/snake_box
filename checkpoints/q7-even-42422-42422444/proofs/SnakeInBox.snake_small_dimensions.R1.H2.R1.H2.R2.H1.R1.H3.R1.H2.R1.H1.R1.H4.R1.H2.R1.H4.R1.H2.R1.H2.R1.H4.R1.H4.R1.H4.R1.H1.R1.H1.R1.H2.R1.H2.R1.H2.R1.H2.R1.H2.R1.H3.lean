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
private def s28050 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900822189115768890) (lf 90117) (lf 90117)) (node (lf 792728653582860428) (lf 128650914381864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724066449) (lf 8634040106774604464200) (lf 114912724066449) (lf 114912724066449)) (node (lf 3080313) (lf 909804095509102604) (lf 3080313) (lf 3080313))) (node (node (lf 112711552868493) (lf 1026938371845161046) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 8855401020266358947884) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 8855473099850629562452) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 127556636950548) (lf 3277089) (lf 3277089))) (node (node (lf 47832447049751) (lf 1026906483658768412) (lf 47832447049751) (lf 47832447049751)) (node (lf 125907840344261) (lf 1026943867054456886) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 91262015406088) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 882809985133166624) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 963864884028997672) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 8855491099955487916090) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 876621) (lf 855780690384781320) (lf 876621) (lf 876621)) (node (lf 963856091224653852) (lf 1044943978355015748) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1204359) (lf 109960223064128) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 7822257251347178405932) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 1080973869785677896) (lf 5704933395) (lf 5704933395)) (node (lf 3326211) (lf 7305793435686459179020) (lf 3326211) (lf 3326211))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244511) (lf 8634112148975479734316) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843357) (lf 1035945570093285462) (lf 1843357) (lf 1843357)) (node (lf 3260715) (lf 936838887815544854) (lf 3260715) (lf 3260715))) (node (node (lf 120409073868947) (lf 963856087936139292) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 981886979388473402) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 107756703105032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 1044931881579446308) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199971) (lf 981886979388424232) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 112158239719488) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 936856480001851400) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 116557292929064))) (node (node (node (lf 4630618117) (lf 1008916276754251848) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446953) (lf 1053936877918748716) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 981896877006602316) (lf 14295916741) (lf 14295916741)) (node (lf 3293453) (lf 882790193923571732) (lf 3293453) (lf 3293453))) (node (node (lf 1187857) (lf 1080990361923141643) (lf 1187857) (lf 1187857)) (node (lf 5033730115) (lf 125351036977206) (lf 5033730115) (lf 5033730115)) (node (lf 15101321431) (lf 8486529217773582450784) (lf 15101321431) (lf 15101321431)) (node (lf 3506491) (lf 127557308121110) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 8855355975473992138780) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 91262015504392) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424627) (lf 1044942876830105638) (lf 3424627) (lf 3424627))) (node (node (lf 26940786647049) (lf 1053952271081603112) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 1026940568519524416) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 127558247759880) (lf 132507192074449) (lf 132507192074449)) (lf 954857688062918700))) (node (node (node (lf 9740205152083120300038) (lf 1035940071326973963) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691405331) (lf 8265060173910305767468) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631495) (lf 8634040113371674230868) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 1071947978161569812) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 6862963500321660567580) (lf 1543675923) (lf 1543675923)) (node (lf 42336097181763) (lf 1053954470104891446) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321425) (lf 1080990362460094566) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 855774093314916384) (lf 3227975) (lf 3227975))) (node (node (lf 10625612834976808796176) (lf 8486529180390187106332) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 8855401027962940342330) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 999889283538255880) (lf 1925227) (lf 1925227)) (node (lf 9060024331) (lf 1044939578966261808) (lf 9060024331) (lf 9060024331))) (node (node (lf 6862972516324592599178) (lf 1080981565829988392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1080992560946430016) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 1071933684510261260) (lf 1859795) (lf 1859795)) (lf 112155286749195)))) (node (node (node (node (lf 155659) (lf 954865384644313146) (lf 155659) (lf 155659)) (node (lf 96768634421388) (lf 900814488306368556) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178546321) (lf 8412724213885960978504) (lf 132505178546321) (lf 132505178546321)) (node (lf 16510730462) (lf 1071933684510359564) (lf 16510730462) (lf 16510730462))) (node (node (lf 7527046280383705464964) (lf 1080981567373705302) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1414164371814563866) (lf 8634058105779951190060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698504347) (lf 1080980466855444564) (lf 14698504347) (lf 14698504347)) (node (lf 3162407) (lf 127557308121108) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 7379535384781250838556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840311429) (lf 1035953265466703926) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806341) (lf 108856348934152) (lf 6778806341) (lf 6778806341)) (node (lf 3490135) (lf 936856480001851424) (lf 3490135) (lf 3490135))) (node (node (lf 10773348921001831055364) (lf 1053936877918584872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 954873077803057216) (lf 44535388921869) (lf 44535388921869)) (node (lf 925741) (lf 936845484885409800) (lf 925741) (lf 925741)) (node (lf 1035913683047514123) (lf 1044949475913236548) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1335435) (lf 119855827861568) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 8412553061706957799468) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 8634031101774372962380) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 1044943974596919308) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 1080987064931844192) (lf 1433745) (lf 1433745)) (node (lf 11732412989545260630046) (lf 1053936878858616876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008926177527169180) (lf 8412724223781565628506) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3391789) (lf 936839987327189014) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539877081226) (lf 1035913683047809052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217785703672605851654) (lf 102262634971194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 122052099096584) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408231) (lf 7674737337554715590692) (lf 3408231) (lf 3408231))) (node (node (lf 88858040197222780681601030) (lf 1080966172666970152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432077) (lf 1035944469373550656) (lf 14027432077) (lf 14027432077)) (node (lf 132507192090799) (lf 909835981346619400) (lf 132507192090799) (lf 132507192090799)) (lf 126452897726504))) (node (node (node (lf 13221601413) (lf 1053952273028038728) (lf 13221601413) (lf 13221601413)) (node (lf 91882494649641645491159056) (lf 7822320301741961707564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 47834326425623) (lf 1008918474770874444) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 93461307195412) (lf 3260687) (lf 3260687))) (node (node (lf 5435957261) (lf 128652189565034) (lf 5435957261) (lf 5435957261)) (node (lf 6644392003) (lf 8053588022) (lf 6644392003) (lf 6644392003)) (node (lf 14967070927) (lf 8634112177562782056544) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 855768595756744730) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8855392004271011168284) (lf 4228112411) (lf 4228112411)) (node (lf 1477224663142137864) (lf 8855355991966666555450) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9076843046387410583718) (lf 107756703186952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375481) (lf 8191246172719034187814) (lf 3375481) (lf 3375481))) (node (node (lf 1400875) (lf 1008918473160097832) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1026943867054456896) (lf 14966989007) (lf 14966989007)) (node (lf 132507124957392) (lf 76967961591820) (lf 132507124957392) (lf 132507124957392)) (lf 1026915279751708679))) (node (node (node (lf 352267) (lf 1053954472319729740) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 8855355984270085161004) (lf 1466531) (lf 1466531)) (node (lf 1761493) (lf 8634058127770183745620) (lf 1761493) (lf 1761493)) (node (lf 3244315) (lf 891809487940616212) (lf 3244315) (lf 3244315))) (node (node (lf 5570224147) (lf 7822194192156302082076) (lf 5570224147) (lf 5570224147)) (node (lf 55531042021443) (lf 1053958868151468086) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 693631310173929480) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 882796790993436704) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 8855419042361449857082) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 855775192826560520) (lf 61030076604459) (lf 61030076604459)) (node (lf 116557292929035) (lf 1044942877501194288) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 8633913991695749628042) (lf 1080983764853276712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 8043699260418551283784) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543)) (lf 123154362794038)))) (node (node (node (node (lf 548883) (lf 1026922978682372154) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 1008900880973873196) (lf 4228259887) (lf 4228259887)) (node (lf 8855378520966094717072) (lf 8634103157169387765832) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 135255903944894) (lf 7305658327697637818380) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 253969) (lf 1026940568519524363) (lf 253969) (lf 253969)) (node (lf 105015911211163) (lf 8486511174787770613804) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 8412724221582542372950) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 936833390257324054) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 8412553052910864777244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412634141899923931268) (lf 1053968763756265526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 15569420296) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 936857579513495584) (lf 3490139) (lf 3490139))) (node (node (lf 15369347237) (lf 125351036895272) (lf 15369347237) (lf 15369347237)) (node (lf 5436448837) (lf 109959216431168) (lf 5436448837) (lf 5436448837)) (node (lf 1957999) (lf 882809985133166600) (lf 1957999) (lf 1957999)) (node (lf 85771236081692) (lf 8781587036667273412678) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 1597603) (lf 125353654517824) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 900814488306450476) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 8486466156383682871372) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 107756703105044) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 1035953265466703883) (lf 1695883) (lf 1695883)) (node (lf 35738356162593) (lf 918836583665713206) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034719) (lf 8634103167064992415834) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 127555160375318) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 7527172387765978988572) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 8265042167208377647162) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 747682203089190920) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244399) (lf 7305703377987562766374) (lf 3244399) (lf 3244399))) (node (node (lf 95668720124038) (lf 116553870213160) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436465227) (lf 981902372551442496) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 1071965570347876360) (lf 16040943847) (lf 16040943847)) (lf 131950455947304))) (node (node (node (lf 188423) (lf 954875280248963148) (lf 188423) (lf 188423)) (node (lf 131953275027628) (lf 8412616112101741101100) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856248672326) (lf 1026932873280389196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195157) (lf 114354578259988) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 85766202261532) (lf 3288604689) (lf 3288604689)) (node (lf 15235326147) (lf 1080973869248479286) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 1080987063925211232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473729) (lf 7305658335394219212826) (lf 3473729) (lf 3473729))) (node (node (lf 6375858207) (lf 963856090218020892) (lf 6375858207) (lf 6375858207)) (node (lf 14027399367) (lf 8486457139288823463994) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 122052099178504) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473785) (lf 1044946175365038118) (lf 3473785) (lf 3473785))) (node (node (lf 90068884532267569981440010) (lf 1080976068271767592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 123153356161088) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 792710503452540940) (lf 974947) (lf 974947)) (lf 1053936877918584839))) (node (node (node (lf 1400971) (lf 1026937272333533268) (lf 1400971) (lf 1400971)) (node (lf 1466533) (lf 8265096202707324796972) (lf 1466533) (lf 1466533)) (node (lf 1745097) (lf 8634085149367948017748) (lf 1745097) (lf 1745097)) (node (lf 3375389) (lf 891820483057057812) (lf 3375389) (lf 3375389))) (node (node (lf 115460667555987) (lf 8412490002516081475612) (lf 115460667555987) (lf 115460667555987)) (node (lf 55531042086981) (lf 1035945568885194806) (lf 55531042086981) (lf 55531042086981)) (node (lf 106993846205060452603936802) (lf 882782497342062600) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244363) (lf 999890383049900064) (lf 3244363) (lf 3244363))) (node (node (lf 3422871587) (lf 1053928082765594652) (lf 3422871587) (lf 3422871587)) (node (lf 129207314784459) (lf 8855446063959214129210) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 936839987327189000) (lf 129207851638955) (lf 129207851638955)) (node (lf 126452897726475) (lf 8781541988576371720240) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 3288703019) (lf 1053965465221333032) (lf 3288703019) (lf 3288703019)) (node (lf 101553901283135817486237712) (lf 8633995070778330677320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 7305604284502109274124) (lf 7986798679) (lf 7986798679)) (lf 126450682740747)))) (node (node (node (node (lf 1138821) (lf 1053944576715079738) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 1080958476085542956) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8855473093253559795784) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 385031) (lf 119855828107354) (lf 385031) (lf 385031)) (node (lf 104466155389082) (lf 8486529189186280128556) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794253) (lf 8634103164865969160278) (lf 1794253) (lf 1794253)) (node (lf 3457321) (lf 108856349032470) (lf 3457321) (lf 3457321))) (node (node (lf 102814874558611) (lf 837755300651417628) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 128650914381878) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 90162369576968) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375457) (lf 127557308121120) (lf 3375457) (lf 3375457))) (node (node (lf 30239321546787) (lf 102258876825640) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 1026932871938015296) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 999903577189629960) (lf 62129856897071) (lf 62129856897071)) (lf 102263641554984))) (node (node (node (lf 1409359877) (lf 128651921014848) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 981879282807078956) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 8412697194487219961932) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 15569436692) (lf 3326217) (lf 3326217))) (node (node (lf 1433759) (lf 125353386246244) (lf 1433759) (lf 1433759)) (node (lf 1441187619047604256) (lf 102262634922038) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105784551419033653416149022) (lf 1035947769116541018) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506487) (lf 127556502716438) (lf 3506487) (lf 3506487))) (node (node (lf 10537361549) (lf 900805695434719260) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489772093574) (lf 900822188109135930) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 909811792090447880) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457393) (lf 8781442903887011250214) (lf 3457393) (lf 3457393))) (node (node (lf 1035923583015338118) (lf 125351036977192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1053959967663112256) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 1071967769371164680) (lf 1974385) (lf 1974385)) (lf 94562295316491))) (node (node (node (lf 1630343) (lf 1026932871938015239) (lf 1630343) (lf 1630343)) (node (lf 131953275011216) (lf 900814491527741484) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134471) (lf 8855491109851092566092) (lf 14430134471) (lf 14430134471)) (node (lf 3162391) (lf 882796790993436692) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 1053928081825529884) (lf 14026940557) (lf 14026940557)) (node (lf 14161633475) (lf 981896874993221686) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818464) (lf 8855491123045232099428) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195205) (lf 7674737332057157451802) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 981870488727535644) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035269) (lf 8265105217603160948794) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 792723697592205320) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3219847) (lf 1044943976610185258) (lf 3219847) (lf 3219847))) (node (node (lf 129204227498147) (lf 1080980466318344232) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 125352379449408) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 909804095509004300) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94567329103916))) (node (node (node (lf 80999653353768227677749252) (lf 1080980467862077524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424633159703) (lf 8855392013067104190508) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 8634103163766457532500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522847) (lf 1071964470836232212) (lf 3522847) (lf 3522847))) (node (node (lf 10182981046450943836164) (lf 774704905868115996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 112713432342723) (lf 1026940568519524406) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 127552744161288) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 882802288551657504) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 94562295316520) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 8855464078357723643962) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 882798990016725000) (lf 129207784521898) (lf 129207784521898)) (node (lf 85770967105564) (lf 1071984266475061296) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 97318390292645) (lf 1080989262411497512) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 8634031099575349706824) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023639) (lf 792710503452639244) (lf 2023639) (lf 2023639)) (lf 131948911968263))))) (node (node (node (node (node (lf 155653) (lf 918836583665713159) (lf 155653) (lf 155653)) (node (lf 96768634470564) (lf 131949449314344) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353741) (lf 8412697192288196706376) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577847519) (lf 936825693675978764) (lf 16577847519) (lf 16577847519))) (node (node (lf 112711552966797) (lf 1026938369496236043) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 963864886311043116) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 1035944470581657684) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293473) (lf 1071965570347876372) (lf 3293473) (lf 3293473))) (node (node (lf 10256632915856606773254) (lf 1053928081825644572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377215173) (lf 1053965465221333046) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 96760244633608) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 891817184522125344) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1053944575440011322) (lf 1679437) (lf 1679437)) (node (lf 876589) (lf 882802288551657480) (lf 876589) (lf 876589)) (node (lf 1008892087498440732) (lf 7674755369545411149892) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1335431) (lf 112159246352448) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 7896044227642150830124) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7896161338824648720460) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 1053965465221332999) (lf 1187979) (lf 1187979)) (node (lf 35738356211759) (lf 8855473077860397006892) (lf 35738356211759) (lf 35738356211759)) (node (lf 1745101) (lf 8855491115348650704982) (lf 1745101) (lf 1745101)) (node (lf 3309867) (lf 792724797103849494) (lf 3309867) (lf 3309867))) (node (node (lf 6862900449933387776138) (lf 981870486714056732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 56630687883331) (lf 1026922976333267002) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427854647335) (lf 108856348950536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309923) (lf 7305766427282834440228) (lf 3309923) (lf 3309923))) (node (node (lf 56628003266595) (lf 1008908577555300392) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758980237) (lf 963886874261880896) (lf 13758980237) (lf 13758980237)) (node (lf 13503516619794991923246) (lf 999906875724562440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 117656804573224))) (node (node (node (lf 2483200005) (lf 1026930675263766600) (lf 2483200005) (lf 2483200005)) (node (lf 91880723694654925561987088) (lf 1080958476085624876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745093) (lf 8412724216084984234060) (lf 1745093) (lf 1745093)) (node (lf 3162383) (lf 891797393312530452) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 126452897874022) (lf 1140957193) (lf 1140957193)) (node (lf 5033746499) (lf 126450682822710) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 8634103170363527299168) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 738675003700281370) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 918820093944234012) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 8412634134196832010298) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394310) (lf 93461307195400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506547) (lf 8781532975879558823974) (lf 3506547) (lf 3506547))) (node (node (lf 1333091880732508196) (lf 954875276826345512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449862223) (lf 1053962166686400576) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 130857453862920) (lf 132507192074417) (lf 132507192074417)) (lf 963864884028997639))) (node (node (node (lf 1138699) (lf 1053954470104891399) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 8412634126500250615852) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068487) (lf 8855401042256591503444) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326231) (lf 882798990016725012) (lf 3326231) (lf 3326231))) (node (node (lf 1812111379) (lf 774704902110019612) (lf 1812111379) (lf 1812111379)) (node (lf 46734143692867) (lf 1080976068271767606) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843409) (lf 1080992561483350122) (lf 1843409) (lf 1843409)) (node (lf 3260743) (lf 891802890870751264) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884652048) (lf 8634103132980131954716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 963872582892437562) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960523) (lf 127554354970632) (lf 7449960523) (lf 7449960523)) (node (lf 9060139019) (lf 7305793455477668479024) (lf 9060139019) (lf 9060139019))) (node (node (lf 8633859947400709554314) (lf 117655797940264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 128650914381888) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 693631310174011404) (lf 1859763) (lf 1859763)) (lf 116557292929078)))) (node (node (node (node (lf 286731) (lf 963872583899070522) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 918828887084285996) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 8634085142770878251080) (lf 132506252353681) (lf 132506252353681)) (node (lf 16510730430) (lf 7305649320498383061004) (lf 16510730430) (lf 16510730430))) (node (node (lf 7527046286980976582794) (lf 117656804851798) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1414162721943142426) (lf 8855419034664868462636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 8412697199984778100822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 127558247759892) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 7527109337371195686940) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1053967664244621366) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 111055640625160) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 999906875724562464) (lf 3359067) (lf 3359067))) (node (node (lf 11611185315) (lf 1080958476085461032) (lf 11611185315) (lf 11611185315)) (node (lf 5167996997) (lf 1026930672914726976) (lf 5167996997) (lf 5167996997)) (node (lf 827469) (lf 999895880608120840) (lf 827469) (lf 827469)) (node (lf 1080949681536499740) (lf 8781587035567761784900) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 1597579) (lf 123154362794048) (lf 1597579) (lf 1597579)) (node (lf 12819226795) (lf 8633913990591875072044) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 8855392030659290234956) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 1044949472155140108) (lf 3547567) (lf 3547567))) (node (node (lf 1695889) (lf 1080987063388209163) (lf 1695889) (lf 1695889)) (node (lf 12819325103) (lf 1080958476622889004) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 8486511200076538052698) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 882802288551657494) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 1053928081825726492) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 7527172404258653405242) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 15569436680) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457383) (lf 8191246171619522560036) (lf 3457383) (lf 3457383))) (node (node (lf 88859811084653856798556166) (lf 102262634922024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931085) (lf 1053958868151468096) (lf 13758931085) (lf 13758931085)) (node (lf 16175194343) (lf 936857579513495560) (lf 16175194343) (lf 16175194343)) (lf 126453166161960))) (node (node (node (lf 13221798021) (lf 1053952273296474184) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849709) (lf 7896107278036934131756) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 8486529206778466173004) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 104457765650452) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 131950456012912) (lf 2214731785) (lf 2214731785)) (node (lf 13356277955) (lf 918844280247222326) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 1035951067651424352) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 882790193923620890) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 954848890963263516) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614661) (lf 918836586618650682) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 108856349032456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408249) (lf 1044943976341749798) (lf 3408249) (lf 3408249))) (node (node (lf 58827831877675) (lf 1026932871938015272) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 1035951066443415616) (lf 16040730831) (lf 16040730831)) (node (lf 132507124957360) (lf 738667307118788620) (lf 132507124957360) (lf 132507124957360)) (lf 1026915279751708683))) (node (node (node (lf 614411) (lf 1080976069815566412) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 918828890037256236) (lf 1466515) (lf 1466515)) (node (lf 1843415) (lf 8855419056655101018196) (lf 1843415) (lf 1843415)) (node (lf 3277083) (lf 127555160375316) (lf 3277083) (lf 3277083))) (node (node (lf 5570256915) (lf 7895981168451274506268) (lf 5570256915) (lf 5570256915)) (node (lf 46734412161093) (lf 1080980466318344246) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 76967961526280) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 891803990382395424) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 981886981401952314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 882796790993436680) (lf 131407411962059) (lf 131407411962059)) (node (lf 117656804573195) (lf 8781532981377116962864) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 1417261) (lf 119854821228584) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 8265060189303468556360) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495)) (lf 125351036895239)))) (node (node (node (node (lf 548899) (lf 1035930177937129530) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 1026915279751790636) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966672) (lf 8855464086054305038408) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162371) (lf 7453232280287582666764) (lf 3162371) (lf 3162371))) (node (node (lf 385041) (lf 1035947770123173978) (lf 385041) (lf 385041)) (node (lf 102816351084699) (lf 8634085127377715462188) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 8634085150467459645526) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 91262015504406) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 8486340029205837201436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 1080990361923141686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 130849265844232) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539291) (lf 999907975236206624) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565637) (lf 128649974431784) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 954875276826345536) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 891817184522125320) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567060045864) (lf 1044957172628963398) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 918828887084367916) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 8634040108973627719756) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 108856348950548) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 1053967666459263076) (lf 1302663) (lf 1302663)) (node (lf 175926223028272) (lf 1026922976333217846) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001999) (lf 8855464095949909688410) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 891820483057057814) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 8412616119798322495546) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 792718200033984520) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 7453277330577507614758) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 117653516058664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 1008923970718318656) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 936859778536783880) (lf 16040943823) (lf 16040943823)) (lf 9060679720))) (node (node (node (lf 319495) (lf 963882479503720524) (lf 319495) (lf 319495)) (node (lf 1080961229026328720) (lf 8486403088396713525292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672278) (lf 8634112166567665778764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227925) (lf 891802890870751252) (lf 3227925) (lf 3227925))) (node (node (lf 5436088337) (lf 918820090991149084) (lf 5436088337) (lf 5436088337)) (node (lf 13624729795) (lf 109959216431158) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 8634112179761805312100) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 1044931880908357658) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614550798358) (lf 8412697168098940895260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128107132035271) (lf 8634031091878768312378) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 15569518600) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506553) (lf 7305703380186586021930) (lf 3506553) (lf 3506553))) (node (node (lf 102816082665643) (lf 112158239719464) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1035953265466703936) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 855760899175251980) (lf 974931) (lf 974931)) (lf 1053936879865249836))) (node (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 1458340) (lf 8412670155297269645356) (lf 1458340) (lf 1458340)) (node (lf 1843401) (lf 8855446078252865290324) (lf 1843401) (lf 1843401)) (node (lf 3391773) (lf 909834881834975252) (lf 3391773) (lf 3391773))) (node (node (lf 46731190509587) (lf 8486276978811053899804) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412128261) (lf 1053959967663112246) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504023779) (lf 891789696731021320) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 127554489204768) (lf 3293515) (lf 3293515))) (node (node (lf 6644097059) (lf 1080949680529866780) (lf 6644097059) (lf 6644097059)) (node (lf 129206509461699) (lf 1008908579166224442) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139978) (lf 999890383049900040) (lf 130857656139978) (lf 130857656139978)) (node (lf 131950455947275) (lf 1044946176036126768) (lf 131950455947275) (lf 131950455947275))) (node (node (lf 26941055082509) (lf 1080987063388209192) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 8855355999663247949896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 738667307118886924) (lf 7986798647) (lf 7986798647)) (lf 128649974431751)))) (node (node (node (node (lf 1204357) (lf 1080966172666970119) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 94566053494828) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1035937873511891016) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 7231916387398939181068) (lf 3260675) (lf 3260675))) (node (node (lf 385055) (lf 119856096542810) (lf 385055) (lf 385055)) (node (lf 102816283967642) (lf 8634103141776224976940) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794205) (lf 8855464093750886432854) (lf 1794205) (lf 1794205)) (node (lf 3162411) (lf 114354578259990) (lf 3162411) (lf 3162411))) (node (node (lf 120409073885339) (lf 900805692213428252) (lf 120409073885339) (lf 120409073885339)) (node (lf 47833655337027) (lf 131949449314358) (lf 47833655337027) (lf 47833655337027)) (node (lf 127558718357668) (lf 91262015422472) (lf 127558718357668) (lf 127558718357668)) (node (lf 3408225) (lf 7305658340891777351716) (lf 3408225) (lf 3408225))) (node (node (lf 30239724216359) (lf 918836583665713192) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432139) (lf 1035940071326974016) (lf 14027432139) (lf 14027432139)) (node (lf 13503521126143666995246) (lf 127556100014088) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 9060220968))) (node (node (node (lf 2483101701) (lf 128649974513675) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672361) (lf 1008900880973955116) (lf 62125695672361) (lf 62125695672361)) (node (lf 186922681647172) (lf 8486484170782192386124) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178765) (lf 747682203089190932) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 1053968765702455398) (lf 1695903) (lf 1695903)) (node (lf 175926222913568) (lf 112155286831158) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393756520478) (lf 8855491117547673960538) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3522871) (lf 936857579513495574) (lf 3522871) (lf 3522871))) (node (node (lf 10537353356) (lf 8412634117704157593628) (lf 10537353356) (lf 10537353356)) (node (lf 8486466157489704943750) (lf 7822338323837052616762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 936833390257324040) (lf 131407143526599) (lf 131407143526599)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 128649974513704) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1080981565829988416) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 999913472794427400) (lf 62129856716849) (lf 62129856716849)) (lf 900814492534374444))) (node (node (node (lf 9740061023700435124228) (lf 1026932874287022156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 1053954471044661324) (lf 14967038151) (lf 14967038151)) (node (lf 3211543) (lf 891803990382395412) (lf 3211543) (lf 3211543))) (node (node (lf 14027202705) (lf 1080949679992406044) (lf 14027202705) (lf 14027202705)) (node (lf 15235375299) (lf 1008918473160097846) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 1053967665184194660) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227973) (lf 747687700647411744) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293663) (lf 8486511165991677591580) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638012101) (lf 8412679170193105797178) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 891802890870751240) (lf 128108541542600) (lf 128108541542600)) (node (lf 3416479) (lf 8781541985277836836906) (lf 3416479) (lf 3416479))) (node (node (lf 129205167038635) (lf 116556286296104) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412365) (lf 1053968763756265536) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 936825693675880460) (lf 2023651) (lf 2023651)) (lf 9060220982))) (node (node (node (lf 81000833945388945089052676) (lf 116557293224020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 8265105209906579554348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 8855464092651374805076) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 909835981346619412) (lf 3178785) (lf 3178785))) (node (node (lf 1243039678052057092) (lf 837755296490635292) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125907571876035) (lf 1053962166686400566) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 1476558856) (lf 15772475619) (lf 15772475619)) (node (lf 3244369) (lf 891809487940616224) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 900814488306286632) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 1026922977675739194) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 891806189405683720) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 837755301658050588) (lf 7305793463174249873470) (lf 837755301658050588) (lf 837755301658050588))) (node (node (lf 97318390292621) (lf 125352379449384) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595529) (lf 8855392028460266979400) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781975) (lf 855760899175350284) (lf 16577781975) (lf 16577781975)) (lf 131948911968267))))) (node (node (node (node (node (lf 286725) (lf 918836587625283642) (lf 286725) (lf 286725)) (node (lf 96768634470540) (lf 837764092583657516) (lf 96768634470540) (lf 96768634470540)) (node (lf 132505178579089) (lf 8634058121173113978952) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577847487) (lf 999876089398689804) (lf 16577847487) (lf 16577847487))) (node (node (lf 6346382602072256233604) (lf 1035945571099918422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414164371814629418) (lf 8412697176895033917484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070923) (lf 8855491114249139077204) (lf 14967070923) (lf 14967070923)) (node (lf 3195173) (lf 936859778536783892) (lf 3195173) (lf 3195173))) (node (node (lf 10256777031044682629126) (lf 1080949679992520732) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907571875973) (lf 1080987063388209206) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 104457765552136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490133) (lf 127556100014112) (lf 3490133) (lf 3490133))) (node (node (lf 10773096719422698307588) (lf 1008900880973791272) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921925) (lf 1080966173204283450) (lf 44535388921925) (lf 44535388921925)) (node (lf 925797) (lf 891809487940616200) (lf 925797) (lf 925797)) (node (lf 1026906486007955484) (lf 1044946177378304068) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1597575) (lf 116557292929088) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 8043618180232095678508) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 8412670172889455689804) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 1044942875085275148) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 1053965467167572064) (lf 1187975) (lf 1187975)) (node (lf 35738356211743) (lf 1035922480349102124) (lf 35738356211743) (lf 35738356211743)) (node (lf 1745053) (lf 1053959968602800214) (lf 1745053) (lf 1745053)) (node (lf 3326251) (lf 882796790993436694) (lf 3326251) (lf 3326251))) (node (node (lf 8043492070650799079562) (lf 1008892084880932892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687948871) (lf 1053944574500143162) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 111055640641544) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391845) (lf 7305793448880598712356) (lf 3391845) (lf 3391845))) (node (node (lf 56628540137507) (lf 1026922976333217832) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027432133) (lf 981901273039798336) (lf 14027432133) (lf 14027432133)) (node (lf 132507192090855) (lf 127556502716424) (lf 132507192090855) (lf 132507192090855)) (lf 123154362794024))) (node (node (node (lf 4630683653) (lf 1026930675532202056) (lf 4630683653) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 94566053576748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 8634085144969901506636) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 936833390257324052) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 126451891093515) (lf 2214731789) (lf 2214731789)) (node (lf 5570617411) (lf 128649974513718) (lf 5570617411) (lf 5570617411)) (node (lf 15101321375) (lf 8855464099248444571744) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 747682203089240090) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 8486421110491804434490) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 96760244731912) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539315) (lf 7453376409769309945894) (lf 3539315) (lf 3539315))) (node (node (lf 1333088032240467976) (lf 963882476215304232) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027448523) (lf 1080983764853276736) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 76967290503180) (lf 132507191877809) (lf 132507191877809)) (lf 981879282806915079))) (node (node (node (lf 106507) (lf 1053954472051294284) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 8486421102795223040044) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553951430) (lf 963886876543598676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162395) (lf 891806189405683732) (lf 3162395) (lf 3162395))) (node (node (lf 3422724115) (lf 7379472334386467536924) (lf 3422724115) (lf 3422724115)) (node (lf 55530236715075) (lf 112158239719478) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859683) (lf 76967156219912) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 936838887815544864) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225552) (lf 8855464061865049227292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99739700883462732043010058) (lf 8412697184591615311930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181459531) (lf 765703198936973320) (lf 7181459531) (lf 7181459531)) (node (lf 9060220939) (lf 7453367408067613327408) (lf 9060220939) (lf 9060220939))) (node (node (lf 8633913991695816810634) (lf 1008926169741606952) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843418185) (lf 131949449314368) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 882782497342144524) (lf 1728691) (lf 1728691)) (lf 117656804573238)))) (node (node (node (node (lf 548875) (lf 981886982408585274) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 954857684640120876) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966728) (lf 8855446071655795523656) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16510599358) (lf 7674584201973245181964) (lf 16510599358) (lf 16510599358))) (node (node (lf 7527046286980775231620) (lf 1026940568519524359) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015911276715) (lf 981879284820557868) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 8855419057754612645974) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 84664543035414) (lf 3227943) (lf 3227943))) (node (node (lf 32437539397651) (lf 7896044218846057807900) (lf 32437539397651) (lf 32437539397651)) (node (lf 8412670172896167502018) (lf 1080989262411497526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425541) (lf 114354578161672) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391835) (lf 127556502716448) (lf 3391835) (lf 3391835))) (node (node (lf 15369281699) (lf 94566053412904) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1053952271081603136) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 127555160375304) (lf 827437) (lf 827437)) (node (lf 1080949679992307723) (lf 1071984267817238596) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1335443) (lf 125353386082368) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 8855274919476792344620) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 954875279242330188) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 84664140349460) (lf 3383707) (lf 3383707))) (node (node (lf 1302667) (lf 123154362990688) (lf 1302667) (lf 1302667)) (node (lf 12819325087) (lf 102258876825654) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034775) (lf 1008926171352268890) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 891809487940616214) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 1080949679992602652) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 7822320309438543102010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 130849265860616) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162479) (lf 1044943976207532068) (lf 3162479) (lf 3162479))) (node (node (lf 88859811120685952352403462) (lf 109955995140136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936861435992506508) (lf 1080980466318344256) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194319) (lf 999907975236206600) (lf 16175194319) (lf 16175194319)) (lf 128651921014824))) (node (node (node (lf 1105927) (lf 1080973870792310856) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 8043681230626878980140) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907479) (lf 8634103159368411021388) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326223) (lf 107756703186964) (lf 3326223) (lf 3326223))) (node (node (lf 3288473609) (lf 774704900767809564) (lf 3288473609) (lf 3288473609)) (node (lf 13624713411) (lf 1026930672914726966) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 8855491120846208843872) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 891797393312579610) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 8412679153700431380508) (lf 4228112407) (lf 4228112407)) (node (lf 13490512069) (lf 7896161328929044070458) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 111055640723464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 7674755353052736733222) (lf 3424633) (lf 3424633))) (node (node (lf 90067113590792198824411146) (lf 1035940071326973992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1053965465221333056) (lf 13893198023) (lf 13893198023)) (node (lf 132507124760752) (lf 747674506507747340) (lf 132507124760752) (lf 132507124760752)) (lf 1035922481355735084))) (node (node (node (lf 1155211) (lf 112159246712908) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 7896161321232462676012) (lf 12550824099) (lf 12550824099)) (node (lf 1761481) (lf 981901275053113428) (lf 1761481) (lf 1761481)) (node (lf 3293467) (lf 891817184522125332) (lf 3293467) (lf 3293467))) (node (node (lf 12013756563) (lf 8043555121041219354652) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 116556286296118) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024067) (lf 747674506507681800) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 909818389160312864) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 1035913684256079900) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 8412724206189379584058) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 891803990382395400) (lf 131407411962027) (lf 131407411962027)) (node (lf 119855827861515) (lf 7674737344151785357360) (lf 119855827861515) (lf 119855827861515))) (node (node (lf 26941055131685) (lf 1026943867054456872) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 8412634141893413404744) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147479) (lf 7010456379322219577356) (lf 8121147479) (lf 8121147479)) (lf 125353386082358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 1035922479140749356) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906933904) (lf 1026930674257133640) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3187075) (lf 7674593209172499939340) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 1035947767908483083) (lf 647185) (lf 647185)) (node (lf 104466155454634) (lf 8855446056262632734764) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843419) (lf 1008923972329013334) (lf 1843419) (lf 1843419)) (node (lf 3408169) (lf 96760244731926) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 8633913981795782049820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172895966150788) (lf 126451891093558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127558718603460) (lf 84664140349448) (lf 127558718603460) (lf 127558718603460)) (node (lf 3318163) (lf 127556636950560) (lf 3318163) (lf 3318163))) (node (node (lf 15369281669) (lf 131948911968296) (lf 15369281669) (lf 15369281669)) (node (lf 5436448781) (lf 963882476215304256) (lf 5436448781) (lf 5436448781)) (node (lf 62129856929871) (lf 909831583300042760) (lf 62129856929871) (lf 62129856929871)) (lf 9060139048))) (node (node (node (lf 1089541) (lf 126450682822667) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 954857684640202796) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8855401037858544992332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260681) (lf 114354578178068) (lf 3260681) (lf 3260681))) (node (node (lf 1433735) (lf 1080989262411497479) (lf 1433735) (lf 1433735)) (node (lf 175926223028256) (lf 1053944574500094006) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690001951) (lf 1026940569861783642) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 909834881834975254) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305635348) (lf 8633977032190565351452) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486430125394151096454) (lf 8633977048683239768122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 882790193923571720) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309935) (lf 8191147093527231856678) (lf 3309935) (lf 3309935))) (node (node (lf 126455045701766) (lf 119852807749672) (lf 126455045701766) (lf 126455045701766)) (node (lf 6376005711) (lf 1026938369496236096) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 999910174259494920) (lf 16040943791) (lf 16040943791)) (lf 94561624227847))) (node (node (node (lf 581639) (lf 981896878013235276) (lf 581639) (lf 581639)) (node (lf 1080961229026328720) (lf 8633977040986658373676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419007622332438) (lf 8855473095452583051340) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277077) (lf 936838887815544852) (lf 3277077) (lf 3277077))) (node (node (lf 5436219409) (lf 981870486713860124) (lf 5436219409) (lf 5436219409)) (node (lf 14161600707) (lf 954875276826345526) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 8855473108646722584676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 7305793443383040573466) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 8486484144393913319452) (lf 12819095707) (lf 12819095707)) (node (lf 15638012103) (lf 8855392020763685584954) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 130849265942536) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539321) (lf 1044942877098541098) (lf 3539321) (lf 3539321))) (node (node (lf 129204361732267) (lf 1026937269984591912) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 1053967664244621376) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 882782497342128140) (lf 974899) (lf 974899)) (lf 1080958477629521964))) (node (node (node (lf 1155085) (lf 1035944469373550603) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 8486457131592242069548) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159665344712) (lf 1008922872817385556) (lf 123159665344712) (lf 123159665344712)) (node (lf 3490077) (lf 936856480001851412) (lf 3490077) (lf 3490077))) (node (node (lf 46731190509573) (lf 8633850931400998748188) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042021381) (lf 1080981565829988406) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772459235) (lf 909804095508938760) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 891806189405683744) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 94561624227880) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 8486529196882861523002) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 127554489204744) (lf 130857656139946) (lf 130857656139946)) (node (lf 9060679691) (lf 8191291214212866113584) (lf 9060679691) (lf 9060679691))) (node (node (lf 3288702989) (lf 123153356161064) (lf 3288702989) (lf 3288702989)) (node (lf 101553901350691461298454544) (lf 918844283200045128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 747674506507845644) (lf 7986667575) (lf 7986667575)) (lf 128649974431755)))) (node (node (node (node (lf 1335429) (lf 1080966174210916410) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 837764092986343468) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8855491107652069310536) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 7305703363693911605260) (lf 3293443) (lf 3293443))) (node (node (lf 647199) (lf 1026943869403299936) (lf 647199) (lf 647199)) (node (lf 1564735) (lf 8855464070661142249516) (lf 1564735) (lf 1564735)) (node (lf 1843413) (lf 1026938370838528086) (lf 1843413) (lf 1843413)) (node (lf 3195179) (lf 122052099178518) (lf 3195179) (lf 3195179))) (node (node (lf 102815008776339) (lf 918820090991345692) (lf 102815008776339) (lf 102815008776339)) (node (lf 56629748359235) (lf 900822184887844922) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 96760244649992) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1044926384021225508) (lf 3440993) (lf 3440993))) (node (node (lf 56628003282983) (lf 954865381221548072) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082829) (lf 1053954470104891456) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 891820483057057800) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 109960223064104))) (node (node (node (lf 4630585349) (lf 131950455947328) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 1026915279751872556) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647124) (lf 8634058123372137234508) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195149) (lf 765696601867108372) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 1053968763756265483) (lf 1695919) (lf 1695919)) (node (lf 1597507) (lf 117653516058678) (lf 1597507) (lf 1597507)) (node (lf 12913153249393488019486) (lf 1053962167626055770) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359035) (lf 127556636950550) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 8486421093999130017820) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7896125300132025040954) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 127553683800072) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 7453367402570055188518) (lf 3359091) (lf 3359091))) (node (node (lf 22542605918217) (lf 131948912050216) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 117655797940288) (lf 7449731147) (lf 7449731147)) (node (lf 7583965233) (lf 127557308121096) (lf 7583965233) (lf 7583965233)) (lf 918828887084204039))) (node (node (node (lf 9740205138888510980100) (lf 1026932871938015243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 7896125292435443646508) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 1080976068808933452) (lf 16577716439) (lf 16577716439)) (node (lf 3227927) (lf 936839987327189012) (lf 3227927) (lf 3227927))) (node (node (lf 114361021636748) (lf 85769960357916) (lf 114361021636748) (lf 114361021636748)) (node (lf 8338874188302428700867) (lf 1026932871938015286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843423) (lf 1080989262948466788) (lf 1843423) (lf 1843423)) (node (lf 3162439) (lf 765702099425329184) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 8634085118581622439964) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638077641) (lf 8486466146488078221370) (lf 15638077641) (lf 15638077641)) (node (lf 131957033582792) (lf 909817289648668680) (lf 131957033582792) (lf 131957033582792)) (node (lf 3383707) (lf 1071984266072408106) (lf 3383707) (lf 3383707))) (node (node (lf 129205167055019) (lf 1008923970718318632) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412361) (lf 1080990361923141696) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 999876089398591500) (lf 2023635) (lf 2023635)) (lf 109960223064118))) (node (node (node (lf 81000834017446539126980612) (lf 1008923973335646294) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 8412679162496524402732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1026937271326900308) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 936857579513495572) (lf 3211553) (lf 3211553))) (node (node (lf 47830836371475) (lf 918820090991263772) (lf 47830836371475) (lf 47830836371475)) (node (lf 125907840311491) (lf 1080983764853276726) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 84664140333064) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 999895880608120864) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 918828887084204072) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 8855473085556978401338) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 925803) (lf 909820588183601160) (lf 925803) (lf 925803)) (node (lf 918820094950866972) (lf 7674737351848366751806) (lf 918820094950866972) (lf 918820094950866972))) (node (node (lf 95119232770189) (lf 126451891093544) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 954873080219074632) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924214) (lf 882782497342226444) (lf 25233924214) (lf 25233924214)) (lf 9060679734))))) (node (node (node (node (node (lf 548869) (lf 918836583665713163) (lf 548869) (lf 548869)) (node (lf 95119165653132) (lf 94562295398444) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353737) (lf 8855419050058031251528) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040845503) (lf 127552744325132) (lf 16040845503) (lf 16040845503))) (node (node (lf 7526974222789667537028) (lf 1035945568885194763) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414164371814629402) (lf 8486484153190006341676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070875) (lf 1053958869091172436) (lf 14967070875) (lf 14967070875)) (node (lf 3227941) (lf 999913472794427412) (lf 3227941) (lf 3227941))) (node (node (lf 10256777044239291965446) (lf 85769960472604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377247941) (lf 123153356161078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 107756703088648) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 891820483057057824) (lf 3359063) (lf 3359063))) (node (node (lf 88255274378863047984037892) (lf 1026915279751708712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436448843) (lf 918844280247222336) (lf 5436448843) (lf 5436448843)) (node (lf 925773) (lf 909823886718533640) (lf 925773) (lf 925773)) (node (lf 1035913685262712860) (lf 8191291225207982391364) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1204363) (lf 117656804573248) (lf 1204363) (lf 1204363)) (node (lf 16040468655) (lf 8264979109117012951084) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8486457149184428113996) (lf 5839151123) (lf 5839151123)) (node (lf 3482023) (lf 7674737324360576057356) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 1053965465221333003) (lf 1302673) (lf 1302673)) (node (lf 96111964126363120197550110) (lf 8855491092258906521644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1679517) (lf 1080981566367072342) (lf 1679517) (lf 1679517)) (node (lf 3375405) (lf 891803990382395414) (lf 3375405) (lf 3375405))) (node (node (lf 8043618172539944263818) (lf 1026906483658850332) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98530627489893313900199942) (lf 1080966172667019322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 114354578178056) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359079) (lf 7453376408669798318116) (lf 3359079) (lf 3359079))) (node (node (lf 56628540203047) (lf 1053944574500093992) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1026937269984591936) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 1071964470836232200) (lf 16175194347) (lf 16175194347)) (lf 125353386082344))) (node (node (node (lf 11074117765) (lf 1035937874518523976) (lf 11074117765) (lf 11074117765)) (node (lf 91882494649641645491191824) (lf 7527172396562072010796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470487) (lf 8855446073854818779212) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 91262015504404) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 128651921129578) (lf 3288473613) (lf 3288473613)) (node (lf 6644359235) (lf 131948912050230) (lf 6644359235) (lf 6644359235)) (node (lf 14967070935) (lf 1026943868396666976) (lf 14967070935) (lf 14967070935)) (node (lf 3309887) (lf 765696601867157530) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 1477220814650114056) (lf 8633995063081749282874) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8781695141208057757862) (lf 104457765650440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619))) (node (node (lf 1333091880732491784) (lf 981896874993221672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027448519) (lf 119854821228608) (lf 14027448519) (lf 14027448519)) (node (lf 132506789224625) (lf 693631310173995020) (lf 132506789224625) (lf 132506789224625)) (lf 1008900883591462956))) (node (node (node (lf 221195) (lf 1053954470104891403) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 8633995055385167888428) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 8412697198885266473044) (lf 14430150857) (lf 14430150857)) (node (lf 3195163) (lf 882802288551657492) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 7527046286976412385308) (lf 1812127763) (lf 1812127763)) (node (lf 46734412128323) (lf 1026937269984591926) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 76967290437640) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 792724797103849504) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516209168) (lf 1026906485001322524) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 99740291179273090748661770) (lf 8634058113476532584506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181459499) (lf 792724797103849480) (lf 7181459499) (lf 7181459499)) (node (lf 112159246352395) (lf 7674728336952530599984) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 8633913990596238000266) (lf 1026940568519524392) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192781) (lf 7822338331533634011208) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 936825693675896844) (lf 135255098540210) (lf 135255098540210)) (lf 119855827861558)))) (node (node (node (node (lf 286739) (lf 1008908580172857402) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 981879282806997036) (lf 3288719399) (lf 3288719399)) (node (lf 8265082710607389065360) (lf 8486529204579442917448) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15973728446) (lf 7231871351402665394188) (lf 15973728446) (lf 15973728446))) (node (node (lf 139275) (lf 1026940570868416602) (lf 139275) (lf 139275)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 981902374564741206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 882790193923571734) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 8043618171436002656284) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 125352379449398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425509) (lf 122052099080200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440987) (lf 1071964470836232224) (lf 3440987) (lf 3440987))) (node (node (lf 11611185285) (lf 112155286749224) (lf 11611185285) (lf 11611185285)) (node (lf 5167996941) (lf 1080973869248479296) (lf 5167996941) (lf 5167996941)) (node (lf 630829) (lf 1071953475719790600) (lf 630829) (lf 630829)) (node (lf 85770967646236) (lf 1044949476047454278) (lf 85770967646236) (lf 85770967646236)))) (node (node (node (lf 1597587) (lf 125351036977163) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 837764096744439852) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8412679180088710447180) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 96760244650004) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 1035953267681312868) (lf 1433739) (lf 1433739)) (node (lf 105015844126878) (lf 900822184887795766) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034767) (lf 8486529214475047567450) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 936845484885409814) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 85769960554524) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023060679) (lf 8043681238323460374586) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726957799) (lf 84664543035400) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211631) (lf 7231916401692590342182) (lf 3211631) (lf 3211631))) (node (node (lf 127005338427555) (lf 112155286831144) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 116556286296128) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 127556636950536) (lf 16175194287) (lf 16175194287)) (lf 128652189450280))) (node (node (node (lf 73735) (lf 109960223457352) (lf 73735) (lf 73735)) (node (lf 97318457409680) (lf 8265042159511796252716) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 8855464088253328293964) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178773) (lf 108856349032468) (lf 3178773) (lf 3178773))) (node (node (lf 5435957257) (lf 837755296490520604) (lf 5435957257) (lf 5435957257)) (node (lf 14161584323) (lf 1053952271081603126) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 1053965466160939104) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 127553683849242) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 8634040082585348653084) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147973) (lf 8412670162993851039802) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404901) (lf 114354578259976) (lf 132506789404901) (lf 132506789404901)) (node (lf 3449251) (lf 8191264187117543702566) (lf 3449251) (lf 3449251))) (node (node (lf 90068884478223274941366282) (lf 1053954470104891432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1080987063388209216) (lf 14966972619) (lf 14966972619)) (node (lf 132506722107568) (lf 765688905285664780) (lf 132506722107568) (lf 132506722107568)) (lf 1035922479140667403))) (node (node (node (lf 1269899) (lf 112159515148364) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 8043735273822407524396) (lf 12550824083) (lf 12550824083)) (node (lf 1843413) (lf 8412724220483030745172) (lf 1843413) (lf 1843413)) (node (lf 3326235) (lf 127556100014100) (lf 3326235) (lf 3326235))) (node (node (lf 14161240211) (lf 8264916049926136627228) (lf 14161240211) (lf 14161240211)) (node (lf 55531042054213) (lf 1026938369496236086) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024035) (lf 792710503452475400) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 936839987327189024) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 8855491083462813499420) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 8634085135074296856634) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 909818389160312840) (lf 131407411765419) (lf 131407411765419)) (node (lf 123154362793995) (lf 1044943977012838448) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 26941055131661) (lf 1035951066443415592) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 8486421118188385828936) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 7231817308207136849932) (lf 8121147447) (lf 8121147447)) (lf 125351036895243)))) (node (node (node (node (lf 1106053) (lf 1053944574500093959) (lf 1106053) (lf 1106053)) (node (lf 4228243499) (lf 1053936877918666796) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609772716176) (lf 8634112164368642523208) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3195139) (lf 1044926382410612748) (lf 3195139) (lf 3195139))) (node (node (lf 385035) (lf 1080983766396960858) (lf 385035) (lf 385035)) (node (lf 104466155454618) (lf 1008900882584829996) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794261) (lf 8486529212276024311894) (lf 1794261) (lf 1794261)) (node (lf 3424553) (lf 107756703186966) (lf 3424553) (lf 3424553))) (node (node (lf 102815008792731) (lf 8855274910680699322396) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412670172896167501956) (lf 1080992560946430006) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127558718603428) (lf 2147663880) (lf 127558718603428) (lf 127558718603428)) (node (lf 3342687) (lf 936859778536783904) (lf 3342687) (lf 3342687))) (node (node (lf 1026915284114751620) (lf 8053506088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167947789) (lf 981896874993221696) (lf 5167947789) (lf 5167947789)) (node (lf 62129856897103) (lf 936853181466918920) (lf 62129856897103) (lf 62129856897103)) (lf 3624206347))) (node (node (node (lf 872488965) (lf 128649974513671) (lf 872488965) (lf 872488965)) (node (lf 35737416622121) (lf 963864884029161516) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 963882478497087564) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 122052099096596) (lf 3293449) (lf 3293449))) (node (node (lf 1695879) (lf 1080989263955099748) (lf 1695879) (lf 1695879)) (node (lf 1441187619047604256) (lf 1080966172666970166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909938767) (lf 8855473103149164445786) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408183) (lf 936856480001851414) (lf 3408183) (lf 3408183))) (node (node (lf 1279039888305635340) (lf 8855337961075482624028) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486466154191170060422) (lf 8855337977568157040698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 891797393312530440) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342703) (lf 1044931881713664038) (lf 3342703) (lf 3342703))) (node (node (lf 126455515504774) (lf 123151745286184) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449747535) (lf 1035945568885194816) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 127556905418760) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 94561624227851))) (node (node (node (lf 1368199) (lf 1008918475777507404) (lf 1368199) (lf 1368199)) (node (lf 131953275027600) (lf 8855337969871575646252) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038163) (lf 1035940072535146572) (lf 14967038163) (lf 14967038163)) (node (lf 3326229) (lf 792724797103849492) (lf 3326229) (lf 3326229))) (node (node (lf 11879456909) (lf 1026906483658653724) (lf 11879456909) (lf 11879456909)) (node (lf 15235342531) (lf 963882476215304246) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818512) (lf 1035953266674679908) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 7674728324857902694426) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 8634058096983858167836) (lf 14966579355) (lf 14966579355)) (node (lf 14027399365) (lf 954865383637680186) (lf 14027399365) (lf 14027399365)) (node (lf 131957033582820) (lf 747687700647411720) (lf 131957033582820) (lf 131957033582820)) (node (lf 3187075) (lf 7674737340853250474026) (lf 3187075) (lf 3187075))) (node (node (lf 102815948431523) (lf 1053958868151468072) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1080989262411497536) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 891789696731086860) (lf 811091) (lf 811091)) (lf 94567060668460))) (node (node (node (lf 42334217805837) (lf 1053958870097805396) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 8634031084182186917932) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8486529211176512684116) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 127556502716436) (lf 3522845) (lf 3522845))) (node (node (lf 1243008891726479364) (lf 8855211860285916020764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 97926681079912863791333380) (lf 117655797940278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 936825693675814920) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 127554757672992) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 837764092583575592) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 8634103149472806371386) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 792726996127137800) (lf 130857655943338) (lf 130857655943338)) (node (lf 85770966990876) (lf 1044957171152568368) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 11068262641749675245580) (lf 1053967664244621352) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858317001) (lf 8412670170690432434248) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023655) (lf 765688905285763084) (lf 2023655) (lf 2023655)) (lf 128652189450294)))) (node (node (node (node (lf 1597573) (lf 102263910498362) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 7527109346167288709164) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1053952272021405768) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 1044931879968833548) (lf 3318163) (lf 3318163))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 35738356244535) (lf 1026915281094344748) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843405) (lf 8855473100950141190230) (lf 1843405) (lf 1843405)) (node (lf 3244331) (lf 891802890870751254) (lf 3244331) (lf 3244331))) (node (node (lf 120409073901723) (lf 954848888547180572) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 918836583665762362) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 104457765568520) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 7305703376888051138596) (lf 3490145) (lf 3490145))) (node (node (lf 56628540153895) (lf 963872580610506792) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980293) (lf 1080976068271767616) (lf 13758980293) (lf 13758980293)) (node (lf 13503521126143666798638) (lf 909834881834975240) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 112159246352424))) (node (node (node (lf 1409392645) (lf 9060679744) (lf 1409392645) (lf 1409392645)) (node (lf 35737416572945) (lf 1035922479140831276) (lf 35737416572945) (lf 35737416572945)) (node (lf 186922681532436) (lf 8855419052257054507084) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244301) (lf 855768595756695572) (lf 3244301) (lf 3244301))) (node (node (lf 7600842271574581133446) (lf 1080990363466727526) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4765294659) (lf 119852807749686) (lf 4765294659) (lf 4765294659)) (node (lf 12913148743045081579550) (lf 1080983765390327898) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 936859778536783894) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 8633995046589074866204) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 8043699252721969889338) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 90162369658888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 7674728331454972461094) (lf 3391859) (lf 3391859))) (node (node (lf 26940786663433) (lf 8053588008) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1008926169741606976) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 1071971067906097160) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 918828891043889196))) (node (node (node (lf 79791760605864921497911300) (lf 1026932874555457612) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691405347) (lf 8043699245025388494892) (lf 3691405347) (lf 3691405347)) (node (lf 16577650887) (lf 8412679184486756958292) (lf 16577650887) (lf 16577650887)) (node (lf 3277079) (lf 127554489204756) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 774704901438930972) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1035940071326974006) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1053968764695822438) (lf 15101321425) (lf 15101321425)) (node (lf 3211591) (lf 792723697592205344) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293649) (lf 1008892086491807772) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044949476249747652) (lf 8634040099078023069754) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131957033566408) (lf 936838887815544840) (lf 131957033566408) (lf 131957033566408)) (node (lf 85770966892555) (lf 7305766433879904206896) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 129205167022243) (lf 1026938369496236072) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843434569) (lf 126451891093568) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 127552744226828) (lf 2023603) (lf 2023603)) (lf 112155286749191))) (node (node (node (lf 95118293082253) (lf 1026938369496236039) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512780695877238806) (lf 8634040091381441675308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 8634112170965712289876) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 999907975236206612) (lf 3244321) (lf 3244321))) (node (node (lf 47832446984211) (lf 981870486713974812) (lf 47832446984211) (lf 47832446984211)) (node (lf 125908377182403) (lf 119854821228598) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 2147647496) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 127555160375328) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 954857684640038952) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 1035930176930496570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 876645) (lf 936842186350477320) (lf 876645) (lf 876645)) (node (lf 954848891969896476) (lf 8191246189211708604484) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 97318390243469) (lf 1080992560946429992) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 8412679177889687191624) (lf 132505178579145) (lf 132505178579145)) (node (lf 25233924214) (lf 891789696731185164) (lf 25233924214) (lf 25233924214)) (lf 9329115190))))))
set_option maxRecDepth 524288 in
private def p28050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9a364c6c90e6d1c5636487168dfb1b2437e44f18e2a13c2391c7150e691a0639986808c2f1d6430b46d98eb21b62342c7590d0917663a285d88cf31d0c2ec46218e7a1762278c72309e1054e33c8152802b188400a461d8c3a005230dc61b0029186630c80148c2f185c00a46138c26005284ec2830292085c1534ff780a63fda807c0e700a2403a0d8c05703613f360388fcc9f9701c47e5437980e60de2046c06d01190226036808886f701cc1bd437f80e60dfa0dac057036906ce02b81b2836f015c0db41e980e207a20f0c07103c1078e03881e283cb01c40f241e780e2079a19ac0590669021e0368086810b01b4042408b80da022a7cec06f1f3904960378124824701bc091433780b20cda19cc05906710cce02c83329f630b4c7d841b980ae06e284dc67f02c11a6e34d81cea09f140401950318072033482790308d571cec3555099819a40c284bc21101a20ac412150498292014c13b90488d8b144c18844b7825603da154c4b70212198436382a8896f12dc36282a88677016419d50958b4e183a363c7150d8d1bd636486f4a12718ec332c7570cc942460708102a11f00bc18a4fa380de055c845464980e23e8a050c649014141660299058a11b036c1e380bea117036c1e480be8d131a2403e46558e661952844c5bb07e1421e0349032a10b1b743174623809e01ac311906ea107199c36f464581421bbc32250678586419a7fbc2151fed420606d907ca0ff1b7c377c7590ddd41f60388221017d0df6039837c8c87013c05086430eae18bc02f80051ff5407612680be8dc3028480e81048c8f028432186470eae1d1c31786e100ba001c193438180e60e0283dc057044602fa83cc14900ce41e2348c2770d2141e6073907784ee40ca83ac03700f941ce319869ea0df0ec402782c320dd41c6027906f86860ca2835d06b014141b637b83f0a0d7191c319805e8c9b19340505069809e0412833c56906d5419631986faa0c70bf428c50618c8602827fdcffb03551b1636280a08e7f1d6c39f85d8a0bf171c12b5023809e06f401d805a8d6318cc3585005819606fc1078691809e408c38a86910352003c0029004a047013c31b866120451b1632487330d8941762e38252a0b707ac127505981ce051c034828304ee044482490578cba19a2805c0150142402c30b46a38e2a1a8a36dc7470db51b9e36486e6a0ab170c12b46898d120282829c6450141414601c804f019604b402e904f8ca203da826d03b0575412e319863ea093039c08141cd85060732823c423095a11f239cc0570e71411665783631895410e03481cca083070c34c8750a07f08e415d46bf8eb61afa81ec6a30e2a1902817c06d01ae07fc817503b8e9a1b3a30fc61f0df906c611181b08d331cec34c4ff581423fd402e46298c521c1239cc2230e713ef620b84d88e1b1d6c38646cb8cba1a7a35ec6bd0eba1b2a3a6c74f0e99192e32580a08e031d6c380469b8d363ef4121462d856618b435e46518ca21d643185039879602fa34ec1cf0142402c34e50378eae1a6a81ac16f0a4206b2346c7470d1918ce3a38632a063014c0df9030a0670144050901d02111abe34e86af048940c601c805a8c7b1d6431e46ad8d5a0912817c047010940b63ac869ca04f014c8135019827e04bc050807b0d13190c3ab863a8c471b9c30fc0a10c46193230ac6890d22185430f862f0dca4062815c6470141406680c805ea0531d1c370502782de06aa812c2c308960cb2811c05b0006040a357c7590d5d408603983c5017d407e80e80a0a037406c050465d8e8e197280ec65d0e8e191a80dc6491f72040a359c61f0d65406600383288cb31d5c32c501780a200ec065901580b602847facff50c5d404e117901180ae06c2335c7330cd540068008688a01f051c081500d8eae1a22333c7590ccd1b763ab86dca0171d6432250098cf6058a093c06f024d401e053824e8cbf197c399868ea00b040c02d90038cb240063ab862e8cfb03dc33e8fff8eb219427fcc0711ff13ff630f86909ff71a44050861f0c953fe611581e49fef05bc0d446ad81421ab47fac7570c853fce02b822f0e7305d40d846278c4e1ce2094c06f02511aee2d5860a8c5718ac35d4ff182f605f42f34fef887a17fe38285ff0c5318a43a946cb8d960ad27f6c5eb0bf93f567ea86bc8c4b1d3431286cf05653fae2f8832108a13fa638f86290da60ad2316c62d0d953f9e0bb8047032d3f9615a827d1fc71b2c35ac75d0d693f860cf827a8e831d042ec4fdf880a1732381c74f0e051c2e385875d0ce13f7638887210d813f6e37f8fd98eba1c2a7ebc70b1fab1d743a44fd3821e23c27e8c47d1f9f1764387874f0e811c1e3ae87069f9b060411681e29f9708ac0f04fc98bfa3f1e26b84178e9a1d3c38e440d881a02ac20b4fc5883610ea7e1c29705363f0603881770456078a7d5c2d31f553efe03983cd05a60e027dec7570d593eee3718fb98e66197a7dbc3351f6b14ac29a85e69f6702c405b80329f6301641e683329f5f0f5c05f4fad879210527d5c073079a0de27d3c073059a3e9a7d4c3c700b20d2c16583349f4f0e641e283789f4b06540c680329f4708b40f247258eb61c927d0c36309013e7e2f685fe9f3b03bc0924f9b8bde17fa7ccc25d053e0a120dcc179045206e27cbc4ad084611ea7cac19f0385) (q (ReplayFast.packedGroup 6 0x1ada6f6cded1d91451e1619112a28b09f42fe91438c561d5271fc7050ea63e6a6f6ce3f026637b28a0c12d025e374a2ebc223227917462e885d708a105fe0bf81810bcd44fe034820d0c9544f60ba81b2a0ff0ee4161832d20fe0daa89dc05302d6184a868c2cb21a144e61de82c30a420cb289bc0e70dc144d603583bb0e4144ce06380d119d506160de816b030944c606b81fb011144be0aa8291024544b61ea8338a25708840fc912982ee0782893d119017e01bc14d512587120e146ea50e7a1ce0c9a328c0f70ca20172891c3d50c11398610782131cc114ee22d82d70c1214ec19a46a58d921a9281ec16f00f240f482151218a7e06ca88fc14701ce044288ec225049d419602e906507e1446e8258078a23301c411580bea22f03b414784c70251445607080e71b8d444e30b8630a223099c15746e180a21b82839d0732085442e0f7903b82de410a80ec04b006538de106816d03da073a124c5bb049123161e98338862f0f3418b48c19c6e116c71948bd8282407c08348b182aa0a4411582ae89870a447e542598986135a128c25901520942450c41b08790c5e1698334861b0c3400f8316809301241d08895859a0c3a43ac5e30a3121860c88272906b155428a47f183221f3e1338272859f178428b851500960b3c187478983b60a6a38dc4f50ae5105e20b85fc8ce31d4c2fe44c38e361c74380874d087a174c2fe428989f213dc019406380c62304144858710c10a26144849f1141018e14488a100c61e2426140638512228403184c3893e218223fc24b2039018e3f882891142130c262847f0e1e1d343b8806309be1734338860b044a02fc126858f0f9d1fc623f870f0512228424f88610f1218242f490ff11891e262d3858111791c4e2d780be8ceb40ec15a447f851211fc45046718bd217f4462447f80ce01ac24a849d10e90a2614486c10e2211fc3c48675222111fe033806b094a126c43a42898e2622c43f8806700d211fc3c484a710c2161c2c0858f118222f43e784f50b4e182c2ba829d03b60a2223fc06700d620d444386711fb211fc460858710c212642518875912a43f443a447f906a221c33a86d30ce23f640ae847f053a0ad223fc7f100ce01ac306860b0956169c23f88bd112a1604885471380ce01ac2c588610932129c25188950f1221d487e87130cee44464438834902b076c2ba428985122052887c1db221b099c14a510b89322182884c22d220f05dc0f1488780ce019488247f18bf2221c46287f100ce01ac03288351f361d2c339870d1f2e225424d8789220b057409b5103a08e440638790ff8e9a17f287ec41d090143ee2fc8610a1f3014c37290291ffa43de815800b035543d603583bd0e4143ce165834d066543c60248086a10b0ca4842805ea1df014422587431f760422876c13300f10a9e10882b1054d43ae27d8572a1d300f41a0832921cf421402e50e5844a417a871c495093e049400d8086891b12347ce50e1890e137c26890df8bf2182a86ec14d04ee040a020c0c900820e4c03e504f86ba1572281c503209d0b5616b82d50bcd400680081aaa1b70f1c19a50d98b5a182286bc41d08f543562568162a1a705ac81190010351417e06d905ea1a30d3c19a50cf8bf2130430650cd8b661822865c4f50a2943262d38576a18f05641575005a00a19a2862c22502b2422a7d7c1591f5d430e16883129f5f08cc7d750c189ea15e285fc6530c7d0fbe83283eea157040c85580f68ab316e42ac50bd872601ea85dcfd90e32135a85cc3c7066542de1a78332a16b09c42f350b3820a197c0d650b19f72186a857c3c7081d42b602280f6a157196432750a988960422804c721201141b6390906ca14f1b0c2ec467d8cfa058a82bc10520ae044a83cd079055d429632a861aa0cf419c04250a385960cea850c2670535427e222851d06754246319805ea11b0abc2fc90798466182283ac2bf065141c62fc8608a0d30ffc2e746af841a1abc0e75067894e0222830c2cb069e0c4a828c6f707dd40d62898312a04b1c2433c501981ce04fc31d86650222405e14082aea00b194c07b4ffb8c56176234dc06903da05b434d42d185a20b3c2f34fb78bf2130430442a982a20aa234dc20d0d351a2603286888ebb014c7fd475b818a40623acc0591f6d188e1dc86228c2b015430a47578282405a0e6c06903991d3e03590668e8f086c83c474580aa40d23a1c3bb20491d0607190508e7b0504848473b80b2423239bc14120d11cd60a090048e670ecc838472d80ca41d202fc04f00bd016e027805a80bb013c02e4061809e0182088c067022106a602981a880fb019403e41cf80d2073a089c06702250456033811486530154194407980ca01e21b3c06b06cd0c9e02a8326865b0154196432b80aa0caa0d6c053035906ae02981aa82130144084410580a20412083c051020d040e028810286cb01ac1b2436980d60da203dc06500f5074603481d086d701ac1b5472b8e9e1d0234bc74f0d2d1aa63ad86a88ce71d6c33946198e8e1862343c7470d0d194e3a386528e431d5c83046138eae184a376c7570e591b5e3ab86ec82a71b5c0a946d58dae1b52361c6d70d8519de36b86768e3f1c8438f47118e421c42384c7210e111c1639087048dd71c8437546758e4219d2393c73b0e551ba639d86e88c431d7431047178eba) (ReplayFast.packedGroup 6 0x164026876b0eda07ac3b890231e563b8c729845d08ae03842f387370cb618f439688931c163c8c024841f00d63c9a449c0b5016644423b8c059009a18bc31886590d0a041408380090006003c07087211ca6066c0c3476d816a029402c876d0c5e408c7299099049e3c7a3b6c059009a008c32c8105020e002407080e704ee1c847218e6d042a130c732476b816601640a6814702823c0c7668f1308ba115c88b85e68ed3153c2fd85488ecf0dc42b9441f84ee086c45e436587c6010c02c8dad06ca0f741f5833d016e02cc6848d4b083e1114291c4750843125c268441f80b2348c0a080e100ae35b4370821d043636c43038d9286cb016403580670ece36a469b848f0dfd010e1ee83e906860cfc02188cb0c021d2c3a987010e3e0d9429188791f8a10ec26c8421083e107444b87691112131c6944769867a050408286630dce0cb43a3c51d0ab9148e1f183e90086128c435436587d2010c46586010e961c041a183dd07d637046958d1101c20d9402b83431aea34ac3b9805908d222246a98321028222fc29185f70a96086c3b54365867e0f741f183e9067a11d443c844508760d9420e889680870cfc1a183dd07c60fac1ec833d00ae009400b80431b8234ac6ba8da50ed211143b6830f06ca172437f86071a7a1d1c6cd476d86860cfc2218da48ed7181c6cd4365868634446958dc11aa6050423b80e122a2041469e865b091e1bbc1b28db68ed3015c1a18d751a560f6419e84751a22354c07081410c361da46cd86070b911da602682770436406c3b583210ee1186e2fb91848a47015c6ba804d2036193413b86c91b3616843038dc280870cfc1a183dd07d60fa405b80b30042010c6d18523092e1344222861b1a6a1294092461b9a42015c6b5804d00ce051c3a38d910c0e369c10e85211c79148e19f83431a420cf423a84451a92341c0a080e1020a1984391852286cb0b0c1b245239a42015c6b591991b22181c6d3821d0a3f14842d0428f828e44da021c443067a11d41f583dd068617e42228025002e0c4c289854f0a1a0c3c02b8d5108ae131c2f3825b0dfe0a3c0218d0119f633f428f81410e8e44dc682821d0c0e344a147c0571a82345c697851f028e1d1c89b8d47043a181c6aa404384b6009400b833d0626144c2a7833f06860f741f580570a46346c68c851f008605ac1478d1501c6186c10e820f1a5a170c68e46ff816600842538124851f02cc010813f0286345468f828f0251186e02690530c9a185c373831d0ed1148e19e8057009a03840a081050cc619743738769063a148c6ab861b205601940358ced009235ba30dc04302820384082865b1ffe3ee40598057009a008404b861b02da35943b686ff22a234c414981288edb010c07d46ff883a10ec37f8fd908fa04b407b452381c2096c28f85230dc11da643988c3065a180416187491fb2435c4494523834e06743ca451f80d6019c3b887690eda43f428f8523083a3f3a6a8c057009a18246b98d291aa2343c2e1814101c2362c6b08105041e1d8480f5199809a09dc10d87631179358602b8d731ac206ec6c5519784ee406a8cad19319fe33940978cfca327464c67581311a5d464e099812d19d142fe03d90bf01f11dae37084690ed5464612f911300b9463e009800521091b6601e805d05ee1b64318518d8b0a22727c9c84d0b0a210a683c0591a0e0d0c1a28e709a0f0164684833f1a0d370602c8f9306863702874c2bf21d13c6e02c80571ada3c6c0e08f308fdb1fb40cf88aea3171ac412251898fd2227c0cf87a4a04b02dc05290249b3334a413b8d98a30f06ec6c6518580b2015c2d5854aa3071294253830ea2d745ac6a9518183f2093a2a4c05900ae13cc2a450258932103a7f5c5f1204a3faa724c0b7014a39228bfc0b7004a0e6c2448378a2fb18d43718343064e45ee003805c854f050c1535165841e1d7230ac61503553f960a381491fc942f67f182b4a12703240a5813108f242f48499164a2f305ac8bbc21d0355424684886faa2eb1b6c37851739f660cd28b8c3d5066945be27d857aa2db14e489e516b9dfe06fc77951698742459e1668378a2cb038c0988112a2c7084c063902aa2c33fc480846f386ce167439186f2a2bf11e408a515d80d2019c6bf82911a75456e0a380e702114566028814f0c95455e21682db85b6179a8aac2150359454e0a68108a2a3051c073812d20ad1c4633a86008bab0f442b582db06f5174e27d85d50ba643ac2ba8361039211ec7ee82848d831b04388847ca29f12840924fd180ae06cc01480be8e1709740878fd0826f1c2c09b514d8b56452e2fb86089d8f13cc76348958a2e14540258894a29309ac1394083810608128a2c2fb060a00ca847c01b211d4006800805e9d8f154428a46bb8bee1aea746c2c3201539262e084148cf30bc433c8705087537de178843a9bc701b403891448c3b37dc30e82831bc538f62d087230c95378e036806f1bc618726fbc0711c7a37dc09781311c9137de71e806d00e2373c0968df69c5b107421e4de39d8e09dc7168e8d0266378a294c5290bcd3b1e036806f1d8a38ec0998de89c7b01b4038806f1bd63b1c0998e3ca28b06441034dfb80e601c48644ded85661b3c3a686008c3b01b40378dfb1bd913c6278861ca2830a743064e4b8bde45126fdd1411c9604c46fd4ec98d7e))) (q (q (ReplayFast.packedGroup 6 0x349a44bcd071a191a1e10a8d7687db016402b83ed1cb6340427183ed0d0e016472746879a020cf4343803d07da09640a280cb016e029420a840f00b201347408d931c92171c7418e69078606fc02d862f226a1c8473d8065112d3406343834507da016473e46f384ee1cd2343c3ed02e60164738461f841e1d6a25ec7150cc50fb619e817306820d0c1f68e7509c61bca1f6c3411cee05ce19e8017004a05cc163c443061d0626289827282e7127c0b98189067a0b7c12c82c7089633ec71a86f31c710b1e0b9825903120efc19e82df07da12f43798e35029e0b1c1d58dda858f0cf416f86f300ae397471a83830166013401084a70932049472882c71c8912f61d28e8887db0efc6868cfb097a0e641d3814f1a16339468880b7014a105402b8d01009a39242e38d131a0644e4814916282e709640c483bf068633ec688844b02e6135467f4173897a05cc67d814f070601341f6842101920eac67244218c3e0fca1f6c3ed084112f6032806b19ca0e84685442182e633ec0a7804d097a19320c4c25900b222f473e818909aa393a0c4c0591a123a046c98e33029e0ed406780571cb60cf40268025002e10846b0902b0c9a1a1c37e818906220e0c1f985b90abd062628385131ca600ec0de816b0311108602c8d091d02364c1da8e3300ae396c19e8025002e393c24c83110842144c3b78e53037a1d5a6c9c05700b2396c107821d1cd23a0c6b2c5c30691358605b805900ca01ac6eb91691cf5355e0e58f989aab18a430048bd89c622f2163c0cb058d22f619e80b7014a22f225ec7150979343e314843a9a0b057426d42c781ce0b1a3b5c0cd037e083c39086e10c5e000c02d46e982de1d72310c215204d17460de90d28a971ec411e879a83e707cc396904b00b5143611a81bf1e3513a60e48f98884b127c1874349816a029412b43079e0e0d0c78442c585be016402b874b0ea21ba428683490a9a179c2d585b104b622a4452873f07ca13a442b83071139096612c833d00b2015c0128017058a396c684854b1cfa341c74085d1084a0c442898620884b096416280591a12152c73e85d1115a1dbc1a280cf1a0e015c72d804d0ed611a4183887d084a22723b5c0591a123a0468380571cb60cf422e86219a0a394a2e8c2c500b234242a58e7d1d02033c68380571cb60cf4012801708de1174189876b1ca510962f685fd0e961d2439287070ba211442858425084e00ec0b5911320451086683833d0841152e02c82c51cfe138412c82c50a96016468480571cb60cf405b80a5082a171c6aa8e68858b0cf405b80a5058a0d0c1a086211d1239dc74584e111791886162834104b20cf431086f31a1d35560df87a49a1f0cf41a083431cea343c72a844308b9343e02b8e5d1a0b06f43d24621867a0b141a0834300ae009400b862109c2397473a8e51019611bc22e83131caa1dae283876a8c43138c7434421804a005c237830e858f04bc02442c59a220964687842108d622b43b7844500ae340467d833d009a0b1c68683b319fe0504069841f04f20b12163c4451a5233fa0b9c0571a0202d4052821d041e344c82a8d0282e305cc0b88620858b341468942798a4208748159029065a004416382c5206609e413a8d518bfa34f631087488843343c26e84209a0b181c68244218842343a286c50d09f62274696c57f1149096619e80b7014a134c02182591a1a103c67f8d2d1a63128c23a4d2d9a1a134c19e84451a2234a667d8141016e029420a80571a020164684804d0b8e39246818d131cc203441e085210dc60cb400680110dc11b8e37190291f7240ac00481049a3f1c8c2d04d1989e6145a67ed1871ae91bae375875291831e3c0ae883e917f1bbc345489384361a4212cc043067a02dc052825911260d047448e77117b0e94207489384b2152e02c8e808a8f152c2ed854684b3010c19e80b7014a016412c8e7d1126105244bc39d1bad224e02b80591cb639f42e38e69037e1dc212cc043067a0d043798e75088609623b8c7b31f8e180212cc33d06821bcc73a80571cba117472a81bd04b11bce05b80a5081e10542e38e4900ae0e9472c8e791cce03340df86f3073639ca379c0571cb2148410e83c11c6202dc052840f070610542dc80b501660134010802300d60b0c37985610ad2398c0f181eb0d5a40940a384a7024a39023b6cdc9028237123b5c03b0ed511760128017206909663d982590f410d9622284748093019401b807b0c7e18ec319865d0e42016c0cd81028087012419e804306ca11d41a2805908ba110c7bf4511826642fa22ec04908430cf423a80b7016610821f5c3eb1d9a04c46ff43eb826604b46f84049888a0d941a2804307ba0f8c1f5833d00b2015c0128017004611a402483131a0e3acc79d80e11e0e1cdc32d8fb90c7a18d481190991e4a3d8c288819680930124222834500b2015c7bf8d071d663e0479d845d08ae038478387371f7218d48118f250a1e42d2288c1eb03fe1cb47104049888a0cf402c8057009237047a58ebd1d02117422b80e11e2a1cdc7dc863520463cb428890b48093111402c80570a1a01247538f491dd6396c22e8457007203842f387370cb63ffc02c80571d4e0384059802104ce03dc095812d02463b42024c5130a1a141c02c804911823a7c01c876b82d606f481186310d0a0622024c507088a) (ReplayFast.packedGroup 6 0xe405a80b3014a008409583eb02460a040c38f03029a086c34881bd1dc6093c0f581f902ce3bd20c3c0210166048c14080b5014a01648978ef520b6059e02b80591dd605bc10a80c300ca0cf40268025002e410c34f86a30c66186432090230e5a3b8c1c182e11e2a1b14783414382e601640728e9901c2015c77580150166008484c820f0c5e40dc32c90dd1e06050c09581671bfe0fac89781231dea0a04885416782e600540728059028604ac02b8eeb213218bc31b86b30c621a14806820f037e033401c833d014a005c04281eb048a3c542dc805700b23bac0b38ee303fa3bd43a3902682cf07ac0b58585030d050e02c8e9901c2015c8188eea81cb05cc00a8039067a016402b80cb05c607ec1a381bb013602740a081431d4e3aec7568345008642640df8eb31d7a18bc31886350c7240347ff86850d021bf40b383f3086e03e400780e50352392c23788ac87e7016402b8ea7004a005c22e830f06263a7c1c1850702d60fcc11e8186837700540b9833d00b2015c0dd8f471d763db42869098837700540b980cb00720cf402c8057068a010c0b1867f0c66194c02d81bb0cfa42647538f3b0a223d2a33ec0591ec63dbc756851188ba038421b80f8868f14440218015068a0d1c0fd8173019600e419e870901c2050433e404389a6010a384c059004a005c8c18eb28a230d1c0fd82e3002a05cc02c8ebb112e01643848ed900b20cf405a80a504ae3e3c02b80591e8e02cc01085c31f22126c10e812905021442384c0591d760cf4679434783f60b8c00a8173067a01641a387091d763b6444b8cf3a23e0a0402c8ebb0072143402c8ebb00ae3d1c06580b5016602948118f29049e07fc89581eb1c4e3d5c03c905920323df244bc0e100724012384c015068a0e74237846b0efe1e043c78671883617b468785fc889b1c0421d43478ebe00540b980cb067a02cc0268021024a1c241a28671068e0e74269844d028a0ed4804467180b2015c33843478166008409280590436085444b912f068e35947ac489780b21bac7bd4709804202cc091828100b2015c7a38511043608547be912f1ead144602c8ebb00ae3d1c0658039016a029428690231e52093c0f581ff03f2389c81e8f568a1b050407080cb007218bc31886350cb23ffc340873701f2058c222843709a611d20fdc2e3002a05cc06580b3014a016402b8021002e04ac099812d0a1a3d1c75d8e271db20504042812303d60a04288902f03f63ca47ab902302d608548394511804202cc091828100b23aec02b8f471eda144484c81bf0d2218bc7be9037225e40ec7ab46718dd63cea286c173016604ac0108015068a1434092813300b20cf43388e210dd7009400b8499058d19c60528017010e02cc010852389320492288c0590042083c10d82151ebe44bc7a9450d825a04ac02c80a5002e0fac76a83ab010d1136237846b0efe1e043c7841b0bda0fa622887090ce10e76021878285c700540b98039067a02dc05980a500b20084271840f082a0e0c1ce83df0946129c24c83a5024a0fac3af877f07d20b8c226863f05ca38a42e38e1d037e1dda226c0cb00720164026863300b642642238ebd0b8e3ab2223c65d01c21cf40cc861887d302d405980591c423acc76a82e501c2406431f8f7b0cba43721efc0b7014a0cf41eec3a9081d0e7605b80a5067a103c00a805902e6015c1ce83a91c210e7602c80571d4e038405b80a5081e0e0c065803905ca144431f84370cba0d961b28736868f087410a8f5a8377143402c8f1b037a3c7a00ac05902e600546a581bb068e138c6d5434789a60164691814101c2041432e867f016602940698163025604cc0968cf321c634da0ddc0591a4605cc00a8d4b02820384082865d0cfe1984359865b067a0d1c6d580d30086058c0958133037633ca021c4d5008506ee06980591a46050407081050cc21acc7dc80571ada02940268017010a07ac1ce8d7b037607ec1f483df1b0a1dbc10780a0873b034c02c8d2302820384082865d0cfe196c81680571ada02cc0108069042a05bc370904307ba0a040b18123025a34da1a3c0591a9602dc052840f082a16e41a3839d007e011467983a71b390e761c1863d00b2348c07080571ada01341728cf3074e36741ce81bb1b5235ec16083ec8377029400b808503d6015c02c8d6d084a07ec6ad8d850376083c068824485cb04cc1724425814a005c0fe8084868f0e0c7ff863d00b2348c6a580e102560d1c67983a7215a36721f6c06902de185a1a3c03f05cb031403d4259804a005c24e8424802b016412c8dab002a05cc19e80b7016602940128021002e11bc26e8495093e12846d68125061e0de40438d371b3a36a46798045212509662718015888a0cf405b80a5002a34c4207401580b236ac0b98d231a960d1c26a83b5088e1134069844501c2015c6b6833d08ea22b412c82df008a344c2fe874902e2005445483e50946215a00ac76f009a16e400a889d0a9e462200ac2ed05ca0fcc37e8014868f0164222833d016e02cc2918dac84b317f4375834682e7016412c83ed1a0605cc684833d1a2233ec67f844b1a5105ce0b983ed112d358602c8d491a9e0cfc6a54d1380b236bc6d2833f1b79343619f8d709a1733dc19f8cf09a0f360c19f8d889a0705cc1f68d028d0f083c3434d0389c6225a680cd21067e)) (q (ReplayFast.packedGroup 6 0x68c7ff83ed1afe0c7c07b41a38cb6068c8294123802a01240c381431a0e083c6b080d1028205cc07080a5009a008400b833f0766010c09182b11b220d1c0b1812b025a34d48978d7900d204cc2108d0b0706021a091c20f01a20504026802302ca19fc34181ef0cba1acc034806721ba091c6bc8d351b2207ac2614085802a01240c381431a0e083c6b080d1028205cc070804d010a048c02181650eca07ba091c187041e3584068814101c202cc01081f321ba09dc330865d0d8e19fc1538161050204ac09681231a7507ce6d08045057e35840c38d9702820384026876503de058418f82791afe0fb482940858092050c00a8d071ac20ac404283c107660efc6df81f31b2d02160248143002a341c6b082b105c6342c0c3820f01a205040b980b3014a01340108017063a0cfc0218d91068e058c095812d010a34d40f58123225e0a046bc816f20861a8c89f43478282038402681ef00d2019c6bc88b11a690c766b082b1030e083c068814101c20cf40268da11b2e0afc022831d03de414c1f68d7f063e058c2698306863f0084095812d225e34ea18ec77304821d82183c0e10dc21c84222864f06390b8e00a8049030e050c683820f1ac203440a0817301c20134032803f026607bc0b1816100860ac46d08d97057e09e439083f30c9e0bac07c427987820efc6df81f38c0e36ea0f7c67f0cf6197439081a3863e04120a1c349002a01240b981431a26170c0f783c1030e14842dc8d610282005c0d18da101a6010c0f9806900ca1dbc6bc8cf1093e44c20f9c21d009a38f20d1c015009205cc0a18d130b8607bc1e081870a4216e46b080e1067e0afc0f981a3089603ec7dd832c8347005419f80491b7613740d187710f4907ce00b806900ca01ac6bf8cf71b660e8c89841a382e6005402681a283df36fc19f8da68347087429083c1057e011422387310b41061e02b8d0d1ad5050e19e80b7014a016402b80e5028617142a38dc309c6409420786ff094e0ea48c987870a4235d20a1c33d016e02940b340e5816e02940c34049802a05cc19e80b7014a0d040d1804901ca0d1c7868143030e3be20a1c057068e3ba407080b7014a4264317865901f63c2c27083dc81cb01240d18015068205cc01c80e1067a015c0728ef31dd237d418382e301863b6c1c181431dce07040f940e58092068c00a8341067a02dc05280e5117a061c78640e58092068c00a817306ca039406180cd1bf1039619e82e307320e0c07080b7014a09e484c862f0cb203ec0f780e51c0a16e4270841485c702dc05282e283df4264318863d007207bc03e42798072038419e804d1bf23bfc13c83071dbd039601c80e1067a42640df820f0c5e18c431b8fff0d6609140f78e071c02039403582c3227637ca0f7c1eb01c24264317865921ba18c47ff863d00720cf40268021004609e403d81ef025604c428680e51d9e3c142618ef68a1b3b8476e912f1d850d9602481a3002a0d040b980e1067a02dc0528ef92132083c31786590dda03ec86e8f0b1e02138430384151e1e16e42864049834600541a081730072038419e80b7014a0134065814109c6103c20a8383074a0ea41cd866306ca19f470d8f6502660ee4024467d8282032c07085c70b8a38947c6813307820122331c0b7014a103c1c1841500ae01347a08e0f1c92171c03282e51e863cbc31d83c104261c8218ec31d01f10d960a080cb01c242640df820f0c5e18cc32c900d0e6e0c8418f90f6863b10dc23a427980ca05ac13c90230636444a183c0c30072009400b80230a26039418881970ca60e0c0f5863f0e5909e60b581bd00ca030c811862f0cb2403489d8105063a026c0d541a382e6005433e8343068200e4070833d00b2015c0268025002e068c1838eef1e32110c0dd845d061e380c772839f00ca030c811816b228e3c5a0d1c015068605cc070833d0346110c0dd8365004a005c1878383019600e402b865b1f7218f431a82e500b6385471581bd08ba38320d1c01506860d040b9833d016600840d184a70932128c09284751dae11148a8812d0f1e1dfc300841d1a1d068e00a83410686015c79f8141019605cc01c80e1067a02dc026802504f2126c252837908ea3e0c222806b07720b0c39b86e10cb6198c30b86e703460cb213cc01506820d0c7c480571e7e05040658173014a013400b80871c46019409987830f1e18043a9871f09ae0efc225876b04f23d9c6b28f8a8cfb0d0c1a0833d016e02cc0128021092a127c12c84a109ba04941bc8f091f0e3b5c7c1844b08f2454228fc2bb09b6144638f86d28a1b0f0428f43f3807e0194070814105ca031431f863b0cba186439081a102050e9e32e8104868f02dc05283a705c7096420741bb804a005c1d582c6830f171c0b3c4e30829050e05b80a50b8e0e9420840fb829e112c08240e588ba10dc07d40799f020d147c74015802a05cc02c805701ca3bac0a18efb00f2059c0c381ff1dc606f40dd42e189c6103a0ddc0a5002e021c02c833d016e1e7c250840f0f4a0f8c788418780b20ea41d5818682cf029400b906680f3016401c8dff0186059c0dd863f00f207ac0fdc0b5014a093a0ddc16700b237fc0618e9901c2015c7758039067a18cc329865d204603e486e8ee3086e3c0c78a845d21ca061e78383451e21059e02c8dff01863a6407080571dd6) (ReplayFast.packedGroup 6 0x35423a1c5f709e6153239ec5f70a991cb608790fc8e330c0476347098306146237fd15707011bae06d82568daf00cc13786c5885e179a348c41d21fa3f6c21d468781aa41b2341cfd90e3119f601180b503d116f638f86d509b616f415d466382ee1462323c2ef1f8918fe0ae86298cea3e6a0c9c30903261462311c3ff0aaa0c041af461f8d7e3e6230ac57d19b9184e0ae81348a9317b487f453b86ba0d442a3450d82ba2f9225bc57d0afe2592246c57d0afe331222ec57d0afe31ea22acce30b0a336a227c45f0a751136067917c84930354124444982ae4382223c14f21dd1106067862283e717b40f9407987b201e221cc14b22bd061601d8184886f036c82e41cd842e0732212c3b90e9d108610c8744883f01543a141a1809606821f9c23122410fb6028873c81cb14b407243e582ae12321efc56d1f990f7629082c487470f4c22d90f2873b0f9c26b43898bbe0a521b2c6291f3d0d1e0ba9010863f088c0db431d8c8e000400690e6863705d40da430789ea145a172d00300b90b8e133829685c307b484b42c787a208b42b785b6858b463c30a42a782de455213cc25904f2161c2c28c4c84f3096466c858b18b109662be85810afe313a0f9c41b08a901e61a1807883df0a6c0fc8fc2822338946d28037022106ee0b5821b035106860fc8513030f05dc0cb417389fe00ca0a1c2cb2171048e29891708223030c88d805a81f314041b7857281cb176c2f08ff1044606ca032c4e71aa1010e2909176802b010c00a814300ca345c19e80b7014a009400b81a106820d0c74d83a51d2d01960a18043002a05cc088803906820d0c0dd818707060cf402b804d09321bfc07c83a507363a9475c8de51d1e3ad407280650772187c75540f989460e0c19e805701f23aa47608de71d220e7c22e806505ca038c75f81231d4106ee19e80b7014a009400b81a08223050c0218015067a02dc0528025002e04440d0c40f058e03e2088c173008606846738133007e019402b8d1b0286005419e80b5009a008c1c182e50c76199436b84a7073a349c1d284990736348437f8d25057e34541dc83671a56038c09f875b022215840728687050207a20d0c043028600540c3c33d07be06ec07c414389c60cf400a804304b203e6680834106863ada062c41d0875021620e844c809317dc2a4404382e6038400a833d00ae009400b8049010a050c062804300ca01d401f80c901f2096422186eb061e117437f8383094e464c1ce807b1a82353469f81238c760b0c89d40f980ae01346a98d751b6e0e2409140438092021419e8057008606ec6764043810a010c19e8258808700540b98049010a050c06283b301c2013407c8445030e05040698043020a1dbc456865d083e1b8433f820f1bda05920c3c33d030d03e60248085067a03e40c3c1bb19d503e60b98015009202140a180c5067a009400b804310fa0c842278449113e11d407c838307ca0c44454854f0c3503e600a8173009202140a180c5008622b42fe87550daa110444f876f01a605041d980e1009a061c0d084210b7a03e20d0c8ad0bfa083c10e81f31b1e14bc162418782e60054024808502860314021876f01c2013411a80f90fd2066c3d240f981a605041d981ef2036059413b82b2818b038419e8057009a009400b818700ca00fc45e8db31ae2353c1dc82c3028204cc062812307060c3c21b846f01f20c1c32786590c26068439e4123807e01940708141018a048c1724187917a061a0d1c4e108ee13420c3c33d037633da0a1c017067a021401282c7073e0212091c63f0c7a19740d18105013e0c6c1f94085810a048c19e80b7014a138c1cd840e8247005402480850246050c0b980e100ae01340c3827907720b0c1538d6b1a92360c6c8820f028203448cb42a781c2015c0268045054e35046a28d47041e053486e82772036196c8998fff0c2e0fb40b58d4305c234fa153c04501c2015c0268141054e36046b390dd04ee086c32d901b1ffe185c1f680c502d635dc6778d5905c312dc21242a782820114070833d016e029402b804d01a20a9c6b482b1042207bc0b2816109a604cc20783a919d90a9e068814101c202dc052804d041e40ac80d8247088e18640d2844b1b32138420a86bb0f5109e619e8057009a35346b78d871b2a0504068820f056209dc6db81ef02ca406c26983c11c9236e20c3c01500920214091814302e6038405a8057009a008c0c38d4d1ade367c6c38141057e0114068820f0346199c31e861707da05ac6be8d5d04f2130c0f08d39050204b488f427983d607f48768cf4848f050406886e0830f005416183b900920214091814302e60cf405b80a5030e138c20784150706091c25384990946011437f91930efe10e4177878504f20504024817301c20cf402b804d08ea1e3c22287690c0204143c387490cb617ac31e861705ca05c46764279a326015c0268d411a8a34bc899820f028e0c1a123c057009a35ac6a483f319e107ce02b8d8d041e35d2091c123030f0ea419e80b7014a0b82091c06700d60194674917f19e9021600a8049030e050c683820f1ac203440a0817301c2013404285b90246368415f804503e61d940f781a302c20fb430b812b026635fc0b58d0b084a357a0f9c187041e034405a80b30562365c0f9915d055d07ce6d08045057e05040c380e1009a)))) (q (q (ReplayFast.packedGroup 6 0x1d4431385968b2722b444f88a9014a02d412b80571056090479c8593114a22a4415889f0bd617f43a886270d32005442080a5016a095c1208e330ede161444e84f50b2e070c1ad87088b2f00541208e3300b201340ce8d8f1b0a3ab47b8835d06b6165c7b68efb1ec6033c0a0803d1fe9363e00a8e330a4216fc6c7858706b6033c7b58e35857e1b62719c05900ae3de47b785211e6d38c62c288a88493084c124444987921122154c051055138ae028901a9c5304fc7f246e380a21b8a6f9c1411be5389e1a2803d00b91a3e347863500b600140d5444d889a0d0c7dc87370022000c873428f80ce0a3a1b2c365087938968a685ab0d76153c86285ca932711cc24e849f159e11ac5748ae116322bcc17586708e2740fc4c945ad8b5a1c4a711c15d09b1338e7118ce30b0e316a711c57d0b023172710c26d0066046421780f09c3b13dc17f851499df199c31844f989f233ba14cc03302320a62104c2070412092c0f44e1b8b52382c2e64e1583da0aca708c58f0b062d1a707c5a50ae937e62c7858317391b160bb8df88bf717ec3624dff80e637fa706c159052d380e05e8e029c17088411385749c0f08840f04e058172401a701c0ab049d380620785cc9bff0b34019437f86fe13dc166851899df00740188cee9bf302f40f04df381c204126f8c569039d37b616c83789a970f4c19a4c8f88960a3a44bcd4b191e31b21bec89706f9379e6e085e69bcb15e42d481e09b87145c2f182729b8309a413580329b7f3cc42258ea29b7736142258d1c9b733ac42258f6e8ed7014c3b54db787c6136a6d9d14904e609a40194db18322082218ec055063936b611382569b57064428c4da98c0a179a6d3c5fb0a891eee00a87ba9b470b2c19b4da187fa102c8934c8d883a106c6464d9f853a18a25d8c41d08362ec26cbc2f11b2d367623580849b3312840424117855a045c14b4d9785de2fd26cac2ab0b5e182a68ac41d1a29352e20e842318c913f61558d4b052905ce2fd85e709fa05ca6c9c4ab0c1d364635486cc9a4b10b427e8d2494e729cc2c18c789b1b2a7c2c18cda9b1316ac8a685cb218a17226c1c4a715c12aa62c6857f1551360626686089af716342bf8a769aa715fc6384085810a343e25387be99eb139c39f4cf388460d8c2568d7a99b333642be85830afe2a72544c4eb0be6164c3e9c19f0a4910061e784d087ef0fdc20047038e0635723dfccf319e9191616a833a823708b40f14085810a046c1338fc304e502162538084861f17b4881408594c212946af8a890f7e099c55384a5061e09cc08c810b1aa602142c78d431a8a21944338863139e3e9411c82bd15c217bc87f86cf0e1e40fc1598d5d21fa056c0af82a3095e19141b34085883a2a9c5338aa90fa61554300808514a91f4e1338d531aea1f4c68740858e960bac04247bf894a357c1338aa7094a0c3c08585811512160c20e897d1a8a1efc2a78a0b0c0229942f7819f0e961d44275870d0e4e354687e85630a491efe1338d531aea1efc687cd510a2a0b7c6874d5b84723e52187c30f0aaa356a6bfc5f70c1535f6216879e9af742ec23d4d7982160b8a3a3c3610e8d35de7ff86de9aeb065413947038e1e1c0c062430f85360a5c115830e9adf0bac7e24d69a14a03da6b2c5ad07f617226b0c4ab0c1917fe2f785ff0189357e6af858f0b0229da6afcc290b06296a6aec41d08f91a461b186908cc710747d0430f8cc6078c00e8031061d356e6ad8fc30a2d2a2654485810b06297a530cd5d0b02160c5304d5d988a163c5494d5189f213dc6a84d0f9a1e1802561c5ef0bd62b0a69ecd3d1fd9356e2f184f91a5d356611c82b29aa701bc0148d2e85330a5c14c807104d910a6214879e9aa309b401981191a5d353e2568ca684db09b413780329a9b08840f14d4b845a182a6a4c29507be179a1bdc2cd06f5351e25690bb1f2d2a9e55385810b0615f45344c5998b2160c2be8aaa9a8b35142c0858314d53516554858f18b52a26544858f1879350e520858f173934fe2be8583152934ee1ea833298b3338c2c48aa8954f34ec62c858f154d34ee2c3858914cd336666c85890b0a2a6a66cccd90b1a2a9a69cc7551f3534de4b1858d11e934d627f85e69a5f0a6c14b822b03c534ae51d8a391f2e28da694c3e309ad349e279854f0a2934962fd85e69a4315fc2c188f09a0315fc6804d1b8b0215fc61246638cc6078a68ac42314d9344e31285fc9a1b164411a85cc991f106c6474d0ba0221532684c2f105de2fc2678ccf106f9198e27c86629a0f0bbc21d4d0380960c4a680c58314791c5e38b874899ff057415d44918922179a67dc4030b9133de1ff85530b910236023808c85b70b6416d4cf38afe33ca678c0bd015633c267accf50b1a162c5334cf59536163c6264cf38b0616045314cf1849e225a677c5190a2e15541874ced808e021a33bc23504050ade33b86d502ba0a6c14a810b053a441415b8075046a0812675c5810afe310a674c5810afe314249dc5810afe24ea2a3c5530a8d339e279854f0a2d22f60ae874e912f0f141e885cc90fb0b4c1e6837a87130e243064821883a1d123d4c01510811e7e2fc85e68f0717ec2a64417882e13623bfcfd709011dce14f86288ee3005441047699fba0a2a3adc29d04f5100620080be8e9f41342fe4747821643f23a2c4eb0bd6) (q (ReplayFast.packedGroup 6 0x7b40e0897a9e0f112c73cc6071bb9118e6728dc901b6376c06080a91e0e373473c8463036539e60608ce501b6376c6e48f071b9a02a473c8dd71e1206ca73ccdc919ca0504034804f01b6376c0608343089a112c73c8ddd0c5e18cc390821704323a146e94f098182339406d8ddb1b923c1c6e6817b02fa00c40558e7b0675118e1d883b3076a37646eb8ddd08c63962783c069028208540de875711260ed41db8dd31d0a3772782c20d03da405c8214f0388963712780c14f1b893bfe2998dde9dfb003c0d54ef98b72094210bc069042e40aa77bc20f042a37448408dce9deb0d4c6ef4ef385a24072774cdd10382035410985bb037209146d5c1ed1b9d0fd66d583f49dcb05d40bd82729dc7033c02f46ed9dae373406a86ed0dee1cc48148723078201541a183f51b5614740dc913d1b9e08bc89f8ee19ba63b1e0a68dc49b570d0c1e0873320de0cac7638dd9096a36ac6ee4edf868e372a352c219039e1a942ce459ba01e371a12ac28d015608ac0fc81ef04aa15842d985b90b363782374c0690dd13b766e78edb9162371a76cc1bf19c93b5e6728ed581aa08740df8ed186860f721bdc39906f53b3e1cc8dd48987083c029875d0c961ab40b4816f0e4607ac6e7859d09863f2c2b0828d1a5d05260a881491bba123c6e34ecd8002002c8004ecb8a62377a6d5c3b31d9a1cc437690290dee0ca46d582bf07063b2c6ea4ecd842616ec1d985a09d9739b42478dc7028e3712763c00d042616ec06a83b300aa193483686c90b02167a761c1c11b953a163038de08a5f148415f83c1065914a629785289cbf0d3c09147179fda1c5c72f4e7b88be11642f3446388c2118c7f84e5f89ce149a1c6c3b50d110e161c28e85071a376a1c2c393070a3762722c0cf21221a0218ac04b06291be61c286810ad21be437783668d030e147224113828e3ee43358681020a435408945d78372175c103411f823e0b8a008c6e10dc600441934e198536055414a4cf99c3e39ec67c4d119cd634440df8e5e9c17163451845a99c1616a42e54deb8b16291a459c343067e3692186c8950619150e1cf84851cd9028e05180b189e616ac2fb80b10a85028e27985ab0bee028c2a148198b16160445943e787ce136a1d2cf9b1faa3e62036c1cb00e601b4038806f00ee38646f58363021e20621a5c3ff0b91028e0518d270b920d2c1d290ae816302c401585ab1f6e172420383329d8301cc038916e9d1b0ee47464e43826237d21f5c3eb1c853afe05780ad055d3af6038806f2141107e20f9083087134d62fb8d349d7701c403990c09d6f081c06b80869d6b131c8384eb382b24462754c0cf1c4d3a9e26690d89b4f03642e7478389de38e2197cda70f060cbc2af4ea589f615d2750c1db03be065a3e9c5f30fa50a4e14983e51a9119de14f8f990566072433b4e9f82b2134216cc2d909160e0274ec17f03c53a6e2a68ff120253a6622d8fb09a33064468c4e258b56153c71285c89d2f17e4267860c9d230f5c1e790ea9c1b055c7064d638bee16c42a247a5833e1e9267ece9119fa358a748ce91037e06f47904e919e3a070479b414b828e04fc0a58e9c9a47013c6914e8f92fe090453c4d2380a2015469146b19cca07043584e8b8bda12b47e44e89892a453a743c2c106ce45d417b449189220a6a707c4fb1c1d3a0e2e182c69d0316948754de9826604b46f443dd87820f7273fc22d03d137f62f9819f10ad18b67cc829f0c5937be6f78131025a37f26f7cdef02663b2a721ce431bad38ee71d8dcc9cfb39040978e4c9c87393c0978e429c7738ec0978e46909715a44254e7b837e385a732c03b1cc939e601d805c9ceb06fc3474e7381ce0412738c17f03c139b61e791669ccf05fc7e546b18d62090a732c1c100b5398e2c4858514a10dee1e2837a9cbb006c72e4e6184ba0a1a34dcdd11b961a6c6e74e5d805e0c4272dc1790452404272cc3cd05a60cea009c00d00261d7272ac5db0bf215d464c4e5380a2014c13f4e3984fe38e402890b09ca308c40db4e49895a1362722c3b107e138e613d827f029a0412719c5f90c12131c66dc3cf06f1316e66d858b18b538c60ee81d3010936ae06a90889b1f013c8354d619fe206d2696c53921a107960388229017d06060f281e1030215ca456c14f215122a677e8efb08963a52452c4f50ae9227e2d385ca913b169c2ba4841853a3582415c4fb1029203e3f2846d0fb9109e070842708a51fa6087904681d303a4070843c8f8f033c26d47a584ba09ea3b7c3411f11164e181883488931e94456876f113e17ac41585fd0ea21d2434c86b5089208d43f491891f2a215c0c187cf101d11262c984490b9a005442087c70b25215e12e829f04f5112600a88410b2611242aa889d0b4e34b23e3c3ff002a21042c984490aaa22742c5885688931dbc44f85eb0bfa1d443938593089216442d388a509d6462429244498b261dbc44f85eb0bfa1d5436a882b0b96172411a87e905660a7414f860b101e177c14b84490c1d1ea614e82b28edf164c00a88410e13154c30d4593915246342c987090aa21ea2384c0490b2722a42c980b7016a16dc00a88410b12161c2c287c710ae227418084f51b55165e2ed84850ae5164e02b80590b261d0c718889c8b2722a44158241014a02d412b876f113e38cc2c988ad0aae15742f585070bfa) (ReplayFast.packedGroup 6 0x14a41118225044237346e98dcf029a01a42a0902b034e376c77a8333066a111428e91530b6f197c15345299b8a024c06f802f0042009c07d80bf018233946e48141020638ac7dc8067000218d46e3805d01da03bc294456b844602622a0c65d0d1a042484f82a6839b19b436386a30cd21a340b78277039a06a411c909c8a7b001480a4529867a1d6225cc3cf1bb110e68728dde86d715ac30185e686d3008401380fb0182069c05f83cb1bb5026e29e85410bcd024e049820b013300b4808409786863392049c0930416037c017801b0042009c01680fb1b9a087410d820f042a37846e98dd11b9e025c6728099050209b41488dc70136078c0f7847f1b96181c2db8ddd06d210cc1c08dd9204633bc21c43698a52377a04dcdcd0436374c10e8de11cf2373410a8dcf043a37842b78dd90ac2086c6e980990522371c1408097004237247418ddb013e026c06f84d508f210e433786f50e2a0dac1b484b905864494772c44521e6375a04ccdcd01f6082c10d82af1ba5025e6e6821d1bc20f446ec83d51bae0b0c1eb8ddd042a373c1078dd10436374c04c80970416037c01685b303c607a40fc82810522372c6e3816b087219a430c803b19c93a0e10e8de101f60f2c77b456d8c0a15b42f34e7b8c12176c2b9417d9d0605ec0be8e7a9d0700c469a83369cbf0d4c85c4df1843a112c2908f108eaf0edc1e083bd1bb6375c6ec80730e751b8e89e87568db7069c7138dd505a2017419e83431bae377c07285391cf60cda10fc3b7043e40aa2cdc2272071086678083c1043201a436d859b0a420c7c6e6459b80d208641e08055034e193437387210c5e0d0c2cd46db80aa069c32686e70e4218bc1a1851d0b3745ec39944378ad2168a1f7c2191be10d3e371832685ef05a46e642e58c0e374a0cecffd054d03ee672819d067a03ec6ed81a7086e375c7728dcd01760d146ea8ddf21a243cc1d1851d0a6211146ee8de11b8a041c10e8f1d051e374c0aa8dc6833b03ec6ed81a7086e375c7728dcd033a0edc1da83b11bc237746ec815902ae0b4c6e28dd31b8e09dc672900f1f72377c31a8e5f1c4e37520cecce501f6376c0d38ee51b9a067403380010012371c0aa8dc51ba60b9486e419d9bbe372407d8ddb034e10dc6eb8ee51b9a02ec17b8de10a6243446ea819d043608541078dd31b9e37440ac8e831bba389c1c284d507dd067621b8dd705ee378429880fb1bb6069c0ce8ee51b9a04f432181bf1ba2170c1aa855c85ef03ec6ed81a7086e375c7728dcd00a604f405d821d205618cc713805d1baa000c165834f066611143708dc4834f034c6e4419d99ca147421b8dd701f6376c7728dcd00a604f405d819d1e4e0cd418b82bd059637646ea806b224a00f4815906d0db616e417b8ddf0a0e157a0cecee51b9a086c0d3819d1ba63c842cd4f29a1a2377a793c4371e4b375c69ac3551bbd10de6e280fb1bb60ecc7728dcd027a37240698437089637740ac81571ba6371c88a821b04ee34d221bc0fb1bb637241d980d3037711346724107877e06ec6eb40fb99ca3b946e68053027a377c0838dd302aa05646e48dc51b8e44546ee80cb00ce3c9407d8dd7037610dc7dc8737088a43940a18dd11baa083c0df8f23807a405221bcddf020e374c0ac8ddd1b8a055488a8dc901963c9407d8dd70376371c0338ee51b9a014c09e86352046372c21b80a083770f0c1dd8de10376376221bcee51b9a02e410a820f1e4503ee0838dd302aa371c0338dc9019605646ee8dc5222a377c7728dcd027a02e41df844b01f61dac6478fb91ba2085431a8dcf204610dc6e54f25867a0d641a98dd51bae00f417280fa820f041c6e241bb85a6048a083cee51b9a09dc6ef813d0176029c0dd9049020e371c6e481570de637746e8844b0b8e375c1a8816683773b946e68ddf017219847fe81bb037e417c6e841bb9dca373413b8ddf027a02e444981bb1fee03346e58f239b9e374421bc1f9086d3c86801806082ff05fc0f4454589f615bc2a24f1f81a237222cdc1550b363712783c3c11bc13bfe1e083c3076e0ef46eb8ddd1bb637641a88e989dcb02e477290109a6b019c71547579cca372a27fce5b00d2373a16cc1f904a505a629c8dde81fb05e46e7806902ea372c6e28f1f045e112c6ee815902d2147477f8de107823c1c16c8dd901fa376c06d8dc91ba207043ab42d9815605e40bd84ff1a6a15d416c4f079b9637142258ddd02d200a401180bf07920f3c6ed8dd919ca03f61618055007641bc22086df01fa185a77fceff088a00c47678f071bad3c7e0bc8dcf02ea372c22280310052008c10c8de108c63ebc6ee844b1bae14fc767c3d50675118e10c8de1041a374477f84629c7b396c6e7432b8a3a38f46ed82291b9e088c6e882311bc2014410580bd015244fc10b8723205216842d185b90ad2377c6ec85391bae0cac196833d057e3b3c2084e3d8452373c03482231ba208c46f08051041603541db85bb1c79347e6f085bb076e035428e820b088a3714028814d1e3a37341148dcf1a3e44fa78ec14d00a209dc78d902b20661a3400781ac9e37002400590b29e3308bc76b8dcc9e2f01a40b78f159db24592789c20b044608946e68dd302de09dc788c1ad0cbe456a785c5bb0d0d3c266f083c107860ef46eb8ddd1bb23a942638fbe8eb31d646ef497b8402))) (q (q (ReplayFast.packedGroup 6 0x37740218dc7005e01a403580631b9e37641e7848f070215c439e4165813237340478ddd0086371c04d8dd7005e02f40b2806900d6373c6ec822d091e0e046f085710a421cf4031416584da371204ccdc901320fcc0478ddd0452373c1188de100d2024c1118dd11e3e3714028822f1ba6053432686f503461c8433d80bd01f60ac4195814d088a134426981648347010c6e3809b1bae11dc24784251bb1009e010802701f603040d380bf0792376a047c02d011e37348098dd3011e37342b58dd11e3e37140a7809b1bae112c01681b506564042047c1d11ba2026c6eb82551bc214841418dc50896010c6e3809301f6068c034808f1b9e3c746e98291055d068e0e88dd10136375c12a8de10a42068c141c09b1bae371406f8221044a373c6e982770b6e22b20d1cdc50346069c2238ddb04ee10e46e9425583a237446e2814f0136375c225809301be089c1b486e1039b010c6e3802f005a01a40358dcf039a37620e8c1d119c907a62908ed90025074678f8dc5029e026c6eb844b0086371c049802f005a06fc00985211bc2068c034806b1b9e376411681cd87a215bc0f481210701068e6e28093029e026c6eb844b01be1b82009d0f900260cb2021c1a30086378412a8dcd1b8a051c033809b1bae024c06f8021004e03ec1138369039a02fc06d8ddb0766323c715853f1bb907360218de11b8a051c033809b1bae014404983af07a20f5c1e5864d1bb237746ed86e70399068e0218de11b8a051c033809b1bae01440498dd11e3e0a0c32686e703460f441eb83cb1bb237746ed81cd8586112c04b83268347374478f8dc5028e024c03380510506193438a9053205a09546e681cd04ee374c0d180431bc2181c6ee828f1b9e09546e6816f0136375c6e2844b028e024c01780fb097e11dc23c8dd90702158480b81d0851f026c6eb8dc5008637846e881cd04aa373413b8dd30c0e37742258f1f028e024c03380510506193438a802f097e11dc23c8dd90ade0e02141cdc504aa37340e682771ba6010c6f0809b1bae0efc73c41cd9ba209546e68dc519ca1cd46e441a39e3e010c6f082551b9a37140a3809b1bae024c06f802f017a08cc1168dd31b9e09dc14181cd051e04541dc84771bb216d41c0404384aa37346e281470136375c04985210782010c0d18dd11e3e0bdc67282770a52374a0d1c043017a026c6eb82551b9a14846e2814701be03ec11082251b9e374c0b78f13050609dc6f8844508420bdc6ee868b034e199c6ed81a30229010e04d8dd704aa37342908dc501be008401380fb008603040d38447017e376c13b83c9078a374c6ee8dd9202e107a021c09b1bae0f0412a8dcd1b8a051c03380510126192c7fe84c31ba23b64021853d19c9130e6e282551b9a0bdc13b8dd30136375c1e081470126019c028864d0dce192c39190530cce148406f802f01f60abc14085a10b4604542dc856108ee339412b86eb0156376c1c0906f1bb10bde04d82f71bad111e04d8dd71b8a037c010802701f603040d380bf1bb60f241e28ddd088e376212ac25507e700b40da4255805a404c28e8dd31bbe14b4299825485ef0f04147cdc500ce051c136c0df012638aa12ac09b1bae37841e08dc5028e019c028809301be00bc016856b1ba23c7c8088e5b20a6192c05e8dcf0cce1c8c141811508ee15d41c084371bb1026e6e2809b03df05046e4409b9b8a026c1f98dcd04ee374c67282f7051e14740288093005e006c010802701f614a42618dd10e76376c15781a70bee09b412a81bd1bbe372c29585310bce37840778dc700ce192c39185a30ac207ba12ac02f004e008400d8dc5013609dc6e98093051e147417b8ce50a5203ec2618dd1055e09b439d8ddb034e01443748dcf1162371c0788067085e1d74321864b02d60cf43918dcb04aa0cca261cdc519ca0bdc147851d0126037c0178f1f037e130c1ea868f1f7204142228333067a3b3432144c381263c7c17b828f0a3a33940df86e91b9e371404d82771ba614a46f08ddf0a6a130c0338eda8a6b0a3c29a852b1bc200bc00d8021004e00b42dc85bb1bb60d4c72f86d703d23edc206839b21d514a6112822b1ba2373c78f81bf0dd10fce0b4828e85ef339417b828f013637146ef85390a6237346f08277037e0edc6e98dd10872376a17bc3f3012a02741d7828f0a3a371404980df005e018419e8333088a04147dc868f05ed0fce04d8dc50a52376c1db83b51bc237741f98dcd0a7f09dc1724529805e0ebc06f809d1b8a18bc32c8105088a3bd419943c39b8a008401380fb218a036c6e9907b04ee3732147c02f051e34d419a428f9b8a024c06f83af07a60f341e38ddd1bb2376c0a7806b034e1b841e38ddb034e371402883af07a637740a78093079a376403587210c5e00bc2228337069a37547138ce48137026c1e98ddd1b8a0ebc0a783c71bb6069c06f8093079a37640358e2a813733942948dd1005e34d4199842f088a0cd46e280df08b637740a781091f723c7c28e8dc5012639d46e6809b0a7e03b46f08dc707860a3a294c5411bb600bc69a83350666008401380fb0a52036c2cd907d1e1115060178d350666150432fc45b1bb915060d3802f1a6a0cd428e8333085e11146e2809301be053c1da903300ce3c6c6e38dcd01da026a1f9c02d076e0fcc6f045299b8a014404980df005e) (ReplayFast.packedGroup 6 0x3bc6ef80fb013a3b8411280bf020e095c12780731bc216e40f58dd90ad21a920b3c1651b9e05bc10a8ce5012a376c0d38dd1012203bc02780bd075e0f4c1e683d51bba37646f08f010ad201a4326864b0d921a8c2ce83ef0b7207ac129416599ca05940de8dcb02fa37420b2c0951bb6069c6e8809100b203bc07d817920fa059c1d783d3079a0f546e58ddd1bb237840359179043a3ff40b24179812a376c0d38dd1012201640778ddf01f6373c03482150c421a347fe819d02f202fc1d783d302ca37720bccdcf00e61eac0bc8dd8833b373c03481a719ca013c11382251bc2374c770821e82f314ac298857b1bc215a43d74167812a376c6e8809100b2377c67280fb20fa06ec0d083cd0b7237546ec803d068a391204acdd11bbe171c04883c706a6059a048cddf02f202542e3809081cb0d641cc8410812b05e46eb80ef1bbe339407d8ddb034e0d0c1d981a31bb241bc81486fb012a373c038907b1b9a07342dc85c307e23784892821d033a06840de8dca812b07240d18dd91bae33946ed834302f2377c07d82191b9a03941118fd1012a41ec2bd82570aa6212c6f0421981de339483786df205a377c0b782150882041c6f08ee107de089482d41a39bae376c1d98ce5034e05e46ef804f01f601cc83d8dcd034607346e78257020e08946f08dd31dc2085c346842103a309dc6e241cd81f60d2483e41bb84420b620d1c17901f601cc83d8dcd1bae377c2e18de11bb6339410e819d037a372c0be8dcf043237741d981a701de150c8748dd482fb08848c041799bae03bc6ef80bd1c06041c82f82571bc2376c2dc817902fa37320bcc1eb075e339410e819d037a372c0fc8dcf043205bc0bc419d99ca069c768417d9cb61ce410341798d4a37742b484b882d70d0c77140ef81de37346ef81071bc214846eb8d3502d6376c2e383c702cd05ae6ef81071bc203bc6e685211bae147469a83171bb20ef40358059043a339402780fb034e05ac110907d049e0f4c0fc8ddd1b9606f401d8f01202905ae0d38ddf020e37840778dcd0a42375c28e8d35062e37641de806b043a33946e7816f0212375416590d11a96380c6ee81eb07de1a8c0b2d1591b8904262b483d9077a00f41a2838505823a1c37c85070ab1041e2e18dac81df147407d82231fa2175c70140ed83da091204fc3b3067e41d204bcdd71b9a083c02a81a7075e3b5c6f083d107ae37646ee806b0586025c04f40df9bc20f446ec83d71bba025c161806b00aa069c1d781791b9e083404fcf01205640a478183268137069c11782290462374c6e78de1029a01a410f4099837e083c78f804f0a3a3b3439083b71bbe14c46f0409386a60c5c86d82d70ae500a627a85188027004c67280931ba2377c2e080991b9a06fc1078f1f013614742988dd706ba157c01482c5068237542898dcb02d606ac806862f1cc900a60148ddd0032371204dcddf0b82413a04cc0a90a6606da009c3cb1bbe03ec04c80931ba2083c6ef809b1b923c7c2e083cb06ba10542ae84e10a3a14c46ee8dd700520514781801281370f2c07d80951db2373204ccdcd012b08c42998fd08127377c2e083cb01b602461ae8166811f14e40be81b280a3051489a4029877e375c1a9810680333724672801900a237442e280591bae0ee46ec80a5075e137c1cd84128033006407d808f044e422a00cc0270052006401580731bb2377c1dc8dd70a620d4c8b9405180ae01446e6408f9b9233946e880511b9a181c6e982b119ca010c04a809f068e377c6e585330d6206e46d540518de60b92021c231046637343798dd2804f00bc04d8dd70086371c07680ef004e0ebc1e083bf077237846ee8dd9091e0dac1c040279b92024404c8de1039a023c6ee802700a2371404980df02821b8204cc08f1bba024401380510086371c04d8dd71b8a008404c8dd11f46376c0dd8dc88133026c6eb80991b9a14840478ddd0122009c0288dc501263b640f780128123014404c8dcd0136375c6e2809302ca02440d18de10a423c746e98225045637446e78ed91e3218846ed86930dce44e42978dd91f4e3752048c0bd00a202646e6808f1bba026c6eb8dc501be02440d38f1f1bb637441e18227044204246f08dcf0cc214840ce41a380a202646e68dc50126037c119822d1ba6373c0a68277210d059602880991b9a023c6ee80431b8e371404980df091e37640358165034637841198dd3029a41da0d1c1650086371c0478ddd091e376423b80510132373404d8dd71b8a024c2908f1d20fe374c2b4822b1b9d059605e8051011e37746e280df0122069c78f8ddb1ba20f0c1138221021237846e7865b0dde068a028c0991b9a023c6ee809b1bae03ec2228051034e3c7c0138ddb1ba202f427083c3044e08842688de11b9e148415388bf034501466e281ef0132373404d8dd702ca374c0288225045608cc6e88dcf1bc201a40b785211e29014602881cd03a23782028cdc50132373412a81651ba6026c6eb808f1bba010c6e38051012603ec32690530d9240b4136828303323b646e886071bc222c41578dcf0502410c2d081eb1df10a0e04c8dcd0086371c04986e91162373a136c5211d0909560b28dd3011e377412a8e8482cb371404c8dcd0126037c13b816504aa37840e68e2a84ab371404980df1c56074604d8dd7013237342908591011e)) (q (ReplayFast.packedGroup 6 0x396485186291bb20eb48928c3680bf023c0098ddb0056375c6728091004e37340df8f1f00be01846ea833d05960cca047c0430056375c6e2814f0cbd010e0098ddb008600ac6eb8091004e37341078ce5037e3c7c0478dd5007a0d146c78ecd00d614746ec831708da3962047c09b1b9e01c40098ddb008600ac6eb80590122009c6e6820f19ca06fc78f804f01f60b2c047902b00d637641e69119017e374c11680990a3a347c766833d1f6102660158dd700d637641e68f28811f026c6e780710026376c0158dd700b2024407d8099011e0cd488c80bf0666374c1168d1e811f02640158dd7079a3764035809d066e1474047409d8122009c6e6820f1e3e339402780430056375c1e68dd900d6193436481bf0026376c1ea8de10b761ab40f580bd0136373c2cf856108b2117c74e409b8026376c021802b1bae02440138dcd041e33940df8f1f009e01a4374913f20561474391863300be37541658099062e45c46ec8de10ad216ec2cf409999ca02440138dcd037e004c6ed863300be3754015834d1bad017e01e83451dc5004e009876d00be3764035808f0122009c6e6820f1e3e017c6ec806b19ca013c021802b1bae06fc28e8fa91e463752047c0430122009c6e6820f19ca06fc78f804f011d017e0158dd700be009c28e853b004e00ac6eb80910132374c0218dcd041e3c7c7d884451e3a371204cc02b1bae0f1c02180590122009c6e68f1f01f644646e78ddf06a60c5c28e8f171d32025e6e2814f1bb9017e77a8316808737140158dd700b2024467280fb1dfe378402f8ddd076a0eec6ed8dd92042010c6e4405f9dfe37840158dd70746116c6ea805f1bb60d44765912c80bf339401e809d0056375c04880271b9a06fc1d883451dc6376431780991cb100ae3b6802b1bb6017c04ac0131bc1017e02f851d19ca02440138dcd1b8a00ac6ed820f037e3c7c07d83dd078207a419e80150dd2112c6e78ddd09c20f247d691190d75017e04880271b9a083c67281bf1e3e013c02f8de10a420f04031808f8a7a1d7202fc02b0026376a015c3190122009c6e6820f19ca06fc78f80fb1daa025c1a183b31bc2017c6e78071045a02fc6e2808f0ec200aa047c14d012a374a02fc0271b9a33940488ed51bc2017c6e9808f1b8a02560a78e78811f009c6e68069076633941a18091041e06fc78f802b809e00aa02fc0271b9a01a41d98ce50686024410781bf1e3e013c763802b8e42037a013c0911e3e3394015820b046208a41178de11b9e374c04a8ddb076e16ec0478dd70686017c6e586ed004e14742d04027812200ac11880951bbe08d401385cd0ab9023e01380951bb600ac1148dcf0462378405e80911e3e33946ef8d2d0a72375418b81091bb1009e01582311bc2024404a8ddb0452373c1178dd304163c7c672833d00be372c0138f25011e147418d408f9bbe16ec07680ee804f33940488f1f0056082c1188de10452373c1178dd3067a017c6e58175015e015c0138ddf06aa375c04d81650a6e023a04dcdd519ca024478f802b041608c46f082291b9e08bc6e9833d00be372c04a8ddb057e0c6c672804f0a3a1ccc814809b1b890256072835d1bbd017e034804f007607040f6816d00be18bc31b90370d6638dc821809504860a842ca872081cb377c01582291b9e08c46f0809101ca375c29c90db062e0b5c6ec857b0ad20c6c6e7823519ca372c10081c102cd039601582291b9e01a41178dd30462378410580911e3e339402783c1020e03946ec837b059a0e647d38561114a0c440a4804b0c96372c3518e3681cb00ac1148dcf046237842b480e5045e374c0488f1f046a059418d869b056237220b2cce503820c6c6e5410799ca37541a080e5005608a46e78091046a0c6c4bd8dca81cb00ac1188de1078208a46e78069045e374c10580bd015e015c0488f1f19ca147429b852d035e05946ec80e51baa00f415f8341020e4212072c0e51c1e0dea0b2cde11b9e01a411a8ce506c215a4161857b020e27041a08dd502ca372c100816783da26220b2c027011d041e28e83c11e3e339402780270382372c0478dd506820ca48148ec72055023e1388ef28057015c0488ce501f6023c6ed90211bb200ac6eb810703823b7a015c08f1bb6015c07d83c7017e00ac6ef853906a6436a083c08f1bb6015c07d8361020e37741e481e5017e373c0098de10ad2004c2bb87ae820f023c6ed809100263784780821305860ee40358f1f19ca013c8159029020e3c0c196410784263c7c672804f21ea18bc28e86e281bf18bc030408f9bbe0244672808f1bae0ecc06f851d0a66378410985bb01da03bc0e08dcb0dda1682077cf1f19ca05ac01a8007007a00ec3998dd51b961b9428981750d66065c0f5824481db16ec1d98ce506863c7c31786390dba1bf41fa40df811e375c048823519ca03ec89e8dcb007607040b586370d663ba40d980df1fa1025610680ec812337446ef8091012a3734111808e812b02546ed8dd10122016407d816701de0edc1d88de11bb2089c03980be81df37446ef80ef020e3782077cdd101de05946e78215012a376c0d38ce5009e05e4034902b0d1a0a9c0b3809100b203ec0ce8dd900e602fc11281d11ba506766e880ef02ca373c10a80951bb6069c672804f02f201a432686c9086d05e60b381651b9e05bc6e8809100b2) (ReplayFast.packedGroup 6 0x57460642f782de08540e742e59eea112c7b642e183b6081216cc12105af10cc07840518762034c028905085a70c5c2bb42c58bb615d2161c37502f50ac61db8f0a854f0a9c628858f153d0a9e2c6858b14d50a3e5548d8c85073a44268426d884612b47f54255860e0c042ae416782ce0ad2129c4ef09da38e2127c15d021e090a124d0bd1bf9091e1058ec91bf9090e14f86bd041508ce2fc82cb03ce0cd2118c8fd0b162402117cac10b162aea0ddc553037508a66ae86831c45033e067823f036d058e64285811855051625b896e81a335546834069853e09747cd86291c961d2c3aa814501c237cc35f86d50cba3e6473082b30cfe01a4106812d22a2034412384af02c5089e14f8218841f083c06a8ea9037e462a111c581169108865a4858b16f1087e2c2858716850866087841d0d82398210bc5eb0e2d082e14f8e60840f30a42be8c2a8403272c2c289d083df354c63741ed99a214344b941e98b4e3ad20bfc5df0bca05fa0f3c4cd224507962f68423095a0fa20e8c3e319e5028e2a780a28163153c05841bb83761aea0e6c1fd1fcd070627d8d62837b17e475341bb8c363622013c48f004d051e0a38e72837308b42b79106836f057428f41b38bea0c84273819f0a4d06960a082bf008a19fc33d90290cba1864390809f07da069427785990a4906c62f987a4835f3ef47cf41ad883617b42fe84170e961d243a987010e0e1c7c4508fc508a6109c26b8045028203dc0698653213506ae03f80dc8353139c3e941a785be349a0d1c57f0b1a29020cec9270b0a24b20c2c4cb1cf505ee05f84c90b6639ea0bcc5b121d505d6180883482db01a434e416b821e39820b4c423070e0e4423d8fdb1f89059e7f1827a82cb097439f414f88360d920a6c4e70be217620a4c5331ca1050e180851a824708bc863410989320e041d641078aaa0c1a081c5550a2d03f62fb860c81f741e430640ef878a0de2076c06b1d1900660c8801901cb21d413940df886610c47d240af8b4e437a04ec03103c2079c11680f8813717dc2ad409986e24322016c02d0036065a04bc1590d7502560ed820681231c9c34c808f833e1f4c68681c280df06543e7405f8b1615fc61e405b8b4e182a021c5fd0482410201ec5a5105500ee27d854d1cb615d2015c18f0f9d009e0ab840080330bfc1858db2802709ac430400f83be4514865400b8bb6177c0ed80050e8e0a6a003c41b1bed00160ed857880070ed40a887208003000c6e68dc50002004c00287391b96118c71e40058002004c6e880dd04260252001c00519ca004c06080031b96408c31886850002083c6e8825103d60612002c001043a37841078dd10b86377a001c001041e374410a8dcf043a378400980a903f205dc12885a703c5000600080271ba233940df80051b9900060008027002603740038dd91b9200646eb8dc519ca003c6e680030c5e19648068ef51f620c5c222851d1dfa1cda003cdc5077a0eec00340039b92003c6e68dc519ca009c00980dd1ba2000400c8dd70182016c0058ef5000637547d481430a3a111473a8fb90e6d003e00980a91dbe33940138dd10026030405480fb1cca18bc31b90370d6600ac6e782e1001e374a015c0010032375c0b481b8800b009c6e8800119ca00147614027800200646eb8013015203ec06d87571bb637841d88dd905a6377c1aa8122803337141d983c1077e376c003cde100323772002c175002602a40d98ddf22da14cc7838dd6800300040028dcd000e371400980c10152339480881b71fe6372c0e08dd11bbe036c29c8ddb1b92375c07e844c800f37140f78006801f05b47824007800200146e6802b00260304672804f004e4052002c0011b8a00ac0f7800f1ba2001c6e28013018202ac672804f0e4240ac80a876b0c5e1a34002844500c206ac19e83210a3a0ce46eb400f800e00040158dc5002637240a080db1bb603040558ce5009e1c8480a862f000600f403086e11baa0d0c77240078002371400980c10156339402781bf037a37446ef8dcb01b6376c6e4814100561c84815862f2052389c0078dd5000e000c71586e1033e11143998dd7059642da015c06900ce3b72007c013018202ac6728e2700ba37541a185130096375c830846921e500066e28013018202ac672804f1ba605340008dd101b6376c0158dcd04ee17446ef800f1b9500ae0008dd11ba6339439c8dcb0076004c18f8dc501b6376c0a680c1009e06c472d8ddf02f6373c29b82170c661b6a000cce5000207040df80431b9605d46e64001802603046728dc51ba6053400088931b9900066728001004f00ec6e58175002602a480840019b8a374c0a68ce5009e004c06080012029002e672803d005500066e98dc5002602a403480010016373c0138dcb02ee010c015862f201a017c1a38dcc80bf09dc0d44043802602a467281bf20223732015c0130182016c67240279b8a374c67281c109fe373413b8796801f009c390902b1c5618bc3468003001e389c02e81ad1baa0d0c28e90d11bad009e00980db1bb637140608ce500d200246e7810303423ee46ea86351c4d004e0158dd70086004c1e98096802700ac6eb8ce50122009c6e681bf008637140a68dd301f6051c6e3806f00b2053c6ee8faf1bc2004c6ed91191b9e0504047805f0c5e18dc80686b31fee188412481010a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x126c340805d09a20de46da4087808a034c2fe87530e3e1d2438384490256005404381af09ae109c229815f01ee193c32b86550cca1bf431a911f0d0201746998d87004e362a043c05905ca0d746dc4049801a083c05a80a50092106c04387b304ae3e7c3a584730e02228421d804501a611247cf87550daa033c3a487070bea11140958015016e02cc02c804d0e9e0acc0af82a30012126c6dd84d11b15021e024800d041e02d40528257025600540698057010e067c7518d671cae03fc01c80f70caa11cc31a84491dce057c02e4087816a029412b841b0bea04ac00a80d3009a021c7cd84730e961d243a9875508921c04383871f0daa228421d80450196066c04f80cf0012057c3e3400980120172067c2a502b60ae204fc0450bea01646c28d1d1b7603fc7e480f71aee027a004c62f0c623ffc07b8009084e12cc39040cb80b2015c7988d671b7e3b9c06590e907663f22043c0b5014a095c095801500ae11cc0438ea31ace3b9c72b80ff0072032c3284087816a029412b801500b2021c68e8e2f1d2a3ab401c80cb00ba3ac4317835d06b61b74757809f1d55021e0cd8199089202d40528257025600540698059020203fc13b80871df639a46c2815f00721942043c44901a6232c3ba804d0896021c0af82b308361b3436987010e3e10ec45084d7008a0afc1f0900a810f136428882b880c311b44454049801a11b44448587094e214a006c20f00920034030808708da1e02043c0d30bde033c3a74061801a034c0248087041e3e6c3aa86d508e6112467f8f9b0e961c0422488a11f8a011416f87530e3e1d24383841b088a17bc05b80b30ebe1e2c1a4806106ba0b947e4842708a20afc1bd84d1073a12643be437b80ae01346c58f3502e2444c75442e580b212ac45484d505ca3aba030c44900b20d7c1ec8db909ad00360248087041e034c1bd80d30bde005402684731f3611243a587530ce61c7c0ae88871c4618a426d83b5054a0a8c06a8721001a18bc13b8d17037e01821bdc77704821e2a024c087041e012404880d30f1e02d405280570f66095c0cf8ee7019f05741bd40919196034c12087b28093021c46180490aa2232c2c288b88093024402488b881231614465408781220e4c1078087012217bc2dc839907450246043820f0122033c2dc85f30733034c00a804d08e63e6c224874b0ea61d540ae84170ce61c7c36a82b50576221c26d82a505460ed434340cf8122021c2dc820f10da0ffc3d9819f002a034c02c805708e611b4224888b02ba391c6a08eeb1dde03d4067832520c902463c78059010e1df431187851fda1d2c3a884e707fe083c2f9846d0f02106c0b2877b0eee02440c187ce810f11cc224820f010e0e4c1cc83a38e121e1a1ccc0d31f361d4c38f815d0b02388c31484ab053a1c2484a88ba872f16942a343938e12230a1c2c417026321043144087841e034c239846d089204c47cd87530e3e021c3bb815d0b02388c31487ad06d712ac181c29d2129021e0698f9b0e961c042f98017014a0e0c0438057033e00340ae83030f0215547e283971c2d00360698f9b0ea61c7c00a805900ae18a420b874f09b63a4c77582a505460efc06a844b001904c62248017014a0e0c04380b70166016402b888b11821e3c3d9819f1d263bac6fa8e47089604c4778838f1d8a13442478eec86d338fc21f430381a605742c58784841f11cc069844906d2111423887fd0fc63e7c2f6841b06d61d2c3a487530e021c1c38f8fc5008a083c18184531c46109c0ad90aa841f11247cf874b0e023f143aa86d50ea61c7c2f684b3095a12d43f3820f09361de2107c0d30ec6015c0ae80f30e9e136c15a80d504221e54715903f0482345c1078e9286d70da445087050ea63e7c3fe4369802a203a1b2c47110f50d6614f82b486070d6420b41a5853a19d20b0cea12219034e3b8837b0ee2034c41e8709106620fc1c288271f3e1d4c38f874b0e02134c069883d0ee2005405b80b300ae1e6c0b08555034a208c2518825083610f424c87db105213440cf84ad061e39243a08d72834b20b41c288270ee2001c238882482c30e144138f9f0e961c04069883d0ee201640d2882d0c46058441190cb0b0220e20d2c385104e3e7c3a5870101a620f43b88059034a0d7c1ec83ff1046001c4128e8b092e20a20d2c0d3107a1dc41ab857f0b92169c41c416185be0c0c1b240d386d60e141b4883f104e11242f685fd0e921c1c3a887270e961c3438087710eca013423888250726106c20b88a110523a2c23e8fc508a611440a080d3084e0f8409681a502c10e4e224883f104e17b42fe87530e3e0e7424c8822870b11b43b8438180b2015c27d85b10e790dee239844886d71dc41b5846d104d0dae1b5836908910dae2c384ad10461264414436988e61dc21b2cfc510490d662f685ef0fc901e603c8dbd0ede3e3a116c5730af208b47384353845605fa03cc079116636ba1a8cb7b0b162d2a1a7cab10b162aca1a6c5f91b2a437c2e485cb0c120ab48454347853e1e948a18fec825304ec042812880232f145e784ad17750036008800d069d0ce624583cf1bd90cd678783931c11014626a8050866708e41208aaa865b090411e88cc8657108c5d2432996362f9414f8b84864f280c4c6823d137d0c7e7ce85e6863302ec1bc431788161732188cb8f126e) (q (ReplayFast.packedGroup 6 0x52c080808317ee15fc0d2c2f317f1052e04182b905ca052c0d282f11806163452642f185e2382c2c682d911ca293c2d3810f045212ac25686090bf2292a178cb8b14a23024499810f045212ac2568bff0bf218242d3858318210696253810082970b9415c808302020bc4179814b094e15fc6058935183e2e340ae810f045212ac256914d1802305c2fc8fed034a1832179c5a702520bcc2e6839b1d02156a179c009049a156c8a686bb1d02383c1e78eb28253169c094839b0b910bc66018c15171630242538933021e057411484ab095a2ffc2fc860d053a18a456642e5893e040216cc58d0afe295215cc10101062ccc59c8b1d093e2cc4253890902ba15fc59a8aaf0bde18a41b58416850b16142c68a5684e317e48a041fb82ca1424062408381062fec2c28bf6835f16146104083810606bc0fd857f183907ee0418585035f304c2be8c108107040404181af0b0a301a0d7c101010607ec2c28b8f0b0a308420e8ad1035e17bc60c85fd0b623a943a581c90c3d08f62c28b8e83f7161459b40839716300c5998acd1826305412e85ef053e162452885fd0e961d5435f86d5050e0a14159810f039208d40418932819f08ac0c080cf1ccd052e2bf8c0480af432402b889c820302dc0808be717d22fb459581fb041e1aec2d585f709f6052c740420f8afe2fc20fdcbf517da10745f78acb035f17ac273825d1a79056e27d8e811d223eac0ad8378833715fc60f415b8062342a0a9c55b09c61722080c1010b16300a080c58b0201052e7d580cf1d3504a600485a70b92227c6fd8e7b0ae643142ed805a8203040405b8bf7171604a4099c581182104a660a841d0b4e04a4607914d1d021aec2558361053a11ec2e991008253169c20e8fed0e961afc380870d018a0e2c23d84ab0c12176c44e84e9159904065998b39165a0bc45978b2d018a1c143a98f9b155d03fe7cd8acc81a73eac0bc40cf8bba37b419c90cc81973eac74d40b7816a2fcc2c28bec816b161c2c58c12816709bc16c40a58aba145a04fc55d112902465fe8d97182902260048502810f125c44a40618b6220aa02cc05b015e42542ef85db052e009c2b940578a02336a026cfe909b5012608c813a804b16c48a5402386823cfa00bc41b02c900568b5813319f1003614f8e151f31002600a8009109e005400487dd01a617bc006801703f60094004801703f6005400687dd0bde17f43a886990046210c0248235002a1e74052818302fa3e542bf88471c1e2122024c01500121f742f780d3002e07ec2fe87550daa1d2c35f80488047064428b80218bc6218200bc015001200343ee8017002a1e7406987bb0bde02dc05a80b30042008c2fe87550daa356414e829f1002443417181e31d124254057848709a1005e00a80090f3a00343ee85ef01a6005c012c5fd0e961d5435f86d5004a012633b87cf1001009600a80d30322210c2ad857f109200f470784e91001005e00a805719fa0644421857f113e2122006c009002a213405a80a500ae1e7412b8017001a33f42ae857d0702212200bc0151f2500360c885890f750026004800d002e0644012847110f216243e0402580b2188c23888510b1e1f0200bc00906ca005c011800d032e09c4004820f01a602cc01085ef004a11c443887a10afe21dc0248873068e162c40488510f12129c291404980b2015c1cb402588e20024438858510f100360048365001a002410780d30f9e11c44048f9b053e1892006c00d0012034c23887a104721f02006c235016a02cc00682030f9e19f413982af0bbe016a006c00901a611c43d0824110f100261078049004a002400687cf0bde17f43aa86d50e961afc069804d0a9601843cc404d8eaa1b543a586bf01a6090411c881d0cee1f52006c009041e00942f78049046a003406980b501661f3c13982af0bc6040c0268553010e1e9c45783471021021e2f780d30bfa1d5436a874b0d7e162c043823901121f3433b8812811317bc1a384a71009021e2f780d30bfa1d5436a874b0d7e1e642c680618cee1e4a026c5ef01a617f43a586bf002a015c67e8799053e082c3148d9b0e8239ba004c473001a018402482350166029402c8021002e008c00481970c46155404485cf09360d5c86581288013003425380d300920644107800d046a00940c18061010e1e9c11f82370bde11242fe87490e0e1d4434c874b0e021d540958015016e02cc026885b08da22044508fc505e61c243f681c50936002426882a502b6040425a814b02a5021e2bf858b094e219444f85a706ba1732030c0d30092003403087b104721f540c888b70b16129c435406181a608f41208793032216143d3402580920244024800d004a034c11a80570f6608e467e87d70322129c45c858b10d900960068473041e154c3d988c3033e00940304049809200341078087013e11cc3d987091186067c012c449088a02dc0598057004a129c436849b09a222641bc84ad1e9e0d8c46385a71cf5027e024820f001a0184043c5ef01a611cc23685fd0ea21d5434c86d505660a7c04387a310161f3c38481831f2a2212043c5ef0bfa1d2c38084490b72106c7e288a1010e07ec253809f095a032c003849b101a1fc444740cb8936215204fc04501a617f43a9871f0e921c1c224812b002a02dc0598025035e135c213815f01ee195c32a86fd0c6a) (ReplayFast.packedGroup 6 0x2e7a1b5c4cf06d507ce20d85ef03e5113e2c08ae284eb160c2c08a0a83e713ac3a283210a4e09d40f9444d8b0628da1ebce1114550d4e24f8a64868f164414e8d92858704b43b941e783ce113a137c26f07ad0ac675e82c2851b17ac1a342338466368a0f3c5f903cd028e051839a816302c41cd40ed851a0d4a02ac05501d9044e073811280e3084c158400f80e2003a00ccde3003111261758d6f018a322a223c42302c9110624a849f187910fe3038d4885270a4c305417b855a0aac0bd40fd855a383407e4439977219c45d5432b86562e8a21bc1650e9510ce5d688a1177510c6482896f11ee24b46ab8916884f33146828964884b17b42f78af4884317bc2f58b08883f2d942568b5a882b162c614441383220fb4139441191b201dc4e744099c7637a47218ec482873a5c1cc90de82130ffc0a1830102ea41a481784f7021110161568e9687df17ac1f743ed8bc609a413581af1069072e1f681ca85cb10741724401821e1a421fdc3fb142615fc50b43fb8b06163458541a3834634045ea43f79a4234da1facd7b14e50fce0ae903e87df17b42f78af087db163c2c08aa08397314c56f8a651736072c5a243c5878a080a1f4cbdb0b0628fa1f0c3e1148e160452a43e18b06163c5f843dd81b233b21ebc11d01e10f5621780be81af097406b41cb83960e921e9c8a52182081e2d9837882c7081c2c3816287a323444cc810f13690f362c4858714c90f2e5cf858f14850f1e16c835f1cb20eb21e2cced04090f0e20283f901290efe8228cd2832f00c400f81968777325c4508c7687730fec20480948357025407f81aa876f043c114435b92ca2de464d83bd196505ce21681728587099c015878902320b0a0fdc41d03f5051e3658146869304b4450428586b643aa06bc1cb01ad0a0e256870a819f169c067805a841f134407d40578456015a02cc5a700b1069625684230e15035e1b18423021e1da4240400b81ae0694005849d0946125c14283490506083a142c1a50016125c251849d17da163c2c08a5118220a0e1b885f90105025e8a680970505035e00580d7076e2e2a06bc28501ae0ee41dd800a877b043c18743bb892e128c2c58be917d62cac1278aca87730a1406b8c091666057400584971806043c1218acc850b002c2528284876f162c2518b86826f04dc2404285926606942c6857f0b160a1449840cf819e015a172c10f1f4106960d282e50015069606b81a5076d0b9625182e4876f30546098b8b12663024300815d0ea616f43aa43b38bee16c4308436b899a0252179c1cb0c590696252800a81af11bc00540b5824a00b43e7408b81ae022a005c0b500162fdc179858d0afe069452442f386d6002e0058b8b016a162c5c3857f171a0bcc705434d8b221f4a004c0090699003e004800e8033002400c43b1801236ca06fc00901bd05ce0048172875f00246f343a380123bca144c00905110e7600486d6873700247124399801216b214cc00905310e5e0048e20872700246ff438580123702188c0091b410b6600483f6835f00248a2419b801244620bdc009224d03fe004847e817f00247d24095801202fa019c0090065020e2d381db02f501fe2c8803d853a437a005c07f016a002c253803d0bf2020c04a81af05e6066a04ac0b5001600f42fc807f094e020c04a858d05b22394527805b02ba0a743148a08812b17e4253808303d60bcc04a857f0622057456785ef070902562bf828481073054604893302ba02542558e230e3a1d3407f407f801600f405a808300fe0e4c1a480091d7a099c2fc8d95037a12a4263842b1d6a4534306879f055a449c2ea847f09260a44102855b1b4d0e4e2fc8c15181224cc0ae80950703131c2544095a29a303c56685eb070901fe03f803d0692020c75e8095041d01fe5f6807f0b1e294203fc009007a020c24d8c03083a2fb460a80b5037a3af42fc8d9504ce045c05f807f012a30441b1813b159a042c3bf8f9a86e3169c40a81db0bc6176c864829b004e1822188ca4f05e6302a142c4a711ca0bcc49a423d82ba392201ec4750017002c05a803d010506be2c68a5882f7015c304403d893e083c1a485a7092a076c40a80570bb61822005c0b500123054422808304ce127c5f6846b17fe1524387858f0b0229446088495007a169c0ed8c030ab6172c02b8e190016436423f40b78a0235f205ac371047a0dc40d78371016e05ec041838106222b44314829d050a443c05a43818b0a0dc605b817b010630546098b8b181224cc1338e630afa30440ed82b71a722b3205bc4a7016d0256004802b04ce1e2409c8119012a02240c58d7d1c410b0e044881482f711ac0bd8474830b05740c0ce490a921c720bdc49f016d02d62bf85851839020e04184990169026600485a71bf60dc404c82c3030206140ea847f1fbe05ea0c0c5a706e202643b381810bb60dee115805a86d72fdc2c58be6816b02d4099c20f026502d605a808303d2125423a436582f213ec1adcfb10a990d5e43e84928587002405e80ab01760b0a1a4c58d1bd5083e2c5820e826704cc5f640b58106126405a42f18bda106c2fe874b0e0205942848fc485cb16142c58bf2816b0b9405a8bf285cb16140418499016a2fb2114c4ad04510ae60cf81668297429c10541018bbe178c134805b1f962272041c14b17ee020c2c68a488107))) (q (q (ReplayFast.packedGroup 6 0x11f42b1856509561f4c8a683be84b3128404740fd8afe096a047c0c90162096415e808f01fa0adc2f785fd0e96160c1918389070217bc2fe87530e3e0f221c0c58314f60e0451343c982ba1dcc5118e49093228921c4c58311c223ac1c0c41b03dd0c8e51088e9069629c215bc2670162032412c82bd011e03f41c185ef0bfa1d4c38f874b0e0215f42c182b70f9e060c7e1810b07123f144508323008a23dc1c08d3e871317bc2fe87530e3e1d2c33987c311d629ec309815d1c46441407a87110e9e136c1a3c3b5018e0a9422643238bde160c28383830bfa1d2438387510e4e1a643a5870d0e023f1445082df008a349c1a38381130a2a44275819f03e63e5429381c5047e0c8c36c4381870617bc2fe87530e3e1d2c386867302ba388c82391050e221d3c25984b5018e0a8c34484990f890d1e4779047093223b215bc8e914e229b40ae8e49093229ba07ec5ef0bfa1d5436a87510e4e1d2c38086bf032219dc3f8857d01fa00845ac8b61032217bc2fe87530e3e1d44393841319ce0adc4cf8b5d02ba388c27587d3068e1c42010c19100410ade2f785fd0e921c1c3a88727121a24240f9891281fb06445aa8b4d0826339c596899d090e2d42047c383011e17bc2fe87530e3e1d2438387510e4e15fc2be858307ea33646908a7d151e1f2c3e4815d1c461c443a784db095612cc25a82a301aa453483681f31531023e04780fc83ff15f425b848d06962de207ec5ef0bfa1d4c38f874b0afe03f40ff8b5b129a0d2c64841ff883607bc4888b6d1c46126420f41ef8bde11fa07ecb4f03de0d2c4a2408f8bde17f43a9871f011e15fc2be84b7091a326c0ae8e49093232ca047c2671d7a17bc2fe87530e3e1f3c2bf83890bde15fc2dc83830bfa1d4c38f87550932023c4a68c9110fe220c4ef8c8b02ba0adc71187110e9e136c0fc84ab076a12c41c0409ba0da0cf404d408f8bde060c2bf85fd0e921c1c3a887270d321d2c3808fc505be138c4f6808f001607cc660914d0b5603f426883cf079217340ff83ac811f0ffc0dd8cc109d6023a271c5b9070617bc2fe87530e3e1d2c3868755099a22344a9889113ce057415b8e230e221d3c26d81f9095612cc25a8381854608fc1ec85cf229a0e02266c30f1f2e3a2c085836107b20a6c0fe83ac8713317c637894502ba392424c8c66857b129c12cc0c90162096427184cd0162032412c82bd09c617bc2fe87530e3e160c2c08a6111ce0574711871109560a743e783892212183a271c5ef0bfa1d5436a87490e0e1d44393874b0d7e064433b87f10afa160459e8b3b1692104c6738b2b03e62d1215ec0c901620af404284cd8bde17f43a585830b02357c52e8a1f083611fe1d284498ace059215ec2590192004c23a42598f7e096406480b10afe09e42f785fd0ea61c7c3a487070ea21c9c2dc858119d624ec68d885d10b230bc4e5815d1c461c443a784db095612cc25a82a3047e453483681f31895096606485ef016217f43a582590afe096c1d28d1b0b02159c00b8c2e84b716045a1425981921f3c12d825881db177c73f80ed0c15096e75e82670056062c24d857f04b60a6c0fe813a84b704ac2f785fd0e961c34380810b0232096c01982bd099a319c61c847f089206ec00544cd861e317c3318c2e88ff17bc2fe874b0e02319c4468c8b112232bc20d88a11f8a13ac3a2804502ea117e130825f2149096e6378c430cc632a2064c46f094602c412d84a5003203242c1858114c2239c1a58a1e819302c42f785fd0e96096c25280190ea61c7c33982670f9e3f0c08585830b0229844738a5d0f7a05748828e230c261c4426d803f019212cc25a844d85461a221a6c5831a422a3c514834b82ba1dca12dc4a3094a02c42bf858119d624ec617815d0302125c61c40cd8bde17f43a887270b02309c5f38c23019a13ac23f4115822a44120bac7010bde106c450873f04c203da066cc27033e270a058c0cd069602c4237845308e617bc2fe819102ea13cc28c82df08be19c42be8bba82eb1d4439384e3177613344d940b182ea03341a584730162096c22685ef0bfa1d2438387510e4e0d342c183e903e628c212dc5ef0bfa125419584e3176e1d1412d886089c706443a887270e961c042f7834d00433f1416f80210a310d2e0ba85ef0bfa1d2c066849f08e6138a195cbb1065505d623780cd82ea03341a58474869b2e245d4848713610d2e00c84a308c505d606684750afe16042518b98819b03340ba801308a505d62f785fd082615543a8872708c61c640ba834b07d213941a6848a8827378c20940cd89d20cf423885810afe20c45da8ba70ce2106c06681bb17a503362f785fd0ea21c9c34c84eb0e8a096c13981831372067c0e281c30a4e033471a4217833e085a274c57f0afa2f5a009cde30322004c43085e304d206bc28c44e38e0215fc5d38bb5171635bc5cc44e18afe16045cc44d58afe2e9a266ca89176d132e4fb858513fd105620a8c78899322ac443878c8987063413944b98b022c7a249c581135d123e2c188cc8917160c4bc42ff85fe0e12243c4eb033e11fe1908526807b08d42e1803d05650e06836833d0ab509367f98e5b221905fe054824d02fe080a161c2c30415050e2fc81430c1a02041c044779962162c61e44638b061604519445f8afa2eb2229c57d0b06290a228c57d0b02) (ReplayFast.packedGroup 6 0x17bc2fe874b0eaa1b5435f85871bc6064443080130f9e19dc13480fd1701051e0728b668287046c222803d00fe17bc2fe874b0e921ad435f81eb028609e40b18147168d058e2348c2910d2313424d826708ee17fc68485f9022e06f40d54143823611142f7807f0bfa1d2435a874b0d7e07ac01e858b02862ddc0a3c25d053e082c7cc88571c96051c17b414388d2105413c88190936099c23b85ff05d617e408b81bd035604ca08dc11b028601fc01e85ef0bfa1d5436a874b0e021afc0c887f1004219dc5af4143823617bc2fe874b0e0204ac01e814310ce3134619886308363f1417a82e90a1205d422f873e828717bc2fe874b0e02046c01e81430b1632647e283911d16126c23b41439926001c661411b807a046c00c8c7118c2058c0518c7f093631a40f2832108262fe208dc03d094a1052058c4710015023e01e8b9d0b162f5203fc03d00fe2f842c3808e80ff00f404785ef007a01fc2348bab0bfa1d2c380858b17aa104c5c682eb093603145e1407f807a2ee401e807f011f129c5ce407f8bde00f42fe874b0e0212945d5858b00422f5201ec08f08d6075c04780b100fe00f42f781430bfa1d5436a874b0d7e046c2c1857d086228b409f8a94823715f42f785fd0eaa1b543a9871f0b0634fc47b815d0f9e388c15a818d09560a74886811b21f502c601e8cd900ff02c40c9807e816301fc01e814303ae02c424f857f03fd02c60eb807f007a050c058849f03d617bc2fe87550daa1d4c38f874b0ce60e0c2bf857d091a12dc26488b502ba388c21382b50576035414e82a300060b8c31d810b01d7184c88280f500f902c6047803d08d2117201ec5ef028617f43aa86d5011e069c234803d01d6075c2358583039617bc2fe87490d6a11142fc80a30162289c5488dfd130902c62f785fd0ea61c7c3a486b50e9604c405888e0839723a45388a21027f05741ac40b18d7e0a7c1058773027e02c2075c07f0326069a058c6bf0bde097410581ef04fa03ac20e9056807b023c03f8143034e072c05884a71d7a11ac13385ef0bfa1d5436a87510e4e17e4051840509fa0f0c24c858304b22614548819f09d614942c88009007a173212cc5ef0b06028c13385fd0ea61c7c3a887270e961c3409887cf091e23b44798fc3033e13ac0858d508163129c23584690bde17f43aa86d50ea21c9c051858311d229c44bf8a7502ba067c27580b10569072e3f881a78286023c0d381cb03ae11ac2bf834c839717bc2fe87530e3e3674235857f0b06348454785f90261069e03f849f034e023c03f8143094e11a42f785fd0ea61c7c3a586bf0bf212640e5857f04b204c45b682b7195104c60ae81311c4509662bf8953122210740f741cb8bde17f43a586bf0afe25145a782b718cd069e047807f08d200ac064c2671d7a17e40de84050396430c07f82f9075606ec06482048287069c0a184528467107421b4143811e01fc23481a704b609641198583143a097405184990285096e0d38453034e023c03f85ef08d2096413385fd0e961d44386848b0e4e160c3e78fc30216126451c8d5d21fa12ac2b18565229a1f4c1f442598b0628d2119c1a70345075e253807e834f01fc0d38193832209cc0c985e320c5064e0c88de304e60ec42f1819281cb031416f80e4834f13a4047807f094e069c2f785fd0e961c0435f84990afe20c44938bc1083a031416f81cb1646097408784490515072e24c81bd0bf2099c2028d950dfe02541e180810759069e23484d48287160c1f48821147101fe047846b00fd03260eb8505073901fe047807f1f361d4c38f80c9028616042c18a610466239a0a1c07f0192021404784690f7e16047cd87490d6a11142c18d5f154e287c4be825d1bfa050c0e581a706d1050e7cd874b0d7e160c6af8a1f053e082c3b981ef1c9610748a840c980fe3e6c3aa86d50e961afc04780c904b2064400c86770afa160412d827102ba050c3e78b4884e31f3c5a041439bc617bc388874f053a08d40a18db084b71f3c48542598192023c03f8f9b0ea61c7c675893b046705747118711044712ac13841f38bf21832064c08f00fe3e6c3aa86d50e961afc0648de30322004c43086770f9e09a407e857d044503f62f185190bbe179467381bd046603b42328203099e03fa064c279011e11a403f8f9b0ea21c9c3a585811a36126c2bf885f139630e420e81ef01fa099c01587cf03160e5c2fc81bd080a36546be802f02e603242728c4b0ab61f4c2c8800883573654064c3b9035501fe23184e10322023c2f785fd0ea21d2439386b5092616042288ce70fe22e6c25c84eb0fa601fc0d840b180fe1492047c0b1011e032424f8aa681930964058808f019211cc24f85ef0bfa1d2438387510e4e1d2c3808d5f0b0616041f08a5d1f8a07cc16f8d2706a5033624f87be8163023c06480b104b203342f785fd0e961afc3aa86d5032219dc380825b093e058a12dc19100421f3c2be8b60819b02c412c8191011e03242098ce7093e17bc2fe874b0d7e1d5436a81910cee1c0406680210f9e160459e4259811e127c12c808f019202c413c85ef0bfa1d2c35f84951a36096c2bf8581127603f461c82b7821e082a12dc4950bde17f43a5870104b6042c171829d12761604314857f025a2284617425b8bde17f43a887270e961c342c0857f187230bc4e5842321fa)) (q (ReplayFast.packedGroup 6 0x15f42c082750e962b8c56a81910e021f3c13984f901ca178c0bf820915b2146424d90f0807f00f4006801904e900f6006857f0b022b72006c00d093e0104553803d008200fc006804f08de17bc2fe87510d321d2c38080531abe163c4e780a318a6356c220818301c9014e006803d008211bc2f785fd0e961c04235847314ce29dc53f8d6f14a9013e006849f00a50036020803d009e00fc2f7807d00fe17f43a587550d7e1b54047800d16de017c549400d8bde17f43aa86d501421624006815d207e1dcc4d3400d8bde17f43aa86d50e961afc48a800d018d0286515813f11e9023e2f785fd0ea21a640478a9313e21f3c0c18d5b0b1233240518ccc811f099c25185ef0bfa1d5436a874b0ce60e0c04787cf03063f0c08580a10b12031c0ae910503ea0aea063c5ef0bfa1d4434c88d912de356c0518968814317bc2fe87550daa1d4c38f874b0ce61f4447a815d0c26388c88282bb0c52136c07a8346811f251c53b83f313ad01fe03e8041007a013c2f78bcd125601fc592825d09462eac2fe874b0d7e1c3424c8bc30fd2043c5dc82870446357203fc92b148220ec41b83830bde099c4dd85fd0e961d24380870d0d6a16245f084a317561f3c7e1810b09322f0c1878d5d1c5a031487e8bb9095612bc02280f305820d9c8a686f10bf22f6c30c860d033e097c3ad407d808200f402785ef00a617f43a587550d7e1b5403e83d714c20a7c7cc82b5056605740f888f480fb17bc01e80530bfa1d5436a87530e3e1d2c339804f0082099c53087cf1f86042c03e88f514ce0574882839509b501f62c7893f02ba441481f841080a7010401e8d42809f010401e804f094e17bc2fe87550daa1d4c38f87490d6a1d2c35f808502560f5c530825d053e082c7cc88571ca60ad4159827d1c5208340b7815f03e2073c0b68a670d420f6c08984d6809f010401e8a41094e37e201fc041019a17bc02785fd0eaa1b54020803d00a600fc4b18a9b1986057481f89f6807f00fc2c683f715260d2c515403f8bde17f43aa86d50ea61c7c3a586730b1a0fdc2c587d11526057415d862904220a7415282e302164414309841709b600fc063838c80bf0a7c7cc81f10565014e0208d0e809f068c020c05f0326017c24f805f00fe07ac01e808f009e128c02985ef0bfa1d5436a87490d6a1d2c38086bf008231c45b7825d053e082c7cc885704fa0ad4714810d05ee04b434f88a1074d01062f785fd0eaa1b543a9871f0e961c04339815d110e0aec314829d054a0a8c14f8b53102e136c20b80d5000612ac1da863b014219ac02081f316bd01060ae84db0ce22284724804101e60452029c5ef0bfa1d2435a874b0d7e258c4a3891504ba0a7c1058f9910ae0bc413e8e2901ce0bdc3658104809f023c01e805f00fe046c098802b1d7a013c6618c7113e21614666807d01ea03cc3e7818300a6161445188a70bde17f43a58701083619c432382e90a12302c39f825f0c321cc466685ef0bfa1d4439386990376332410b87d31f2a0c94109859e80fb333463885ef0bfa1d2c38088a100a70324649404f8bde17f43aa86d50e9619cc0ae8887057618a414e82a305c6042c09a9105007e1f3c0c1804f0b720904265404f870607ac063807d0c821acc31d85fd0ea61c7c3a88699048a136c20b800300a6013c0e2413184ce00ac2f785fd0e961c343808963128e25742c2896f0192253c24c8fc512ae0b7c26687ce8237128c02f408f807a017c2f78bd5011e2c942518bab0bfa1d2c07e8499178503f638081fa811f00f402f8bd5179a17bc01585fd0e961c34251858517c2023c3e7409b8a121cfa047c267019212645dc843917860b7c266405f807a17bc04785fd0e961d5435f86d50136064433b805f0f9e2d1a02fc03d00fe17bc04785fd0e961c0402f809b0d7e1d5436a81910cee03f42c3811b02622d4c24a814682631fc404d411b8bfa1d4c38f87f116de2e040ae84131b6e2cd207ec1910f9e245204dc03d00fe023c2f785fd0e961afc08d82790266026c6228495187a03f43e78183007a01fc04785ef0bfa1d2c02f811b082a09e40998c4d0136311424a8c3d083a04c407980f5139e218c43488670b721d44393869908d630cc33882e91a1214240dd873f18a6097c10b8f950fa6185c19282370e5e167a098c5ef0bfa1d2c380803d114211ac619409b90c6219c2dc85ef0bfa1d5436a87530e3e057426d82bb0c52105c1ec83b501aa08d410882a50262026c2e74133807a162c03f808f0bde17f43a5805f023610540b18cc30e0211ac64c8d6f08e604ca0b1c58b0bde17f43a9871f0e9619cc0ae84db0c521dcc1ca829d16ee35e4882414388da156a02fc14308de00642f785fd0eaa1b543a887270d321d2c392827902c6311462689cf02ba0aec3148237047e0a74152829f0d762d1c24b8c530f9e017c2738217033e060c0c087d30a1607141e083410639058e13c85ef0bfa1d5436a874b0ce6162c66189f702ba0aec3148235053a0a7c35d8b77092e334c3e782e319620df40cf824d021606048828c99072a0e3c86f8f4d0b823d420a1c019023724fc2c5896281fb0adc5a3408f811e01fc01e8b9d03221fc443085e304d214642c38be102fe43c4104407f894e128401e85ef0bfa1d2c380811b028601fc2348c290322126c0728c3c80ff050c08d803d00fe) (ReplayFast.packedGroup 6 0x2a1a01ec03d18e50bfe47788eb1f2e23b2116c22d14d6161c55542f99516161c52f42f793ea2c1c665807d12bd0bc6177858f15022a2c0c08a9485df311c61f8f97186908462c4858712f903be2d3818d09ea229407782070421084e120874e81df03bc109889d1c3644a208fc2ad023d08562d88ea5004a35fc0ea821485db048c0e042dd82ba245a104c20916d90b2e22a857f0c290b0612e8ffa829b18ac0a642a385462f620b5c58502d5010665a8c9d008212b4663426d92da328465c87e9199505ae6708ca7170a322466e8b1b02d6106c136416b92e62e141948b1b02d632fa020cbd90546010215ec5e3070a0c2428c415782ae0dec10e414796e22f3c14f8b048123051c048421d8b4e087402d42b796462db40ae891085472dec14f8b0e850f2f642c58ba084eb16144b941558af215cc2da912880db23243c8881f0fb221bc036889a827f23f414f890a81f717e4263842b01f618342328155027d00066f78e7d000109c60f3846484db0974361814c84bf139c20d867884b7176c44e4259948a24bc5648ba1177a2ca45e380d717c5085626282ae82af19247fc860a82370ca408d401f803e176c10a81571cf615d4122860e82af007c00e85b50b6607841bc8578824f049c0aa81570c1909167e5822b055e00c418c422d8b1e162462e420786e616cc2b94149829215e42ba801f040d088e305821da18e182210cc1750851085e2f285df045a0b3424a83791cda02ec07d42158c06336c2b9413186f239b409840ef8b4e03bc0f785cd0bb6381c44e419b855a066a109c5a708060fe4108889d0bb6016c74f8608842344a47e580b90267134484a40ef83de03bc099400798aa327c0038c80841b00842c4820c82e705cc2c2858d021e2a2a0f8c3a5053e082c15981f1041b3f4c54241238b6217dc01281230c1507ee10885850b1a28b20bfc21503ae17f43a5875503961afc0bf86d5041a084c0fd4215839605fc1084213853e3e643b982b302ba07c44784211945216245bc420d998a16245474209853e2c020ffcb6d1222388c59141fb9426162458641f587de16145638bc517ba2eec032c25d08460192067c5a70bf207a406741ef8b4e033e067860883cb162c5a4417f8b0a16340bf8a2d0ee628620ebc5eb0bde2c242f585ef0b0a2c4a0e7cbd70b0e2e620bfc17302ba05fa0e5c1cb0b1216345eb41cb9486161451e41ab8b16163451941a78172078c70c41a3821e32da089c1131556161454f417f8b1a161454a417586160bfa0b9c5850b1a23da0b6c2d51f6619120b1c5dd0bb60b72027c5e5009d054604e8cdd0b0a162c62e41499d6e080a0a3c147029231f2099c5db0265052617582ef18a1051e17682ef185904fe22d8356826b00a41c9822c813b161c2c28c5080ff099c1c2809d00fd04ce6f28572826316cc307412f8bf216cc6c04041808231f203fc5e300fd046e6448b1b12e632fc10c8b84822b04542c485870b0a298a08ac115153a163c62741158b16163453441138b12163466e410d843a08547ae40398ea21a640e1810d0b1e00e2086ca53033e2822075c79f1afa0f5201cc0391595039627d80e4802b005468840d587d646541a08def000203540978e4081cb17ec0b9803281ab39341a08e4e819b3ec4896871a8193396c0a488a4818f383c452855a8143061c039408f9f6214c438d40738aea15dc039808880ff15e41b7838480fb067c204405f89d6097413640539a7644b41658d268073067c5f74023804635c46b5833f1ad9008e011834506863cea011c0231e8d00de01c80370001013e2f182dc8083259c5bd8b0f043232d201ecc6316aa1fa4635402192ca043c659400d924e043c5e04003801a00844c9800d00422b1401f89031606057401e80030c021d5436a81930e26285a001c00d07f600340108b03158a00fc481803d1616128c574838303d605743f987f50c021c443a587530eaa0a7433987010e3e1b5426d84d905760ed40a8821101aa000c326863b0dee1c54075810b05c62ad42c2810f07e2191c25f403d801a0084562803f12062c0c0ae8ae1008200f430087f70ea61c7c1f38db710c22c5c1f68ace808300340108b0b0b162b8201fc021001a264c00680211b060034010803f0b0e2c5a01fc021001a360c0068021007e11a4574858b1616010456782eb01462c447f6874b0e02031424d8afa808311b401fc021001a2bcc2f685fd0e961c0401f8acf00822ba46b78d82808300840068af3007e2b3c5818d8307c63a2c24b8afa807f0034010803f08e22ba201fc4a7001a00842f685fd0e961c047e282df15c2162c58585550a3600340108ae10b162c2c0c8803d8b1e285a010c03f08d6003401f803d0082008424f82748043008424f804e8043064c0c88ce707de014c2fe874b0e0216040108ad680a7160456a404f8afa113a01ec03f093e00f201fc00d007e013c0c984a3070618043a587530eaa160c339871f0daa283450387b50f6e284425388df12ea057471184db05760ad41da815101aa08dc14e87210c7603ac08582e3093228140878a0e809f00341fd81eb008200fc1c1800d0c021d2c3a987550afe19cc38f86d515821fac3f78b0115ce129c480815d1c46136c15d82b5076a035414e821102a21c8431d80eb02160b8c24c8ab3021e2be2020c4a3007f003401e803f0c02)))) (q (q (ReplayFast.packedGroup 6 0x2e5a08dc773051a05744aa40b187de040c2fe87550daa1d4c38f811b0162162c2518b1e81630fbc2fe87550daa1d4c38f87510e4e04d44868913036602c209ac15d017216140c08b6082372c84487815d0172084c5b4410387de17f43a587490d7e1ad4081811b026a2f2c5d984e7088d04d61058dfd021e256a08dcbbf1bfa32aa081c58b09462d02032c065020626844cc899f030a233a081c1030bfa1d243aa86b50daa046c14f83a50ee6215c159858502de057c357411b87a20c3c4d94103936a0d2c46a406593ca268c4ee806513dd040600e8019093a003203fcc390b0e32ca006c3ef00fe0034080810304ba2c8c15b862882032b040808b00820702b42fe87490d6a09ec0cf8bd30c7e2582056cbc919820a345b6400d87de02b40068ac10203240457c818515dd00362fe87490d6a04040068bb5053e2d6a006c7530e3e1d2c38684ad208e07fc14f800c820332bc5b28dfd178102b61048bc880ff279c46b89a513be0ef44f6406d80da2bdc2f88b1480db17cc2fa8ca0809f0ef4661401d803a013c077401d809e007408081f1093e01b402787be80db013c00e81010229014e2688608809f00740278053032a127c03680030946028462c406d9d7601fa029c26b04d2178c2ef851906120bf41c28fb3015a127c24c820e809f00742f285df1ac20834081811b00060c94027847507da3afc3ff87910c3a207a027c26b0bc6177c24b859300da33c405f8175009e014c46286088237040c106801d04d6178c0808ebb02aa02fc1b08377026a046c1f782ee826b007408085e3020609ac0aa8ebb017e0ddc1a04103841a00742f18135042e2a9c0818474842f000c2f1851902ea125c036413584d609a42f185df0bca04041838029026a0c142ae420d859a085c00e84950bc604040aa849d045a0fbc1068210842f007416685e3042e00a216bc58f173d04fe04385fd0e921d5435a86d5048a40fc6ac81470b1e04fa108c2111316163c4e8413f82ba04fa0b9c00302e6089c2c18282844f000c58c8be3044e25c2166c0031a890b16191894a85070d14522425988e61572106c20d0bfa1d2435a8087048b290c5168aa31bfa2862106c3610bfa1d2c38680870b1e30fc61589410e5a2d220fdccc712ce05745ec41f182fe044a050c10908e9027e1db8afe810f0f342c485871416287c1468a3280bf276433889e0803f0d0c501401d810e03bc00f805f010e027c13985a70142007424290950c123f2c16241e193f6162c4e941d1935e162c4dc40b99c46057425583030569027e2d390c90ae6176c0ab4087803e126400f849500be02e424b8d450b4e13d4452871b010e0dd404f4189960e332c1238b7282e7000c5008583131904c64c6858f13a502e600185a709ea229438d8375092e021c04fc0a91c3616a42aa840e810f44a427c81e080bf007c02f84990229017e192801f0932007c02f8ebb09ea027c28a830705f6021c0aa409f9d7613d40c4802902aa0ddc043c48905ae02fa02fc4f5003e1574183808702a9007e04f805f003e02e409880ee8267139c14141318b4e041c2ad83ff0b9a380c70284d1212a089415741078b4e227c2e48e031c0a036c88e8132817303bc018c5a703de176c44e8573048a42541e78cdb09a200c405c81e0803f027c02f801f01df000c147401f8b4e007c67d808b88e6156a00fc1ef0bb6007c44e818704e5017e04f817301de000c04584a30212041c5e38ac917be2ef45948bd11722017c5f1410783f6035c11c8107026104262aa8d65021104c648c890705e625c2083c583020e2e0a06bc9eb13ea278c25681f0811705cc04f80ef19e212a4001825903f6035c23882730636022c4ac895f1286254449c81d112e1022e00182590472022c2c1810681af27ac50088dd13c6265c4d580d713a5041e1068b1881df169c0778029114a1c6c08382cd1a6204c20b9c49f02e5089e1068b8283e327ac4ed88dd132e089c4d54173813e07c40b98d4485ff2b4c5728aff16320bc61758400841b32f418e8cde81172dfc55c8b6b16962e0c0cf836300ee3ccc0458e1283f70d144c641f18006127c0b9c5a70e36229427a8245212a39b428c912909be386a04fc09f02260fbc04f820d039617f43a5875503f61afc36a81f10b1a05cc1058a1883e307c4586420d839617f43a586bf03f6161410685890416284a04fc273013e0bc425182ff02370d3465f811b1a9e33421a6c34d0b1229121a6c3430b120d1650d8aa5145e23e418e8a8c85ff060c00183ef09ea05541b085fd0e961c3417f8d2b0b122eec5e78f9717890bfe1f785fd0eaa1b543a886990e961c3417f8319068a0d1c0a3815d1f2e40fc5404147952a051c6ac434795fa2a2c6ad8cb6868b27844f48f9713e50bfe1f785fd0e961afc380870d0b120bfc1f783450426010c0ae830b14e2284451382c31c590d164c2898313021fa44bb42f185e208b21a1c58913190bc600183ef09ea05541b0834105df17f43a586bf0e1a0d0c177858f05e22a54521815d11ed0d0e2c485871466282c50f8a5d14b6239c161814e868313d40aa833f219638748b386c507a50cfe238855c813f027c192c00318b1027e139849f09ea055424e8473013d0c8e6368aed1906276c5ab831d821e091a18cc90512d623dc6ad88da8263091409840a1805a0282185ca0f033e) (q (ReplayFast.packedGroup 6 0xf6452871b0aa2396c2a24029800e17dc01486bb02ae3afc707839b01dd00a61928007005217dc27d85b102460bb42a680210aa2044a014c5f7000613ec2d8812305da15341aa8021811e157a00ec5890b0a261a006c9fb0afe2802003c00d000e0074001802100ca00a45768af715722c1c4838ac9007a126404f403d800603a401e4029803a001c006802100ca035c00180290932089c08d857f0081046e00e8007001a008403280a10053000c074811b00520a7c151857f17c5046e5c1857f16f503a6209847481af000c50089bf01ae12642c089d280cb000c036849f092a225c02d822700ca02662bf810280cb000c036889703aa016c113819109f20dfc20981b500ca2ae417f890680cb019404c80e912da32e41788c1a81d3097427581650e561adc3878dfd178e0b94497409996fe2d8c5b58b39033e0d8c17583211e7a368c7a240659696250c62b8ba1063a310202dc003140227f44cb89ab11ba26fc4f584eb04ba043c0a54021800e000c00e82cb0006064c67140198006338a006c01d092e1274251800d000e006408d802119d2089a010c9ab029a27ea00bc019059500360018007803a01940068495000e026400b805b053a00841a88029007b2c3c2c58ae4805301b412e802900da097401e858b1892250c62b8ba1033e05d201ec9fd13c6276c12f89d2805327ec66b81fb05722f62010c01d000e003402d80650132005c24a8561004200a401e829d0b162b6c47e8abb01370574388403d95ba2c044808b0915de2b9c7f6874b0ea61c0438f8fc50722136c0ae8ac080530a7412e83ef005200f4074858b0bfa1d2c3a486b5036230c420d809b0ce103a62c585fd138a27343a5841b19e900f601e80638bfa1d2435a81b10b16309a01ec58b138500a61f78029007a3e6c12e874b0e921c0435a827b036209f4729819900c625846258c97077603a420d867101ea1cfc17384f0807b235c2fe874b0d7e1c0401e405b8b4e016c2cb9094807b277c45082c3137100a64ea8c77051a2e9a010c01d000e003404c84950042162c485802107de17f42c587530eaa2d0438f86d501722c7a010c01716da2d6c4888f9f0ea61d5438f86d501722c8a00bc18910c1001e003801d001a040424c8150800f00740068101000e12640d9400780420fbc00e8065001a040401484990bfa1d2c380803d0252162c0038c3509ce005a094c5fd0e921ad403f8cd51bfa2f5a01ec5fd0e921ad42c2807f0b0e312c6fe8b98805312640148c7b0b1630aa014c5850b0e3092010c01d001a04040108b7909320792010c01d001a040424c821e801b019400e8021005204a40068041007a04cc44b8275026a1adc39481490b0a2c6a0a4c06d029205540af8585194d057e0368149021e12b438585090e05055612e89f5199632540cf84e70a4e09fc225870a8293161465f413580da1c3413684e702ca2bdc57f87e9160d04ce0368897190631d44a58aed18ca04cc636403d96f616145c2400d803a01940108029025204d400683ef0bfa1d2c3a987550e3e1b54386870107de00f42c28c8d03ea10ec2848165160a2bf40aa8904807b161401e89488253054c25440298042019400e85a7095204a40c480290ab60ffc0c2402983221c6c1cf8028826b00740a4815300420fbc00685fd0ea61d5438f86d50b0a2da45b88917026a2c9a0a9c19104aa00a20a4c065004212a2080cde3032200a4183855d060a0bec1d8402180420524032815f020200740c48152820305ac08041d5858a2eba0afc0210292127c1a8414f883a33d203fc9f90b0e272a010c149003a127c032814f00fe06240d9815f004101fe0a4849f02a601fc0d9c1b3039f162c2c28ae283672c342c38adc80ff054c0a78149093e01940af807e82a705240a9801c834b162c2c280b1173e0a3462a415f84ba0fbc2fe81f50e961d242c2829f0e021ad40038fe1016101fe0a78149003a127c0a9802187de17f43a587550d7e1b540e7807f053e082c1598021021e090446b414f8292007424f834f029e06240af8b430b0e2de20c4c5e30bbe08740ea889c829f052400e849f00ca053c0af81538b4e054c2d38407030b1734125821d0bb622740fc827282bf16140f2414f969e2d945918b5b1686244420e8549029e161c338838b0e1e2de423d90fd0b4e12ac0968d9f0c1d052600e849f032213d40a481d503b2064418380291bc621842ef826b043a06bc2ae414d80da265c0d289ea820332d408089fa8237057c5b94065892e007400c849d00ca040c08d814d0b16128c572414d82be01b412e8185034a0624497895112da108c0a68dfc831301b40af8185021e06cc5ef8189177906ce0ae8242834b27f44f188dd0313139c0d2418584ba32e44ac8bc713d6067c14f817582ba059a0afcbd1195a27d44af810f0311046e2c584a31695040e65a89fb16f604064b38cd7161e043c1238bd880cb007400c8065020102c62c5820080cb12740f5806501620fbc2fe874b0ea61d54386871f0daa040c2c2815f02362af43f48aac8237055408d415f894608c20aac7e901722bd208dc13511f5040e55f88ff0172161457e40b18b16128c56d406587de158403283ef020617f43a5870d0162097408d815502be2484494842319e9057e3f4858b09462e520aac773051a05742c584a31279046e08d858b0946) (ReplayFast.packedGroup 6 0x31da020c34f0bde17f43a886990e961c040208b4516862cec4018b3f100e139c0cf8f951c5a17fc20e80d10e7e071411f804505d209848c840418bde17f43a9871f0ea21a643a5870d0e02162c5ba8b6d16ca2d3c0cf85ff083a38b40e282eb07160e4426d8741090100c60188041131e27344e589c3020a271a020c58b084227b44c889e713aa17fc1c583911f920e946a384ab03923954304403180822692014c013002e21840c885df04d206240768dc30406092c2e18222802f001c00984a1094e005c01f8d44802f033c0184013800e129c009801702a1004e00384a7002e004c2798ce30bee00a2009c007094e005c0a88017045a21840c880130bc6029200bc007094e005a04ecbad179e2eec00881ac813326047cb8982802f000c00b807f8bee13ec014c5b10246034c2a64017805201fc00b408795762e6c5cb8b93163e09740a740418b16266a00bc017008203ca03fc017008203ba014c003020200a41088087079500a600181010422021c06585ef00520a7c5a4858f145901c65878dfd19ad016e6748c5a80af087402b86088083035c04f4017816201fa003c007002e01040f4809c8083005c00380710006016c8a686bb0b56028c26782af00820a3a047c4690951016e0388003000e023c23481d500b6089c0b981930131016e00189fd132e27ac2f9841d00b5023e003846b011e12a2038c017000e17e410e80af00e208ac707409d893203ea038c017000e17e410e80af0b4e01c4112822b114a227c2e683ff0ab501c62fc81ef043a02bc2d3804080cb0c54139404f80060b2a00bc017000e019402782cb09f616c4091832e809f013c0388193064901c60328ce3009f005c27980070bf216c409188a50e36013c2a64065802e001c2fc800309f616c4091854d065e229438d804f809e019411582af014e095c03884591ccd01c60c88519074236c2032c3310b623b0427d85f9076611843cf83af032a0af2027c3310b6238ca00bc04f002e0ca46708b1b170a25cc5018be5033e17cc123825d021e32fc24a81ed02cd005e027801700ca064c165801700ca013c24c81530b0a040a032c04f013a039c671404f802e001c001804f00ca03d41c1849f0932054c234807117ba2b1c5938bd7178a2eb4082c5eb1fda139c119407180e22c4c55b87f9120a1fec5828b0d15fa2bac2f58fed02ba1074068874f0e221d4c20b823f046e0a8438f84af20da136a038c5ef0bfa1d2c3a486bf0d6a04140388dfd0416068c4b540718bde17f43a5867309921d5436a87530e3e1d44393870116e22df448b881b16aa2da40ae81a9083a341c31482bb09b60a94038410599aa0a345bc40f580ca013c00180e701de03ce5638b27034a2f5a077c0ef0bde17f48a182211bfa069466a40ef839e2c32032c04f137a26a44ca88db00ca127c24c89f3049e27a2032c04f0006039c05889f8809f000c00b8007088a019402780ef0932054c2348585033a10845918bc1158220bc5e98ba704ba17f40cf841d1fde1d2c3a4873f01ea03cc35a825281df013c00180e7013d03a658f858b1645013e032804f0006005c07481530482161421085fd0eaa1b5415982bb04120adc0ae829f120103a6032800301ae039e080801681af161c2c2821f0193312c1468adc80cb000c00b80650b0e26bc0a98585137101960278003002e019424c81530b0a26944c889e713da093c46b4065809e161c4cd89c911a60d2c4c7404f802e000c00385f9088a134c7db90cf0982125424f85b5211a049c08080a7027a155c12b83c5058e013c032809f8b0e16145cc406584823ac47bb8ed31ee6039c23c84bb097a0412027c5870401005e1928017009e01941948ce116362e145018be503da0922032c04f068608b42c484990505013e0648499002e013c04f806501ae2f740e58bad158e2f144968b271fda043c12e874b0d7e1c3414590fd03920d8486040d781ae2c4c50c8905160a17ac11c88bc81af17bc2fe87490eaa1ad436a8245028e356481f829f05b90196003801700ca05fa064c017009e027c06580c90795032e50c858f15c503262f7813e813f26f44d489f3132a0d2c46d404f809e027c24c8086813f005c0278007088a1624234809f1422285450388df02ba17ac109409f8bde3e6c3a587490eaa1c0438686b50daa027c50e8a39146a28fc3dc88e304ba043c20e8e2d033e43f439f80f501e60b243c1409f84820aec159829f144e0574470404f802e1624027408f88d2001a032c4f51d76086486584670ab9013e4bc88cd12ea25dc1a58984805317f43a487550d6a1b541228d5905ad005e2358007800e00a400b914d0d7616ac0ac82af008302a4125822b078a08141d485cc802f013c0478017000e010416585f709f616c42ba8e5b00ca11d2020c08f002e00a400380cb08e9005e02780070052010400b408f809e127c003809f19c5013e00380290192035c027849904f1013e00380290192023c06b804f01d2109407781450bfa1d2c2bf870d199a32ec3f48ca281df15fc5c040e986b63312027c5850afa32c44b18c99009e2dda06bc041000d032668c80cb000600862d8802101921d0a047c007011e00a2065c5511a31027e24f85f709f616c40128179092a35fc19c80ca811f085400140418bee13ec2d885751cb60704020828480cb0704020c3550a99))) (q (q (ReplayFast.packedGroup 6 0x60c1c1859103720eb403a805b00da01c40218319220a2a52021c07107de17f43a886270e961c341208043008a344c2df830b0436084c68a805108f901c651d8a39061e28da036c98512f24414466405b809a16240fb8239178a2eec1878bce809b1624020c9e913c20c3c4f9403b8026127c00c830108e900662518013800e004c00c80610006099c430805a8033004c2fb80070f9e006405186bb229a16ac6ca805702b63f0200cc007049a005c02b81770042070400c855e8043099c0388d2e803317dc2d883550075005e003824d0bee099c279818d0bce005c2d881c1007a008200bcd2f034e3e72009c0070026099c4308017003200e6001805a8033076c12d8082802f005c2548017000e099c00988610aae006413388610f9e00ac0ed878902c2386409282ab005e423c239800b066e00e417086eb00f100e61ee807880473b3c2bb4017800e099c00988610aae00643e7802b04ce21840ed878902c238641558125005e008c12b86eb002d008e0178205078a0f7400bc0ab067611c40058e5d00f1004e00b80070f9e0c6c04680410072008c678806d095201344978ba117be2b24522801300ee067c7094023800e005c3e780390082023418d85a7004601f42548059009a0a440344071834e02d2036c0390082001c3e7808d002e008c6a2405f954a067c50d4023800e017c3e7831b0b4e01f40be840b0b9201b40d08291011611cc38d8fb100e224e4483802312d901c606a840915a6067c60d405f8f9e099c02f8fc300fe0a5470c805705560c447ce807080ff1f3c0bb8fc103c616bc036404d8072001c133804d1c0a01fc049829a8047067c011407f800e005c237804d1c0a380c2688235007201043e7808d0636060c0bb8d4d0b4e01640838e7b053a0a440d08fab05ee11c403f86cf0da61a5c38f81c3014a24e44a88959013e250a052c0d507d606dc0ae8bf51836148419a404d800e00e4133804d05363864049c057024a00bc1e98d4480ff356415a88f902ba2a5a026c007002e11bc01c87cf011a05dc02681e3015202f42d784711c0101360038ebd08de1f3c18d85a700b2227c0ee85cd053a0ab414883d90772156c17b871b06c201340ae89511a8e256201cc041000e1f3c046831b0306005c00183ef0b4e01f403f84a900be08d40be840b00da172414e82910342344c04585fd0e961c0423980cd0072246c48f89211ade247203fc0070006005c2d3807d03ba0fbc02087cf011a0c6c0c18ebd08de016408382ad052201fc04985cd1c0606842688e7b1f5611c4052409387de000c046831b0306024c1dc855b0a2602962fe87530e3e00e448d89251246248448e809f895a34a201cc0d5081246540df803880ff005c001800708de016414e85a707de01042fe87530eaa1c7c36a8d5900fe173404cc235056501fe08385a700fa016414882ad03ba1f3c0468ebd07b2024c1dc855b0a2601fc043c8ef11da3a2c475407f81aa02e45274041808204c2038c5cf0b9a143c6d44041800e005c00183ef008212a402f8071135e163c4bc407d914a015a038c2350b4e17f43aa86d50f5201b626e860e80bf169c44f85cd062e0ff420384df018e066c84a40418b4e1f3c046846f020e016414e82ad055601042e682351c0613443048e7b0bb63eac8b3889d08e20a442fe87550daa0acc03640419d7a0f641dc855b0e360d842fe874b0e1a017c020406d91a203544d6405f8b1e271c4e28d471391005e08a8017154d015e133829b1c3202d200bc057002e12a202bc05709ea110c28a401780ae127400b8473059d005e003849d00ae13d428a82df04ce179c2f4805f002e08b202fc4f50a2a181438d84730619005e3e7808d0636060c14082e30216017c128801700d60054496406b8b12161c519401780be094403580170ce230d42c78a8080d717f43a886990e961c341208043008a16247588e6b1c3e3d840e3830b00d63454070821b04ee030c154847c80bf17f402f874b0e0216244c08fc512fd01a64978bdf00fa2b22031c3ef0bfa1d5436a87510d321d2c3808d5905660ad47478241087a04b418c4057867e09642544045808616241858d150901010604c898480272e845f18363178d001e003849b002500fe2da85b3012900c613484c2805303ac1394017802e30ac2c78a78802f16242c38a5a8027001c2538029002600fc02d40138026001c25284a10052129c03f801700620a1c036889703c20d44020858b18ae2b9427382c11bf901066638cb518a231f40388c9d0d7212b438f816909ad00c62d385f900ae02ba00bc007094e01fc01484a50942005c0e88ac301d208bc2fe874b0e921ad4018858b010d00c6386870104ba2e645e98bc1105e2f245d3819f083a10f421d827f02ca011407082e7071613bc7cb8e38802f001c00984a70052005c25084a500fe169c0c48273030615840188041025601a4064806315aa2b7c56c87df0fc217ac7f684e7083a1d2c39287010e7e142c716826304ca0ba417a8d6880c717bc14f828d0bfa018c61d80fd0e9501a60038013094e00a400b84a1094a01fc2d3818904e6060c2b080310082162c210809f00d22c045848af91fda107487f874b0e1e1c0421d838b08f63e5c255907115dd01a62c5828d015a32bc2ff841d0bfa43fc1c5874b0e1e11ec7cb870100d238b204fcae7051a) (ReplayFast.packedGroup 6 0x169c2fb81bb06c900762fe87550daa006411a82b303a100662d3889f0b9a0ee42ad4017801e0452009c00704ce3af47508089052a15e403986050921003e0008499001e000c00281911a89003e003800500023af424a826701be13d42f384970026003c23a4013852a181445240119a260cb418c400f831a3af405980bf001e06bc1bb835502c500163e78006800300040088007094e099c13980130072062c003802b04ce3af43c482b102c20464302803301120b6c00240118022004c0038267000209cc0cb8017010a099c08b8ebd094e169c02c8107012e0aac2ad83b90b9a380c26883791cf5005e00084a70026045200ac4fb0b6207047da873c8027001c133800104e6064400984a1094a00546cc40138002129c0038267000209cc0c8824d0022021400b8013052a22941e990c10c0a0b6a00bc4f50bee16c401e82848027001c1338273032208b4000800704ce09cc0c88031094a004410882510026001c00880010256099c13984a5013a06440354013800e0fbc2fe87550daa1d2c3868191010a13d41338d751d7a11d4009851505f60a6414e8016802738c40c8808506ba004c00c829d02720b8a00cc3ef0bfa1d5436a874b0e1a005e6ac82f9056609045408a9514d23a2c1c38f96802713d413381171d7a012406e80bf040e0252008c4a10003004c0008011093e16ac2518cf708e900460008007002201843f8804e802317dc00387cf049a099c00b8057005a065c0bb802109f616c42f3828508e210d2000c0070026099c008849f0946007400083710006008c14d810b0032000c00f4023800e1f3c00081f903fa074c0098011093e0dc4001801d0032128c24f82671d7a008c15683c30b9a03741cc402386e20a5c085801f803e008c2bf8cc712ce32741148cb4804725c465e8ca50452333a00fcc870afe31f2000c013000e0044251801d093e1f3c12681830706099c75e8057005a065c0e48177039a061c21a8021006a012c2d38059020e077414e82ad0522156c1e1833d075a17341b08e590ae208d488e8d230bce03042f4801f004601a415986cd0d9e1aa434b81c70386017402f863103ee18f403d858d07d638d40004023931a16344fd401f8bfa1d2c3a887490eaa1c0438686990daa007c68981c703860cac695805d0c62008c21d843d0e1a05c401384810b1a2f02013cfff00ce038c30b80f7057e0faa011c58d174d007e15989b513663e5c4db401d800e004c00884a3093e1fc405084a3002b041c2aa84748023004c0088193002a013a00ccbe30afe2f6200ac0070026004424f81930aae1f3c0c782671d7a076c3c481611c320114085829d05561394280801d002a006400f802303060b7c01386950d9a00fc102803b046a2f7c7ca8ac8807f02041d0803f0aed00ee04c8204803f007c4df40278e4a1c342858cc7193a411c65a4015803a0a742ab81830946005416f802388ea0b641af401d9cb2008a00ac3ef0bfa1d2c38087250a16005400e8027065610ec5d340278482189200ecc9b1f8a31ea00ac9d5018a279a008c0070f9e09340c180131d7a006400880570aae065c0bb81cd030e0084025849f03ba11d41e380bb055a0cec171835f02160f64089825107de17f43a88699003a00540e580870b120c6200ec01d008100460088324803f276c46e89eb13c608a44fa40118032004c003849f04a21f3c0c182671d7a13d401d85150aba004444b80430216413c02281c903ba007c07c871b017e0d841b68e59004e0474026809501ba01d40288a9711f22914546815d026d014644b805b066607dc35386ab1fb21b44240903f12b20574656401f89ea145424f806f04a21f3c2d98051003d011670c8045063d01460c181c903720eb403a9067014e13441aa805100a6016e2c48be480a70ccc0fb86ab0da216240f6903e8087001c0098019093e00ec27a85150aba004412887cf049a060c1338ebd05360a5c0e481dd053a0ab416c80530e360db472c84d102f6010c06e405195562a5c47c8a4500a22a0a026c25111ba26fc4f189f5064e0132029c01309ea00ec28a855d000e099c14d81dd1d7a0a5c15682d9053a072400c849f00221f3c128824d030616cc0dc86050c0e19141d6804380ea010c5558a9711f22914541898d00a30904026c15d1151010e1288043009a2f7c5f28ac9177a2f1c5e8819f047612b479a404d866635646c881f680871624501401189ea01bc3e782670022179c0218f9d07ca0ab430640439d7a099c27a85e70832127c14d829703ba0a7415682d9009a00bc021871b06da014a021c3ef0bfa1d4c38f874b0e020cf40c18ecf0085013627a85e708320fbc2fe87530e3e1d2c380833d031a060c0b680bf01f2010e6918043009a01440318a3b1472238c51b8a3506920602028c985130225e44c1823d119901363aa86d50e961c0402685891ab22f145dd892d179e10cc0968180809b162446d89bd013627ca008c26709ea01142ee833d0a2a127c3e78ebd06ba0d54691805102160044021826f009901462ee87cf04ce3af414b80f10c0a013607c80be808b0a54302857480230fbc2fe87510d321d2c38686a90ce609440c181c903ba010c38d836106da025406e8075002201b40388045068e43f453c4011809a16240fb823906562f140088482808707241f785fd0ea21a643a586a90ce6)) (q (ReplayFast.packedGroup 5 0x42fc800508d209cc126800905360a5408c82ab001e00ac430818b07460e5c692842d016e455c16a8003094e17e4236800b0ab602442328079001a3d047aa8eb91cee36947868f851f020dac30380db01b233e4086816f01c200dc061814100a9003e0038ebd04ce0004002846b010a005c05b800904e611a4236800b1a06003c2f0845708b22274012855700f2129c206400f816e126c2fc85e7094e04bc0f3837908ca10fc2bb400980020014003826704e60934234812b0bf23af40bb800903d600ac43081db03f207f41cb80031a4a0b44253846d0122156c7a08f691b4a06fc0884009800a001c000826708d609cc75e8009010a005c0e685f908ae04ec148860c8013099c2fc85e707be3edc04284f5039a04ec148860a800b00040038009000a00ac3e7818b098e10ac2fc82671d7a02cc01982d508c9001600480050002001c1338ebd001e0a5470c82ab002206f407f8095040a02040474011800e099c0048861009e001c00782670536002470c8125005e006c0008f9d10c20a541558ebd00c2155c234846d0bf2002c189801308ca01e41b580d90dd60812007c0070012074c0ed8005000217e41338ebd0f9e21840c781fd001e10140de86ff00220b4423684690625004623484a907860eb2007c00704ce002443081db009d00260038267000217e4004842b0bce003c14d81210022000c1478ebd00de0a22004c0070022099c0078e190536001400085f91d7a015c7ce87cf0052143c2348325001212a421f810904e100460038267001e0a541558005000217e405b8011085612648b085e7002a13d424b806503d2155c23684990016103403c8013a2e20b4a008c2671d7a005c02b400f800e000400785f91b2a004488387ce8023001c000800f1d7a17e472d82670b4e00243048017028613ec00a84610e79003e192800f0026181c72d8001000e099c75e8017002213ec197401789ea00a2008c0070f9e060c0ef8013001e0a4414e80010bf2099c75e846d08ae116c2f380f109ea0e8c00581cd0021004e007800700263f043e740139cb6000400382671d7a077c00984fb0b620394037832e8027001c75e8267000217e400780b703be0a4414e846d0f9e060c00985e1085e11641ce80290746011c005801181aa044c30087510d32075c00881ca8027001c00085f904ce003c2b68608801f001c17180010bf20a4c0f98000800b11ac000c0010932003c01c800f0002001c13380050f1204843e7818f002500160008499000e000408f800f000a09340c18ebd092a005c02c829d0556007c1538019046a0fbc00e85fd1a261d4434c81c3035608bc0cf8bd2803f) (ReplayFast.packedGroup 0 0x38ebd04ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28050 : (runProg 6 (evenMask 217) (s28050,get4 s28050 0) p28050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h64 h76 h84 h90 h92 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u92 (R u76 Z582 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z588 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z591 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z592 76) 92) 108)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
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
  have good : Claims4 f s28050 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4374,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1123 u94 94),(R (R Z5188 u84 84) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2069,Z5676,Z2069,Z2069⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6940 u80 80),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z289,Z4598,Z289,Z289⟩,⟨Z1447,Z5282,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z5780,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,(R (R Z7156 u52 52) u74 74),Z3472,Z3472⟩⟩,⟨⟨Z512,(R Z4960 u91 91),Z512,Z512⟩,⟨Z1750,(R Z5488 u91 91),Z1750,Z1750⟩,⟨(R u121 Z2550 121),(R (R Z6735 u68 68) u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,(R Z7453 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),(R Z5064 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6830 u68 68),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4086,(R Z7801 u52 52),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4422 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),Z5225,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),(R Z5705 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3327,Z7009,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1556,Z5303,Z1556,Z1556⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5809 u124 124),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3522,(R Z7210 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z644,(R Z4982 u96 96),Z644,Z644⟩,⟨Z1773,(R Z5513 u96 96),Z1773,Z1773⟩,⟨Z2632,(R (R Z6756 u68 68) u75 75),Z2632,Z2632⟩,⟨Z3763,(R Z7520 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z928,(R Z5107 u84 84),Z928,Z928⟩,⟨Z1957,(R (R Z5606 u96 96) u124 124),Z1957,Z1957⟩,⟨(R Z2850 u63 63),(R Z6858 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4486,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,(R Z5243 u96 96),Z1200,Z1200⟩,⟨(R u108 Z2164 108),(R Z5730 u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3378,(R Z7060 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z334,Z4699,Z334,Z334⟩,⟨(R u1 Z1666 1),(R (R Z5437 u91 91) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2433 127),Z5838,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3595,(R (R Z7285 u52 52) u75 75),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),Z5009,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨Z2659,(R (R Z6780 u68 68) u80 80),Z2659,Z2659⟩,⟨Z3837,(R Z7610 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z982,(R Z5134 u84 84),Z982,Z982⟩,⟨(R u7 Z1996 7),(R Z5626 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2910,(R (R Z6881 u52 52) u68 68),Z2910,Z2910⟩,Z4214⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4535,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1251 57),Z5261,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2226,Z5757,Z2226,Z2226⟩,⟨Z3428,(R Z7106 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),Z4923,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1713,(R Z5460 u91 91),Z1713,Z1713⟩,⟨(R u108 Z2485 108),(R Z5866 u124 124),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3645,(R Z7402 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R Z779 u12 12),Z5042,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,Z5556,Z1871,Z1871⟩,⟨Z2719,(R Z6803 u68 68),Z2719,Z2719⟩,⟨(R Z3903 u84 84),(R Z7703 u52 52),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z1070,(R Z5162 u84 84),Z1070,Z1070⟩,⟨Z2038,(R Z5647 u96 96),Z2038,Z2038⟩,⟨(R u121 Z2961 121),(R Z6900 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5210 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2075,Z5687,Z2075,Z2075⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6945 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z296,Z4610,Z296,Z296⟩,⟨(R (R Z1471 u30 30) u61 61),Z5288,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u110 Z2330 110),(R Z5786 u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3498,(R (R Z7165 u52 52) u74 74),Z3498,Z3498⟩⟩,⟨⟨Z519,Z4967,Z519,Z519⟩,⟨Z1757,(R Z5494 u91 91),Z1757,Z1757⟩,⟨(R u54 Z2566 54),(R (R Z6741 u68 68) u74 74),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3722,(R Z7463 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R Z888 u26 26),(R Z5069 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1928,(R Z5588 u96 96),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6834 u68 68),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4103,(R Z7810 u52 52),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4438 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),Z5229,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z5713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,(R Z7020 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),Z4662,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1579 u63 63),(R Z5308 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u110 Z2396 110),Z5817,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3528,(R Z7222 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z651,(R Z4986 u96 96),Z651,Z651⟩,⟨Z1788,(R (R Z5519 u96 96) u124 124),Z1788,Z1788⟩,⟨Z2640,(R (R Z6761 u68 68) u75 75),Z2640,Z2640⟩,⟨Z3786,Z7547,Z3786,Z3786⟩⟩,⟨⟨Z938,(R Z5112 u84 84),Z938,Z938⟩,⟨(R u110 Z1965 110),(R Z5612 u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2855,(R Z6863 u68 68),Z2855,Z2855⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1207,Z5248,Z1207,Z1207⟩,⟨Z2204,(R Z5736 u124 124),Z2204,Z2204⟩,⟨Z3386,(R (R Z7070 u74 74) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z338 7),(R Z4716 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1678 1),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u127 Z2441 127),Z5843,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3613,(R Z7298 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z5018,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5539,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2663,(R (R Z6785 u68 68) u80 80),Z2663,Z2663⟩,⟨Z3858,Z7615,Z3858,Z3858⟩⟩,⟨⟨Z1023,(R Z5141 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z5632 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z6886 u74 74) u80 80),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4229⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4540,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5265,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5764,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3445,(R Z7121 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z402 1),Z4927,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1720,(R Z5469 u91 91),Z1720,Z1720⟩,⟨(R u57 Z2512 57),(R Z6715 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,(R Z7415 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z811,Z5047,Z811,Z811⟩,⟨Z1895,Z5563,Z1895,Z1895⟩,⟨Z2735,(R Z6809 u68 68),Z2735,Z2735⟩,⟨Z3935,(R Z7710 u52 52),Z3935,Z3935⟩⟩,⟨⟨Z1075,(R Z5169 u84 84),Z1075,Z1075⟩,⟨Z2047,Z5655,Z2047,Z2047⟩,⟨Z3018,Z6919,Z3018,Z3018⟩,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4398,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R Z5215 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2079,Z5694,Z2079,Z2079⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6964,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4627,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨Z2339,Z5796,Z2339,Z2339⟩,⟨Z3505,(R Z7183 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z620,Z4973,Z620,Z620⟩,⟨Z1761,(R Z5499 u91 91),Z1761,Z1761⟩,⟨Z2596,(R (R (R Z6746 u52 52) u68 68) u74 74),Z2596,Z2596⟩,⟨Z3739,(R Z7469 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5096 u84 84) u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u54 Z1936 54),(R (R Z5596 u96 96) u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2825,(R Z6848 u68 68),Z2825,Z2825⟩,⟨(R Z4116 u124 124),Z7826,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4448 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R Z5235 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z5720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R (R Z7045 u74 74) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),Z4675,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1614,(R Z5420 u91 91),Z1614,Z1614⟩,⟨Z2405,Z5824,Z2405,Z2405⟩,⟨Z3547,(R (R Z7246 u52 52) u75 75),Z3547,Z3547⟩⟩,⟨⟨Z657,Z4991,Z657,Z657⟩,⟨Z1805,Z5525,Z1805,Z1805⟩,⟨Z2645,(R Z6766 u68 68),Z2645,Z2645⟩,⟨Z3821,Z7581,Z3821,Z3821⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5117 u84 84) u96 96),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5617 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),(R Z6868 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5252,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),(R Z5741 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3413,(R (R Z7077 u74 74) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4908 u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1695 65),(R Z5451 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,(R Z5850 u124 124),Z2449,Z2449⟩,⟨Z3617,Z7325,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1849 108),Z5546,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2695,(R (R Z6790 u68 68) u80 80),Z2695,Z2695⟩,⟨Z3862,(R Z7621 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z1049,(R Z5145 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R (R Z5636 u96 96) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z6890 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4237⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4566,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5270,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5770,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3451,(R Z7145 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z4931,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1729,(R Z5476 u91 91),Z1729,Z1729⟩,⟨Z2530,(R Z6723 u68 68),Z2530,Z2530⟩,⟨Z3665,(R Z7420 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z825 1),(R Z5052 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1905,Z5569,Z1905,Z1905⟩,⟨Z2764,(R Z6813 u68 68),Z2764,Z2764⟩,⟨Z3955,Z7717,Z3955,Z3955⟩⟩,⟨⟨(R u54 Z1080 54),(R Z5174 u84 84),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2053,Z5659,Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z6925,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4408,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),(R Z5219 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5699,Z2083,Z2083⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z312 7),(R Z4642 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5298,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5803,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3512,(R (R Z7195 u75 75) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z631,(R Z4977 u124 124),Z631,Z631⟩,⟨Z1765,(R (R Z5504 u91 91) u124 124),Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z6750 u68 68) u75 75),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3758,(R (R Z7481 u52 52) u80 80),Z3758,Z3758⟩⟩,⟨⟨Z919,(R (R Z5102 u84 84) u96 96),Z919,Z919⟩,⟨Z1951,(R Z5602 u96 96),Z1951,Z1951⟩,⟨Z2832,(R Z6853 u68 68),Z2832,Z2832⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4454 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z5239 u96 96),Z1193,Z1193⟩,⟨Z2145,Z5726,Z2145,Z2145⟩,⟨Z3359,(R (R (R Z7051 u52 52) u74 74) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z330 71),(R Z4686 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5429 u91 91) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2423,(R Z5830 u124 124),Z2423,Z2423⟩,⟨Z3578,(R (R Z7270 u52 52) u75 75),Z3578,Z3578⟩⟩,⟨⟨(R u110 Z687 110),(R Z5000 u124 124),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1816,(R Z5530 u124 124),Z1816,Z1816⟩,⟨Z2649,(R Z6773 u68 68),Z2649,Z2649⟩,⟨Z3829,Z7587,Z3829,Z3829⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5121 u84 84) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1990 7),(R Z5621 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R Z6873 u68 68),Z2878,Z2878⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4529,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5256 u124 124),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2217 108),Z5747,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3422,(R Z7099 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z364 71),(R Z4917 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1703 65),(R Z5456 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5857,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3633,Z7378,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R Z5034 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1856,Z5552,Z1856,Z1856⟩,⟨(R Z2715 u84 84),(R Z6795 u68 68),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3868,(R Z7671 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z1056,(R Z5154 u84 84),Z1056,Z1056⟩,⟨Z2030,(R (R Z5641 u96 96) u124 124),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6895 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z268,Z4578,Z268,Z268⟩,⟨Z1361,Z5274,Z1361,Z1361⟩,⟨Z2310,Z5775,Z2310,Z2310⟩,⟨Z3467,(R Z7151 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R Z462 u12 12),(R Z4935 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1739,(R Z5482 u91 91),Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R (R Z6729 u52 52) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7436 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5060 u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z5574,Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6821 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4062 u91 91),(R Z7732 u52 52),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨Z1103,(R Z5180 u84 84),Z1103,Z1103⟩,⟨Z2059,Z5668,Z2059,Z2059⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6935 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4357 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4377,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5190 u84 84) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2070,Z5681,Z2070,Z2070⟩,⟨(R u127 Z3254 127),(R Z6941 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z293,Z4599,Z293,Z293⟩,⟨Z1461,(R Z5283 u124 124),Z1461,Z1461⟩,⟨(R Z2321 u61 61),(R Z5781 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3473,(R Z7157 u74 74),Z3473,Z3473⟩⟩,⟨⟨(R Z514 u12 12),(R Z4962 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1752,(R Z5490 u91 91),Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R (R Z6737 u68 68) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z7454 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨Z1924,(R Z5582 u124 124),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6831 u68 68),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4094,Z7803,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4426 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1161 71),Z5226,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5708,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),Z4657,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1558,Z5304,Z1558,Z1558⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5811,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3524,(R Z7216 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z646,(R Z4983 u96 96),Z646,Z646⟩,⟨Z1779,(R Z5515 u96 96),Z1779,Z1779⟩,⟨Z2633,(R (R Z6757 u68 68) u75 75),Z2633,Z2633⟩,⟨Z3773,Z7532,Z3773,Z3773⟩⟩,⟨⟨Z930,(R Z5108 u84 84),Z930,Z930⟩,⟨(R u110 Z1959 110),(R Z5608 u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2851 u63 63),(R Z6860 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4490,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1203,(R Z5244 u96 96),Z1203,Z1203⟩,⟨(R u110 (R u108 Z2173 108) 110),Z5732,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨Z3382,(R Z7061 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R Z4702 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1672 1),(R (R Z5438 u91 91) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2435 127),Z5839,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3596,(R Z7293 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R Z5010 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨Z2660,(R (R Z6781 u68 68) u80 80),Z2660,Z2660⟩,⟨Z3840,Z7611,Z3840,Z3840⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5138 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z5628 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,(R (R Z6883 u52 52) u68 68),Z2911,Z2911⟩,Z4217⟩⟩,⟨⟨⟨Z194,Z4537,Z194,Z194⟩,⟨(R u57 Z1253 57),Z5262,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2232,Z5758,Z2232,Z2232⟩,⟨Z3430,(R Z7110 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z392 1),(R Z4924 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1714,(R Z5461 u91 91),Z1714,Z1714⟩,⟨(R u110 (R u108 Z2491 108) 110),(R Z5869 u124 124),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨Z3647,(R Z7404 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R Z780 u12 12),Z5043,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1879,(R Z5557 u124 124),Z1879,Z1879⟩,⟨(R u54 Z2722 54),(R (R Z6804 u52 52) u68 68),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z3915 u91 91),Z7705,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩,⟨⟨Z1072,(R (R Z5163 u84 84) u124 124),Z1072,Z1072⟩,⟨Z2041,(R (R Z5648 u96 96) u124 124),Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z6901 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4386,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1129,(R Z5211 u91 91),Z1129,Z1129⟩,⟨Z2076,Z5689,Z2076,Z2076⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6952,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z297,(R Z4614 u124 124),Z297,Z297⟩,⟨(R (R Z1472 u30 30) u61 61),Z5289,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z5790,Z2332,Z2332⟩,⟨Z3500,(R (R Z7170 u52 52) u74 74),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4968,Z599,Z599⟩,⟨Z1758,(R Z5495 u91 91),Z1758,Z1758⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6742 u68 68) u74 74),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3733,(R Z7465 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u90 Z895 90),(R Z5070 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u54 Z1930 54),(R Z5592 u96 96),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6836 u68 68),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4110,Z7811,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4442 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),Z5231,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5714,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,(R Z7029 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z322 71),Z4663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u127 Z1594 127),(R Z5310 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨Z3531,(R Z7240 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z652,(R Z4987 u96 96),Z652,Z652⟩,⟨Z1790,Z5521,Z1790,Z1790⟩,⟨Z2642,(R (R (R Z6762 u52 52) u68 68) u75 75),Z2642,Z2642⟩,⟨Z3789,Z7549,Z3789,Z3789⟩⟩,⟨⟨Z940,(R (R Z5113 u84 84) u124 124),Z940,Z940⟩,⟨(R u110 Z1968 110),(R Z5613 u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z2856 127),(R Z6864 u68 68),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,Z5249,Z1212,Z1212⟩,⟨Z2207,Z5738,Z2207,Z2207⟩,⟨Z3388,(R (R Z7073 u74 74) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R Z4722 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1689 65),(R Z5443 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),(R Z5845 u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3614,(R Z7299 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R Z5019 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1845,(R Z5540 u124 124),Z1845,Z1845⟩,⟨Z2664,(R (R Z6786 u68 68) u80 80),Z2664,Z2664⟩,⟨Z3859,(R Z7616 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z1032,(R Z5142 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z5633 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6887 u74 74),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4542,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5266 u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5765,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3446,(R (R Z7126 u52 52) u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z405 1),Z4928,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1723,(R Z5470 u91 91),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R (R Z6716 u68 68) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7416 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5564 u124 124),Z1897,Z1897⟩,⟨Z2757,(R Z6810 u68 68),Z2757,Z2757⟩,⟨Z3939,Z7711,Z3939,Z3939⟩⟩,⟨⟨Z1076,(R (R Z5170 u84 84) u124 124),Z1076,Z1076⟩,⟨Z2048,Z5656,Z2048,Z2048⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4345 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4402,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),(R Z5216 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2080,Z5695,Z2080,Z2080⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z305 7),Z4630,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨(R Z2347 u125 125),Z5798,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,(R (R Z7189 u75 75) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z621,Z4974,Z621,Z621⟩,⟨Z1762,(R Z5500 u91 91),Z1762,Z1762⟩,⟨Z2602,(R (R Z6747 u68 68) u74 74),Z2602,Z2602⟩,⟨Z3741,(R Z7471 u80 80),Z3741,Z3741⟩⟩,⟨⟨Z909,(R (R Z5098 u84 84) u91 91),Z909,Z909⟩,⟨Z1937,(R Z5598 u96 96),Z1937,Z1937⟩,⟨Z2826,(R Z6849 u68 68),Z2826,Z2826⟩,⟨(R Z4122 u84 84),(R Z7830 u52 52),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4450 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),(R Z5236 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5721,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R (R Z7046 u74 74) u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),Z4680,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5425 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2406,Z5825,Z2406,Z2406⟩,⟨Z3550,(R Z7265 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨Z1813,Z5526,Z1813,Z1813⟩,⟨Z2646,(R Z6768 u68 68),Z2646,Z2646⟩,⟨Z3823,Z7582,Z3823,Z3823⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5118 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5618 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2865 127),(R Z6869 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4518,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1231 u84 84),Z5253,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2212 u44 44),Z5743,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3415,(R Z7088 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z343 7),(R Z4910 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1698 65),(R (R Z5452 u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨Z3618,(R Z7351 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z728,Z5030,Z728,Z728⟩,⟨Z1850,Z5547,Z1850,Z1850⟩,⟨Z2698,(R (R (R Z6791 u52 52) u68 68) u80 80),Z2698,Z2698⟩,⟨Z3863,Z7636,Z3863,Z3863⟩⟩,⟨⟨Z1051,(R (R Z5146 u84 84) u124 124),Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z5638 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z6892 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4238⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5271,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5771,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3452,(R Z7146 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z447,Z4932,Z447,Z447⟩,⟨Z1730,(R Z5477 u91 91),Z1730,Z1730⟩,⟨(R u121 Z2535 121),(R Z6724 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z7421 u52 52) u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z827 1),(R Z5054 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1909,(R Z5570 u124 124),Z1909,Z1909⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6815 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3963,(R Z7721 u52 52),Z3963,Z3963⟩⟩,⟨⟨Z1088,(R Z5175 u84 84),Z1088,Z1088⟩,⟨Z2054,Z5660,Z2054,Z2054⟩,⟨(R u57 Z3033 57),(R Z6932 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4353 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4409,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R (R Z5220 u91 91) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5700 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z6984,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z314 7),(R Z4644 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5299,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5804,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3517,(R (R Z7197 u75 75) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z635,(R Z4979 u96 96),Z635,Z635⟩,⟨Z1767,(R (R Z5506 u91 91) u124 124),Z1767,Z1767⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z6751 u68 68) u75 75),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3759,Z7494,Z3759,Z3759⟩⟩,⟨⟨Z922,(R Z5104 u84 84),Z922,Z922⟩,⟨(R u110 Z1952 110),(R Z5603 u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2847 u63 63),(R (R Z6854 u52 52) u68 68),(R Z2847 u63 63),(R Z2847 u63 63)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4455 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,(R Z5240 u96 96),Z1195,Z1195⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5727,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3372,(R Z7055 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),Z4694,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5432 u91 91) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2424 u63 63),Z5832,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3579,(R Z7273 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5006,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1817,Z5532,Z1817,Z1817⟩,⟨Z2651,(R Z6774 u68 68),Z2651,Z2651⟩,⟨Z3830,Z7605,Z3830,Z3830⟩⟩,⟨⟨Z971,(R (R Z5123 u84 84) u96 96),Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z5622 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,(R Z6875 u68 68),Z2888,Z2888⟩,Z4206⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4530,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u108 Z2220 108),(R Z5748 u124 124),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3424,(R Z7100 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z370 71),(R Z4918 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1704 65),(R Z5457 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5858 u124 124),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3635,(R Z7398 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z768,Z5037,Z768,Z768⟩,⟨(R u108 Z1858 108),Z5553,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6799 u68 68),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3875,Z7672,Z3875,Z3875⟩⟩,⟨⟨Z1058,(R (R Z5155 u84 84) u124 124),Z1058,Z1058⟩,⟨Z2032,(R Z5643 u96 96),Z2032,Z2032⟩,⟨(R u121 Z2955 121),(R Z6896 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4318 u91 91) u96 96)⟩⟩,⟨⟨⟨Z269,(R Z4582 u124 124),Z269,Z269⟩,⟨(R Z1363 u28 28),Z5278,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5776,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,(R Z7152 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4952 u91 91),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1741,(R Z5484 u91 91),Z1741,Z1741⟩,⟨(R u121 Z2544 121),(R (R (R Z6731 u68 68) u74 74) u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3691,(R Z7437 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),(R Z5061 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,(R Z5575 u124 124),Z1920,Z1920⟩,⟨(R Z2771 u125 125),(R Z6822 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4066,Z7769,Z4066,Z4066⟩⟩,⟨⟨Z1105,(R (R Z5181 u84 84) u124 124),Z1105,Z1105⟩,⟨Z2062,Z5669,Z2062,Z2062⟩,⟨(R u121 Z3058 121),(R Z6937 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4359 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4378,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5208 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2072,Z5683,Z2072,Z2072⟩,⟨(R u127 Z3255 127),(R Z6943 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z294,Z4602,Z294,Z294⟩,⟨(R (R Z1469 u30 30) u61 61),Z5286,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u110 Z2323 110),Z5783,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3489,(R Z7158 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z515 u12 12),(R Z4963 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1754,(R Z5491 u91 91),Z1754,Z1754⟩,⟨Z2556,(R (R Z6739 u68 68) u74 74),Z2556,Z2556⟩,⟨Z3713,(R (R Z7459 u52 52) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z885 u26 26),(R Z5066 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1925,(R Z5584 u124 124),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6832 u68 68),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4098,(R Z7806 u52 52),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4430 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1163 71),Z5227,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z5711,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,(R Z7014 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),Z4658,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1559,(R Z5305 u124 124),Z1559,Z1559⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5812 u124 124),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3525,(R Z7219 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z647,(R Z4984 u96 96),Z647,Z647⟩,⟨Z1782,(R Z5517 u96 96),Z1782,Z1782⟩,⟨(R Z2635 u52 52),(R (R Z6758 u68 68) u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3776,Z7539,Z3776,Z3776⟩⟩,⟨⟨Z932,(R Z5109 u84 84),Z932,Z932⟩,⟨(R u110 Z1961 110),(R Z5609 u96 96),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2852,(R (R Z6861 u52 52) u68 68),Z2852,Z2852⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R (R Z5245 u96 96) u124 124),Z1205,Z1205⟩,⟨Z2189,Z5734,Z2189,Z2189⟩,⟨Z3384,(R Z7063 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R Z4703 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1674 1),(R (R Z5439 u91 91) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2437 127),Z5840,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3610,(R Z7294 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,Z5537,Z1831,Z1831⟩,⟨Z2661,(R (R Z6782 u68 68) u80 80),Z2661,Z2661⟩,⟨Z3841,Z7612,Z3841,Z3841⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5139 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z5629 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2914,(R (R Z6884 u74 74) u75 75),Z2914,Z2914⟩,Z4221⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4538,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),Z5263,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2241 u75 75),(R Z5759 u124 124),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3441,(R Z7111 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z395 1),Z4925,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1715,(R (R Z5462 u91 91) u124 124),Z1715,Z1715⟩,⟨Z2507,(R (R Z6713 u68 68) u74 74),Z2507,Z2507⟩,⟨Z3649,(R Z7406 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z783 u12 12),Z5044,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1893,Z5560,Z1893,Z1893⟩,⟨(R u54 Z2725 54),(R Z6806 u68 68),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨(R Z3923 u96 96),Z7706,(R Z3923 u96 96),(R Z3923 u96 96)⟩⟩,⟨⟨Z1073,(R Z5165 u84 84),Z1073,Z1073⟩,⟨Z2042,(R (R Z5650 u96 96) u124 124),Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R Z6909 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4390,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z5212 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2077,Z5690,Z2077,Z2077⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6954,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z298,Z4625,Z298,Z298⟩,⟨Z1484,(R Z5290 u124 124),Z1484,Z1484⟩,⟨Z2334,Z5793,Z2334,Z2334⟩,⟨Z3501,(R (R Z7173 u75 75) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z605,Z4970,Z605,Z605⟩,⟨Z1759,(R Z5496 u91 91),Z1759,Z1759⟩,⟨Z2589,(R (R Z6743 u68 68) u74 74),Z2589,Z2589⟩,⟨Z3735,(R (R Z7466 u52 52) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5071 u84 84) u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,(R Z5594 u96 96),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6837 u52 52) u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4111,(R Z7817 u52 52),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4446 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),Z5232,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5715 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R (R Z7037 u74 74) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z324 71),(R Z4666 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1595 127),(R (R Z5418 u91 91) u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2402,(R Z5821 u124 124),Z2402,Z2402⟩,⟨Z3545,(R Z7241 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z653,(R Z4988 u96 96),Z653,Z653⟩,⟨Z1791,Z5522,Z1791,Z1791⟩,⟨Z2643,(R (R Z6763 u68 68) u75 75),Z2643,Z2643⟩,⟨Z3818,(R Z7550 u52 52),Z3818,Z3818⟩⟩,⟨⟨Z943,(R (R Z5115 u84 84) u96 96),Z943,Z943⟩,⟨(R Z1973 u118 118),(R Z5614 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 Z2859 127),(R Z6866 u68 68),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨Z88,Z4502,Z88,Z88⟩,⟨Z1224,Z5250,Z1224,Z1224⟩,⟨Z2208,Z5739,Z2208,Z2208⟩,⟨Z3390,(R (R Z7074 u74 74) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z340 7),(R Z4904 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1692 65),(R Z5448 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2444 127),Z5847,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3615,(R Z7300 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),Z5023,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 Z1846 108),Z5542,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2665,(R (R Z6787 u68 68) u80 80),Z2665,Z2665⟩,⟨Z3860,Z7618,Z3860,Z3860⟩⟩,⟨⟨Z1044,(R Z5143 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R Z5634 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6888 u74 74),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4234⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4546 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z5268,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5766 u124 124),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3447,(R Z7138 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z430 65),Z4929,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,(R (R Z5471 u91 91) u124 124),Z1724,Z1724⟩,⟨(R u57 Z2521 57),(R Z6718 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,(R Z7417 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R Z5049 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,Z5566,Z1900,Z1900⟩,⟨Z2758,(R Z6811 u68 68),Z2758,Z2758⟩,⟨Z3943,Z7713,Z3943,Z3943⟩⟩,⟨⟨Z1077,(R Z5172 u84 84),Z1077,Z1077⟩,⟨Z2049,Z5657,Z2049,Z2049⟩,⟨(R u57 Z3021 57),Z6923,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R Z5217 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2081,(R Z5696 u124 124),Z2081,Z2081⟩,⟨Z3318,Z6966,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),Z4631,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5295,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5800 u124 124),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3509,(R (R Z7191 u75 75) u80 80),Z3509,Z3509⟩⟩,⟨⟨Z625,Z4975,Z625,Z625⟩,⟨Z1763,(R (R Z5501 u91 91) u124 124),Z1763,Z1763⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z6748 u68 68) u75 75),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3756,(R (R Z7472 u52 52) u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5099 u84 84) u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u54 Z1940 54),(R Z5599 u96 96),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2828,(R Z6850 u68 68),Z2828,Z2828⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4451 u96 96),Z35,Z35⟩,⟨Z1182,(R Z5237 u96 96),Z1182,Z1182⟩,⟨Z2131,Z5722,Z2131,Z2131⟩,⟨Z3355,(R (R Z7048 u74 74) u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z328 71),Z4681,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5427 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2408,(R Z5826 u124 124),Z2408,Z2408⟩,⟨Z3572,(R Z7266 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4998,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1814,Z5528,Z1814,Z1814⟩,⟨Z2647,(R Z6771 u68 68),Z2647,Z2647⟩,⟨Z3824,Z7585,Z3824,Z3824⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5119 u84 84) u96 96),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1986 7),(R Z5619 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2866 127),(R Z6871 u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4193 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1232 u96 96),Z5254,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2213 u44 44),Z5744,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3417,(R Z7090 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z344 7),(R Z4913 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1700 65),(R Z5454 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z5854,Z2463,Z2463⟩,⟨Z3619,Z7370,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),Z5031,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1852 108),Z5548,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2704,(R (R Z6792 u68 68) u80 80),Z2704,Z2704⟩,⟨Z3864,(R Z7665 u52 52),Z3864,Z3864⟩⟩,⟨⟨Z1053,(R Z5151 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z5639 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z6893 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4242⟩⟩,⟨⟨⟨Z247,Z4571,Z247,Z247⟩,⟨Z1355,Z5272,Z1355,Z1355⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z5772 u124 124),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3456,(R Z7147 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z458,Z4933,Z458,Z458⟩,⟨Z1732,(R Z5478 u91 91),Z1732,Z1732⟩,⟨(R u121 Z2538 121),(R Z6725 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,(R Z7427 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5058 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,Z5572,Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6816 u52 52) u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z3967 u124 124),Z7724,(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩,⟨⟨(R u54 Z1092 54),(R (R Z5176 u84 84) u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2055,(R Z5661 u124 124),Z2055,Z2055⟩,⟨(R u57 Z3034 57),(R Z6933 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4355 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R Z5222 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5702,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z315 7),Z4650,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z5805 u124 124),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3519,(R (R Z7199 u75 75) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z637,(R Z4980 u96 96),Z637,Z637⟩,⟨Z1768,(R Z5509 u96 96),Z1768,Z1768⟩,⟨Z2613,(R (R Z6753 u68 68) u75 75),Z2613,Z2613⟩,⟨Z3760,(R Z7499 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z924,(R Z5105 u84 84),Z924,Z924⟩,⟨Z1954,(R Z5604 u96 96),Z1954,Z1954⟩,⟨Z2848,(R Z6856 u68 68),Z2848,Z2848⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4458 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5241 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5728,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3373,(R Z7056 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),Z4695,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1659,(R (R Z5434 u91 91) u96 96),Z1659,Z1659⟩,⟨(R Z2426 u63 63),(R Z5833 u124 124),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3589,(R (R Z7276 u52 52) u75 75),Z3589,Z3589⟩⟩,⟨⟨Z705,Z5007,Z705,Z705⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨Z2655,(R (R Z6777 u52 52) u68 68),Z2655,Z2655⟩,⟨Z3833,Z7606,Z3833,Z3833⟩⟩,⟨⟨Z973,(R (R Z5124 u84 84) u96 96),Z973,Z973⟩,⟨(R u7 Z1993 7),(R (R Z5623 u96 96) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u54 Z2894 54),(R (R Z6876 u52 52) u68 68),(R u54 Z2894 54),(R u54 Z2894 54)⟩,Z4209⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4531,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1248 57),Z5259,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2221 108),(R Z5750 u124 124),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3425,(R Z7102 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4919 u84 84) u124 124),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1706,(R Z5458 u91 91),Z1706,Z1706⟩,⟨(R u110 (R u108 Z2481 108) 110),(R Z5860 u124 124),(R u110 (R u108 Z2481 108) 110),(R u110 (R u108 Z2481 108) 110)⟩,⟨Z3642,(R Z7399 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z774,Z5038,Z774,Z774⟩,⟨(R u108 Z1861 108),Z5554,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2717 u84 84) u124 124),(R Z6800 u68 68),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,⟨Z3881,(R Z7687 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z1064,(R Z5158 u84 84),Z1064,Z1064⟩,⟨Z2035,(R Z5644 u96 96),Z2035,Z2035⟩,⟨(R u121 Z2956 121),(R Z6898 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨Z270,Z4594,Z270,Z270⟩,⟨(R Z1364 u28 28),Z5279,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5777 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,(R Z7153 u74 74),Z3470,Z3470⟩⟩,⟨⟨Z506,(R Z4955 u91 91),Z506,Z506⟩,⟨Z1744,(R Z5485 u91 91),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R (R Z6732 u68 68) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7441 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),(R Z5062 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,Z5578,Z1921,Z1921⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6823 u68 68),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4078,Z7777,Z4078,Z4078⟩⟩,⟨⟨Z1108,(R (R Z5185 u84 84) u124 124),Z1108,Z1108⟩,⟨Z2064,(R Z5670 u124 124),Z2064,Z2064⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6938 u80 80),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4362 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4379,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5209 u91 91) u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2073,Z5684,Z2073,Z2073⟩,⟨(R u127 Z3257 127),(R (R Z6944 u52 52) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z295,Z4603,Z295,Z295⟩,⟨(R (R Z1470 u30 30) u61 61),Z5287,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u110 Z2325 110),(R Z5784 u124 124),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3491,(R Z7164 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4964 u91 91) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1755,(R (R Z5492 u91 91) u124 124),Z1755,Z1755⟩,⟨Z2560,(R (R Z6740 u68 68) u74 74),Z2560,Z2560⟩,⟨Z3716,(R Z7461 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z887,(R Z5067 u84 84),Z887,Z887⟩,⟨(R u54 Z1927 54),(R Z5587 u96 96),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6833 u68 68),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4102,Z7809,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4434 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1165 71),Z5228,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5712,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3335,Z7017,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),Z4659,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1574,Z5307,Z1574,Z1574⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5814 u124 124),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3527,(R Z7220 u75 75),Z3527,Z3527⟩⟩,⟨⟨Z649,(R Z4985 u96 96),Z649,Z649⟩,⟨Z1787,(R Z5518 u96 96),Z1787,Z1787⟩,⟨(R Z2637 u52 52),(R (R Z6759 u68 68) u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3784,Z7546,Z3784,Z3784⟩⟩,⟨⟨Z935,(R Z5111 u84 84),Z935,Z935⟩,⟨Z1963,(R Z5611 u96 96),Z1963,Z1963⟩,⟨(R u127 Z2853 127),(R Z6862 u68 68),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1206,Z5247,Z1206,Z1206⟩,⟨Z2202,Z5735,Z2202,Z2202⟩,⟨Z3385,(R (R Z7069 u74 74) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R Z4714 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1675 1),(R (R Z5440 u91 91) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2439 127),(R Z5841 u124 124),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3611,(R Z7295 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5538,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2662,(R (R Z6784 u68 68) u80 80),Z2662,Z2662⟩,⟨Z3854,Z7613,Z3854,Z3854⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5140 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R (R Z5630 u96 96) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2923,(R Z6885 u74 74),Z2923,Z2923⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4539,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5264,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2270 108),Z5762,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3443,(R Z7120 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),Z4926,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1717,(R Z5467 u91 91),Z1717,Z1717⟩,⟨(R u57 Z2509 57),(R (R Z6714 u68 68) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7412 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z784 u12 12),(R Z5045 u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1894,Z5562,Z1894,Z1894⟩,⟨(R u54 Z2726 54),(R Z6807 u68 68),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3931,Z7707,Z3931,Z3931⟩⟩,⟨⟨Z1074,(R Z5166 u84 84),Z1074,Z1074⟩,⟨Z2044,Z5653,Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6912 u75 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4338 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4394,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z5214 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2078,Z5693,Z2078,Z2078⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6963,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4626,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨Z2336,(R Z5794 u124 124),Z2336,Z2336⟩,⟨Z3503,(R Z7180 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z609,Z4971,Z609,Z609⟩,⟨Z1760,(R (R Z5497 u91 91) u124 124),Z1760,Z1760⟩,⟨Z2590,(R (R Z6745 u68 68) u74 74),Z2590,Z2590⟩,⟨Z3737,(R Z7467 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5091 u84 84) u91 91),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u54 Z1934 54),(R Z5595 u96 96),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6838 u68 68),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4114 u124 124),(R Z7825 u52 52),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4447 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),(R Z5233 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5719,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R (R Z7042 u74 74) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),Z4674,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5419 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2403,Z5823,Z2403,Z2403⟩,⟨Z3546,(R Z7243 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z654,(R (R Z4989 u96 96) u124 124),Z654,Z654⟩,⟨Z1799,Z5524,Z1799,Z1799⟩,⟨Z2644,(R (R Z6764 u68 68) u80 80),Z2644,Z2644⟩,⟨Z3820,Z7580,Z3820,Z3820⟩⟩,⟨⟨Z956,(R (R Z5116 u84 84) u96 96),Z956,Z956⟩,⟨Z1977,(R (R Z5615 u96 96) u124 124),Z1977,Z1977⟩,⟨(R u127 Z2860 127),(R (R Z6867 u52 52) u68 68),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4506 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5251,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2209,Z5740,Z2209,Z2209⟩,⟨Z3412,(R (R Z7075 u74 74) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z341 7),(R Z4907 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1694 65),(R Z5450 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2446 127),(R Z5848 u124 124),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3616,(R (R Z7305 u52 52) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),Z5025,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1847,Z5545,Z1847,Z1847⟩,⟨Z2693,(R (R Z6788 u68 68) u80 80),Z2693,Z2693⟩,⟨Z3861,Z7620,Z3861,Z3861⟩⟩,⟨⟨Z1046,(R Z5144 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5635 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6889 u74 74),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z5269,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5768,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3449,(R (R Z7143 u52 52) u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z431 65),Z4930,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1726,(R Z5475 u91 91),Z1726,Z1726⟩,⟨(R u57 Z2522 57),(R Z6720 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,(R Z7418 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),Z5051,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z5568,Z1903,Z1903⟩,⟨Z2761,(R Z6812 u68 68),Z2761,Z2761⟩,⟨Z3947,(R Z7716 u52 52),Z3947,Z3947⟩⟩,⟨⟨Z1079,(R Z5173 u84 84),Z1079,Z1079⟩,⟨Z2052,Z5658,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z6924,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4405,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1143 7),(R Z5218 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2082,Z5698,Z2082,Z2082⟩,⟨Z3319,(R Z6969 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z309 7),Z4638,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5296 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5802,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3510,(R (R Z7194 u75 75) u80 80),Z3510,Z3510⟩⟩,⟨⟨Z628,Z4976,Z628,Z628⟩,⟨Z1764,(R Z5503 u91 91),Z1764,Z1764⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R (R Z6749 u68 68) u75 75) u80 80),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3757,(R Z7474 u80 80),Z3757,Z3757⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5100 u84 84) u91 91) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u54 Z1943 54),(R Z5600 u96 96),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2831,(R Z6851 u68 68),Z2831,Z2831⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4453 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,(R Z5238 u96 96),Z1187,Z1187⟩,⟨Z2136,(R Z5723 u124 124),Z2136,Z2136⟩,⟨Z3357,(R (R Z7050 u74 74) u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z329 71),Z4682,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5428 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2412,Z5829,Z2412,Z2412⟩,⟨Z3574,(R Z7267 u75 75),Z3574,Z3574⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4999,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨Z2648,(R Z6772 u68 68),Z2648,Z2648⟩,⟨Z3825,(R Z7586 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5120 u84 84) u96 96),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1987 7),(R Z5620 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2874,(R (R Z6872 u52 52) u68 68),Z2874,Z2874⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4526,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5255,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2216 108),(R Z5745 u124 124),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3420,(R Z7096 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z363 71),(R Z4915 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1701 65),(R Z5455 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5855 u124 124),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3620,Z7372,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),Z5032,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1855 108),(R Z5549 u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z6793 u68 68),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,⟨Z3866,Z7668,Z3866,Z3866⟩⟩,⟨⟨Z1054,(R Z5153 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z5640 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z6894 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z267,Z4574,Z267,Z267⟩,⟨Z1358,Z5273,Z1358,Z1358⟩,⟨Z2295,Z5774,Z2295,Z2295⟩,⟨Z3458,(R (R Z7150 u52 52) u74 74),Z3458,Z3458⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4934,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1735,(R (R Z5479 u91 91) u124 124),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6726 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R (R Z7432 u52 52) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R Z5059 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5573,Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6818 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4050 u84 84),(R Z7730 u52 52),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R Z1097 u30 30),(R Z5179 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2057,Z5666,Z2057,Z2057⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6934 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),Z5224,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z5703 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z6990 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1554,(R Z5301 u124 124),Z1554,Z1554⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5808,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3521,(R Z7208 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z641,(R Z4981 u96 96),Z641,Z641⟩,⟨Z1770,(R Z5510 u96 96),Z1770,Z1770⟩,⟨Z2629,(R (R Z6755 u68 68) u75 75),Z2629,Z2629⟩,⟨Z3762,Z7515,Z3762,Z3762⟩⟩,⟨⟨Z926,(R Z5106 u84 84),Z926,Z926⟩,⟨(R u110 Z1955 110),(R Z5605 u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2849 u63 63),(R Z6857 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4462 u96 96) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1199,(R Z5242 u96 96),Z1199,Z1199⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5729,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R Z7059 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z333 71),Z4698,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1663 1),(R (R Z5435 u91 91) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u63 63),(R Z5835 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3591,(R Z7278 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),Z5008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z5534,Z1819,Z1819⟩,⟨Z2658,(R (R Z6779 u68 68) u80 80),Z2658,Z2658⟩,⟨Z3835,Z7607,Z3835,Z3835⟩⟩,⟨⟨Z976,(R (R (R Z5125 u84 84) u96 96) u124 124),Z976,Z976⟩,⟨(R u7 Z1995 7),(R Z5625 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6877 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4210⟩⟩,⟨⟨⟨Z164,Z4532,Z164,Z164⟩,⟨(R u57 Z1250 57),Z5260,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2223 108),Z5755,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3427,(R (R Z7105 u52 52) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z387,(R Z4922 u91 91),Z387,Z387⟩,⟨Z1712,(R Z5459 u91 91),Z1712,Z1712⟩,⟨(R u110 Z2482 110),(R Z5864 u124 124),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3644,(R Z7400 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z778,(R Z5040 u124 124),Z778,Z778⟩,⟨(R Z1867 u68 68),Z5555,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z6801 u68 68),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨Z3899,Z7698,Z3899,Z3899⟩⟩,⟨⟨Z1067,(R Z5159 u84 84),Z1067,Z1067⟩,⟨Z2036,(R (R Z5645 u96 96) u124 124),Z2036,Z2036⟩,⟨(R u121 Z2957 121),(R (R Z6899 u52 52) u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4325 u91 91)⟩⟩,⟨⟨⟨Z287,Z4597,Z287,Z287⟩,⟨(R Z1365 u28 28),Z5281,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5779,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,(R Z7155 u74 74),Z3471,Z3471⟩⟩,⟨⟨Z509,(R Z4958 u91 91),Z509,Z509⟩,⟨Z1746,(R (R Z5486 u91 91) u124 124),Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R (R (R Z6733 u68 68) u74 74) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R (R Z7442 u52 52) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),(R Z5063 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,(R Z5579 u124 124),Z1922,Z1922⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6824 u68 68),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4082,Z7800,Z4082,Z4082⟩⟩,⟨⟨Z1114,(R Z5187 u84 84),Z1114,Z1114⟩,⟨Z2068,Z5674,Z2068,Z2068⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6939 u80 80),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4364 u91 91) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28050 ok28050)
