import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s30338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10200743947) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 589868) (lf 6644097059) (lf 6644097059)) (node (lf 99135754527527676485861384) (lf 7453160222693544607756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144046262788374734) (lf 7674638258362913259556) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1138699) (lf 136348502523962) (lf 1138699) (lf 1138699)) (node (lf 792726454291169416) (lf 1144034160575987784) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192781) (lf 7674521155976508391444) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 8560181056392919564330) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 83567715778584) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 936857582399258694) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120901705) (lf 7231817313704694988822) (lf 8120901705) (lf 8120901705)) (node (lf 3244337) (lf 1044953867785846872) (lf 3244337) (lf 3244337))) (node (node (lf 88520954912905) (lf 360476) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450145) (lf 747672311242735624) (lf 1450145) (lf 1450145)) (node (lf 7449944135) (lf 738675007592628250) (lf 7449944135) (lf 7449944135)) (lf 3514795))) (node (node (node (lf 1335435) (lf 119856096296988) (lf 1335435) (lf 1335435)) (node (lf 10773096719422698307588) (lf 1116992771199549494) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478226456714) (lf 7305631306099873546252) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192074449) (lf 7969930278730879074340) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000833945388945089052676) (lf 1008918476045942860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128654538793098) (lf 131955086458956) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080978823360118928) (lf 6272613642368306118676) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178765) (lf 7969903263730184568880) (lf 3178765) (lf 3178765))) (node (node (lf 1946361877) (lf 819738699897421848) (lf 1946361877) (lf 1946361877)) (node (lf 3691307031) (lf 6493920521460625080328) (lf 3691307031) (lf 3691307031)) (node (lf 136354006204568) (lf 7969741119849947774998) (lf 136354006204568) (lf 136354006204568)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 15033171996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 7969849198544423469064) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 7969903251635556663322) (lf 66528037642313) (lf 66528037642313)) (lf 3473779))) (node (node (node (lf 10000343173) (lf 1116985075625295912) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 123157516910646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114362968260804) (lf 7305676342096147333132) (lf 114362968260804) (lf 114362968260804)) (node (lf 1859795) (lf 855775194974240806) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1008926172627337306) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 8855446081551400173658) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 7453232284685629177876) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 8560199081786545356862) (lf 3277079) (lf 3277079))) (node (node (lf 3691175955) (lf 8265060162915189489688) (lf 3691175955) (lf 3691175955)) (node (lf 450585) (lf 7969669054559328321544) (lf 450585) (lf 450585)) (node (lf 69825498701915) (lf 7453367393773962166294) (lf 69825498701915) (lf 69825498701915)) (lf 3342667)) (node (node (lf 2214846487) (lf 9150404808059149271080) (lf 2214846487) (lf 2214846487)) (node (lf 5302198343) (lf 909801897828368392) (lf 5302198343) (lf 5302198343)) (node (lf 109412288176132714901618730) (lf 7453232291282698944544) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473789))) (node (node (node (lf 1630343) (lf 1008906381149601846) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 15704342586) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465414) (lf 7969885229540465754124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007723) (lf 7969930279830390702118) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 1144037459715145824) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (node (lf 6376071191) (lf 7453376399873705295892) (lf 6376071191) (lf 6376071191)) (node (lf 3293473) (lf 7674755370644922777670) (lf 3293473) (lf 3293473))) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 6125057697579801018376) (lf 1564735) (lf 1564735)) (node (lf 12986944728738332016672) (lf 8560226081394077073430) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359063)) (node (node (lf 53328528777241) (lf 9150593959243499175976) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 7010429357724455305228) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211051) (lf 8781559994178788212768) (lf 7584211051) (lf 7584211051)) (lf 83571943768088)))) (node (node (node (node (lf 286731) (lf 1116976279532273688) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 14227767340) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 6125012663782550487052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712696787118) (lf 7453340379872779288612) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 614411) (lf 112159514787912) (lf 614411) (lf 614411)) (node (lf 1044931881915957384) (lf 15704342600) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 101553901283135817486237712) (lf 6051225691885624573972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3252619) (lf 8560199070791429079082) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 6715371531134182948888) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 5903588682303826657288) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 6051252714582900473878) (lf 66526426865737) (lf 66526426865737)) (lf 3522869)) (node (node (lf 720660063086346376) (lf 954863182198259740) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033730115) (lf 7453250292487068925960) (lf 5033730115) (lf 5033730115)) (node (lf 7449665575) (lf 7010528444612839030810) (lf 7449665575) (lf 7449665575)) (lf 3228009))) (node (node (node (lf 1597603) (lf 128652189450268) (lf 1597603) (lf 1597603)) (node (lf 92370051022980) (lf 1008906378532159542) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535388921925) (lf 6272631652368769122316) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124957392) (lf 8560262117887677497380) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 918813498284261508) (lf 13691347020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416811) (lf 119860995244116) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 7305631310497920057364) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 936845485825196080) (lf 3293453) (lf 3293453))) (node (node (lf 5704425477) (lf 100065759117336) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841239) (lf 7674512142180183867400) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 7010528442413815775254) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 119857371897994) (lf 17046683676) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289283) (lf 7674728314962298044424) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644964585) (lf 936833391197290522) (lf 16644964585) (lf 16644964585)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 119856096297004) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968211596) (lf 7231916387398939181068) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114800375) (lf 7453367402570055188518) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433735) (lf 1053962168901124186) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 7453250299084138692628) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 7674737355146901635140) (lf 3244315) (lf 3244315))) (node (node (lf 100615985504407) (lf 8855392002071987912728) (lf 100615985504407) (lf 100615985504407)) (node (lf 991257) (lf 5903651732698609958920) (lf 991257) (lf 991257)) (node (lf 6510338079) (lf 8560172038198548529174) (lf 6510338079) (lf 6510338079)) (lf 3408207)) (node (node (lf 4228112411) (lf 1144006672785031208) (lf 4228112411) (lf 4228112411)) (node (lf 5302181955) (lf 8781587002582412951560) (lf 5302181955) (lf 5302181955)) (node (lf 130857656139978) (lf 7305703374689027883040) (lf 130857656139978) (lf 130857656139978)) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 12214951990) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 1144042956669141050) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 7969903243938975268876) (lf 13893198023) (lf 13893198023)) (node (lf 25502367852) (lf 1071947978162028582) (lf 25502367852) (lf 25502367852))) (node (node (lf 9731940489) (lf 16107044871) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672361) (lf 909801899774525448) (lf 62125695672361) (lf 62125695672361)) (node (lf 1540282755513466950) (lf 8560181044298291658772) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3227943) (lf 8560226107782356140102) (lf 3227943) (lf 3227943))) (node (node (lf 2214797333) (lf 92361929850908) (lf 2214797333) (lf 2214797333)) (node (lf 11732696719070832476190) (lf 7305649318299359805448) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101264032) (lf 1044917583902130198) (lf 15101264032) (lf 15101264032)) (lf 3359067)) (node (node (lf 10625756950164884619280) (lf 136350717116456) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259986953) (lf 7674512144379207122956) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 7305658340891777351716) (lf 69826572574799) (lf 69826572574799)) (lf 83571943882776)))) (node (node (node (node (lf 1138821) (lf 100064618266652) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 16643981356) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 7305604284502109274124) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 7674728330355460833316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 123151745351691) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 1080992560946430024) (lf 32438613270563) (lf 32438613270563)) (node (lf 132505178595533) (lf 7305604288900155785236) (lf 132505178595533) (lf 132505178595533)) (node (lf 3482023) (lf 8781505959779352690736) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (node (lf 417813) (lf 7231754255613330292744) (lf 417813) (lf 417813)) (node (lf 53332287234073) (lf 720658410059857942) (lf 53332287234073) (lf 53332287234073)) (lf 3227961)) (node (node (lf 972865490711117960) (lf 475164) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624713411) (lf 7453277314084833198088) (lf 13624713411) (lf 13624713411)) (node (lf 1612349146718060582) (lf 855768597904474138) (lf 1612349146718060582) (lf 1612349146718060582)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 819747500218302504) (lf 1409359877) (lf 1409359877)) (node (lf 3691323431) (lf 7822338321638029361206) (lf 3691323431) (lf 3691323431)) (node (lf 44535388872717) (lf 7674584201973245181964) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506722107568) (lf 7305676356389798494246) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 385041) (lf 981901276328181844) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 128657088397396) (lf 26941055082509) (lf 26941055082509)) (node (lf 745555) (lf 8560009907512451268628) (lf 745555) (lf 745555)) (node (lf 3260687) (lf 7969876249829001691198) (lf 3260687) (lf 3260687))) (node (node (lf 83572884127876) (lf 10201022488) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505322647) (lf 5682272789415183171592) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 792716004097916950) (lf 120410684874907) (lf 120410684874907)) (lf 3178821)) (node (node (lf 18143888236557) (lf 11274649640) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163408068740) (lf 8781532959386884407304) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355549880488) (lf 6125057710773940551712) (lf 136355549880488) (lf 136355549880488)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 128652189450284) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 9372026953419035902006) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 8560081960708442816524) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7674737338654227218470) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 1144034161180262490) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 7969786154746709934100) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440925) (lf 8781541999571487998020) (lf 3440925) (lf 3440925))) (node (node (lf 819742003801809030) (lf 119856968712216) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34638576115739) (lf 6051252706886319079432) (lf 34638576115739) (lf 34638576115739)) (node (lf 105785658228184424664121374) (lf 7969885235038023893014) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293521)) (node (node (lf 6375858207) (lf 1116985074618269736) (lf 6375858207) (lf 6375858207)) (node (lf 13356253318) (lf 1071931485487611912) (lf 13356253318) (lf 13356253318)) (node (lf 1071985919098699946) (lf 7305793446681575456800) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 1144014369970962486) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 1080976068271767624) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 936825694615896076) (lf 44535523156041) (lf 44535523156041)) (node (lf 1720444884832075838) (lf 7453340383171314171946) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805715081) (lf 16643981323) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795094032) (lf 891794098334777364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 936830092662407188) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 8781623065464292442182) (lf 3162411) (lf 3162411))) (node (node (lf 5972959257) (lf 918826688060915740) (lf 5972959257) (lf 5972959257)) (node (lf 12819292319) (lf 738665111987978248) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 7010483408616565243930) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 10805780625) (lf 9372062974519473537064) (lf 10805780625) (lf 10805780625)) (node (lf 57730333745221) (lf 8781316788803793485836) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361578709332567638062) (lf 8560036937906308562980) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 954846692946640920)))) (node (node (node (node (lf 1204359) (lf 9328721948) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 981884780365168694) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 6051252709085342334988) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454063665) (lf 7674737337554715590692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 24740957888517) (lf 131950455947336) (lf 24740957888517) (lf 24740957888517)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178579089) (lf 8559982885914686996500) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 7453376415266868084784) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 83567715909656) (lf 14161240211) (lf 14161240211)) (node (lf 3691405351) (lf 5534689829625983565832) (lf 3691405351) (lf 3691405351)) (node (lf 136903762026649) (lf 738672808569372694) (lf 136903762026649) (lf 136903762026649)) (lf 3440955)) (node (node (lf 50031738724379) (lf 14227767324) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 7231979435594699227144) (lf 14161600707) (lf 14161600707)) (node (lf 7584161833) (lf 7453376403172240179226) (lf 7584161833) (lf 7584161833)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 11275395112) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9150539923744552026166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531337228) (lf 7305658327697637818380) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1666398938913718322) (lf 792724800190939174) (lf 1666398938913718322) (lf 1666398938913718322))) (node (node (lf 1187975) (lf 14227767307) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 8855491114249139077204) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 7453223277486374420500) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 891817186132803646) (lf 3227925) (lf 3227925))) (node (node (lf 116558232961156) (lf 10201137176) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974220161174) (lf 7231799291609604079624) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 120410617757850) (lf 855766398881218582) (lf 120410617757850) (lf 120410617757850)) (lf 3457353)) (node (node (lf 1279038238836817932) (lf 7822239234749645635624) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 891787499318853640) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 7453223284083444187168) (lf 58830516477995) (lf 58830516477995)) (lf 3375485))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 14227767354) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 7453367388276404027404) (lf 7449731147) (lf 7449731147)) (node (lf 16712122600) (lf 7969903258232626429990) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214731789) (lf 15033524320) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 9150666047623862812768) (lf 16040468655) (lf 16040468655)) (node (lf 117112082825364) (lf 7305793440084505690132) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178785) (lf 936856480941473860) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 8855446045267516456984) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 7305631303900850290696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 7674755344256643710998) (lf 53332689952801) (lf 53332689952801)) (lf 3424597)) (node (node (lf 10671579287) (lf 9371900844932887904296) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 6051198665889813790732) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194637) (lf 7969885240535582031904) (lf 7584194637) (lf 7584194637)) (lf 83571943637016))) (node (node (node (lf 684626317392527492) (lf 119852807700491) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318121808009) (lf 1117009263874179144) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434569) (lf 5903633724897170210836) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204243271870) (lf 7969876238833885413418) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14027071633) (lf 1117024658043895920) (lf 14027071633) (lf 14027071633)) (node (lf 11879653521) (lf 909818392448942118) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 1071938082557378580) (lf 5973385241) (lf 5973385241)) (node (lf 3309867) (lf 936859779476357194) (lf 3309867) (lf 3309867))) (node (node (lf 119307280507029) (lf 11274616860) (lf 119307280507029) (lf 119307280507029)) (node (lf 1144019320927797406) (lf 7305658325498614562824) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772442819) (lf 7674566195271317061658) (lf 15772442819) (lf 15772442819)) (lf 3408225)) (node (node (lf 1335331) (lf 1008906378532012076) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 6272568601973985820684) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735759) (lf 7969759141945038684196) (lf 140203907735759) (lf 140203907735759)) (lf 981868290979348504))))) (node (node (node (node (node (lf 155653) (lf 10201686040) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 139646433034284) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 7674521151578461880332) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374702) (lf 7969786163542802956324) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 106507) (lf 136347495383051) (lf 106507) (lf 106507)) (node (lf 1044931881915957412) (lf 15033172040) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192777) (lf 7969669061156398088212) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 7674755355251759988778) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 954846689523630104) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1044953869060997208) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 7453178242589612261398) (lf 5973286937) (lf 5973286937)) (node (lf 3309873) (lf 1071975465952723032) (lf 3309873) (lf 3309873))) (node (node (lf 119307817394325) (lf 100059450884124) (lf 119307817394325) (lf 119307817394325)) (node (lf 12752126112) (lf 8560036922513145774088) (lf 12752126112) (lf 12752126112)) (node (lf 7449944103) (lf 6272640667264605274138) (lf 7449944103) (lf 7449944103)) (lf 3359079))) (node (node (node (lf 1597579) (lf 123154631229468) (lf 1597579) (lf 1597579)) (node (lf 92370051022980) (lf 918834384642572342) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634058123378647646346) (lf 7453205258689818394636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192074417) (lf 936838888755429412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81000834017446539126980612) (lf 13690830855) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128654337392778) (lf 136353133035596) (lf 128654337392778) (lf 128654337392778)) (node (lf 8855446076609906966672) (lf 6493974571253223391252) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195149) (lf 909823888060923952) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 7527091320773662916632) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 7231790284410349322248) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007576) (lf 747680007824130070) (lf 136354476007576) (lf 136354476007576)) (lf 3211583)) (node (node (lf 85232590957989897477251082) (lf 15704342556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128323) (lf 855758702299824136) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129453998121) (lf 909811793433018394) (lf 62129453998121) (lf 62129453998121)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 3892674571) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 9150593966940080570422) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 7453250294686092181516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 8560145025396877279270) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 14630469639) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 7969741118750436147220) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 8781560010671462629438) (lf 3293463) (lf 3293463))) (node (node (lf 3691241495) (lf 112160387203096) (lf 3691241495) (lf 3691241495)) (node (lf 991287) (lf 675614717204676616) (lf 991287) (lf 991287)) (node (lf 53332690034719) (lf 7674728322658879438870) (lf 53332690034719) (lf 53332690034719)) (lf 3375437)) (node (node (lf 4228128799) (lf 9371765736944066543656) (lf 4228128799) (lf 4228128799)) (node (lf 5302198343) (lf 7969930263337716285448) (lf 5302198343) (lf 5302198343)) (node (lf 131407411962059) (lf 747685505382268960) (lf 131407411962059) (lf 131407411962059)) (lf 3506557))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 16107044922) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 8560181039900245147660) (lf 14027448523) (lf 14027448523)) (node (lf 1007707) (lf 936839988267057190) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 5973270551) (lf 7674737328758622568468) (lf 5973270551) (lf 5973270551)) (node (lf 3227941) (lf 7969903275824812474438) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346057) (lf 136349643374616) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 6272631650169745866760) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 8781587010278994346006) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408215)) (node (node (lf 53328528777233) (lf 9371954888128416448552) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453641) (lf 7231790286609372577804) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523751535) (lf 936836689732173856) (lf 8523751535) (lf 8523751535)) (lf 83565836697611)))) (node (node (node (node (lf 286739) (lf 1143997877296545816) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 15033172012) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 6272586616372495335436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 8781505953182282924068) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 116557292929096) (lf 1155211) (lf 1155211)) (node (lf 1044931881915941000) (lf 16107044936) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 101553901350691461298487312) (lf 6125012668180596998164) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260675) (lf 8781559999676346351658) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 756688305114120216) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 6051162634893771505672) (lf 12282388643) (lf 12282388643)) (node (lf 48933972287513) (lf 6272613643467817746454) (lf 48933972287513) (lf 48933972287513)) (lf 3359031)) (node (node (lf 972865490711134356) (lf 1008906378532012060) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5033746499) (lf 7674611221371986198536) (lf 5033746499) (lf 5033746499)) (node (lf 1612349146718289990) (lf 7453250302382673575962) (lf 1612349146718289990) (lf 1612349146718289990)) (lf 3441003))) (node (node (node (lf 7158066364012550996100) (lf 136348502523932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 12214403126) (lf 11074289796) (lf 11074289796)) (node (lf 59928820162635) (lf 7231862344203410636812) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507124957360) (lf 1071946878650400804) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 112159850864778) (lf 1053954472319729740) (lf 112159850864778) (lf 112159850864778)) (node (lf 24741897609229) (lf 8634058127770183745620) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 7453205263087864905748) (lf 696403) (lf 696403)) (node (lf 3162383) (lf 1071953475720167472) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 8855256894083166552088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 7969660047360073564168) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 7453250300183650320406) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935)) (node (node (lf 119857170497674) (lf 819747494782402600) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289221) (lf 7969876220142187741192) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549880488) (lf 972862188216320026) (lf 136355549880488) (lf 136355549880488)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 123154631229484) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 139650191573046) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 7453277316283856453644) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 7674728331454972461094) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 1117012563415990362) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9372026973210245202010) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 7969759133148945661972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277083) (lf 7969885260326791331908) (lf 3277083) (lf 3277083))) (node (node (lf 6715326495144419672198) (lf 9150539907251877609496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120508441) (lf 7453178234893030866952) (lf 8120508441) (lf 8120508441)) (node (lf 6376087631) (lf 8781532967083465801750) (lf 6376087631) (lf 6376087631)) (lf 3178833)) (node (node (lf 6375596059) (lf 918826688061177896) (lf 6375596059) (lf 6375596059)) (node (lf 647239) (lf 972852292611670024) (lf 647239) (lf 647239)) (node (lf 130857656139946) (lf 7453277327278972731424) (lf 130857656139946) (lf 130857656139946)) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 1080963975187660854) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 1144050653250650170) (lf 7046766601) (lf 7046766601)) (node (lf 16040714443) (lf 909804096851623948) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 7453277332776530870314) (lf 2089087) (lf 2089087))) (node (node (lf 10805715085) (lf 16107044875) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 666609718919331852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540282755513466902) (lf 8781541973183208931348) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3260711) (lf 8781587036667273412678) (lf 3260711) (lf 3260711))) (node (node (lf 1677893641) (lf 819747494782369820) (lf 1677893641) (lf 1677893641)) (node (lf 11732696719070564040734) (lf 7453223270889304653832) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101198496) (lf 1071939182069006358) (lf 15101198496) (lf 15101198496)) (lf 3391835)) (node (node (lf 10805829785) (lf 139649252048936) (lf 10805829785) (lf 10805829785)) (node (lf 48933703852101) (lf 7969660049559096819724) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735147) (lf 7453232293481722200100) (lf 8523735147) (lf 8523735147)) (lf 83566776221707)))) (node (node (node (node (lf 1204357) (lf 3892543499) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 17046683692) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 7453178237092054122508) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913457) (lf 7969876235535350530084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 123154631229512) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 1144042956669141064) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353743) (lf 7453178241490100633620) (lf 132506252353743) (lf 132506252353743)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 9150341748868272947224) (lf 12013723795) (lf 12013723795)) (node (lf 303125) (lf 7453115184498247565320) (lf 303125) (lf 303125)) (node (lf 66526426767385) (lf 6272631657866327261206) (lf 66526426767385) (lf 66526426767385)) (lf 3277113)) (node (node (lf 1269787) (lf 116553870278684) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 792708307516522504) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7453367395972985421850) (lf 1908841) (lf 1908841)) (lf 3375473))) (node (node (node (lf 2483101701) (lf 92368037019688) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386436) (lf 7969732107153134878732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007699) (lf 7453250308979743342630) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 1008922873824018516) (lf 385055) (lf 385055)) (node (lf 59926672416805) (lf 131955623329876) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586627) (lf 6272631656766815633428) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 7453376422963449479230) (lf 3293455) (lf 3293455))) (node (node (lf 954846693886673028) (lf 918817891968155672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 5903633718300100444168) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698561738) (lf 7305766419586253045782) (lf 14698561738) (lf 14698561738)) (lf 3195205)) (node (node (lf 15944730714125) (lf 1116985074618040360) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 7453376393276635529224) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 6272631663363885400096) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 73735) (lf 139647305891884) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 123151745351738) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 7453340366678639755276) (lf 7449747535) (lf 7449747535)) (node (lf 8121032793) (lf 7969885243834116915238) (lf 8121032793) (lf 8121032793))) (node (node (lf 7600842271574581133446) (lf 1144034161448697946) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708356) (lf 7305766418486741418004) (lf 118761551708356) (lf 118761551708356)) (node (lf 3473693) (lf 7674755369545411149892) (lf 3473693) (lf 3473693))) (node (node (lf 819742003734659206) (lf 9371927857734559154200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 6125039683181291503624) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 891795195900248086) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 10805829787) (lf 112161460944936) (lf 10805829787) (lf 10805829787)) (node (lf 13826056326) (lf 5534689831825006821388) (lf 13826056326) (lf 13826056326)) (node (lf 7584194667) (lf 7453367399271520305184) (lf 7584194667) (lf 7584194667)) (lf 3539327))) (node (node (node (lf 92919001325701) (lf 9060286522) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 1117004865827602504) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412365) (lf 8781623033578455236620) (lf 53331750412365) (lf 53331750412365)) (node (lf 1720444884831944766) (lf 8781505956480817807402) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 11879456905) (lf 16644137080) (lf 11879456905) (lf 11879456905)) (node (lf 11879702697) (lf 972858891627593748) (lf 11879702697) (lf 11879702697)) (node (lf 6510288981) (lf 8560226080294565445652) (lf 6510288981) (lf 6510288981)) (node (lf 3195179) (lf 1044943972181196870) (lf 3195179) (lf 3195179))) (node (node (lf 5972893705) (lf 954855485616750620) (lf 5972893705) (lf 5972893705)) (node (lf 17114325175) (lf 8560027915313891016712) (lf 17114325175) (lf 17114325175)) (node (lf 876643) (lf 7231844337501482516506) (lf 876643) (lf 876643)) (lf 3277151)) (node (node (lf 15100813465) (lf 100060390408236) (lf 15100813465) (lf 15100813465)) (node (lf 48933166948361) (lf 5682272791614206427148) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735787) (lf 7231889378995314442276) (lf 140203907735787) (lf 140203907735787)) (lf 954846689523597323)))) (node (node (node (node (lf 1335431) (lf 116557292929052) (lf 1335431) (lf 1335431)) (node (lf 3020202019) (lf 1008906378532044854) (lf 3020202019) (lf 3020202019)) (node (lf 129207314800843) (lf 6125039685380314759180) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488510992464) (lf 7969885242734605287460) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 42334217674757) (lf 136348502523976) (lf 42334217674757) (lf 42334217674757)) (node (lf 90068884532267569981440010) (lf 123158993305676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353681) (lf 8781343814799604269076) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260681) (lf 7969885249331675054128) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 918817891967926296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405335) (lf 5682263782215928414216) (lf 3691405335) (lf 3691405335)) (node (lf 136904298930329) (lf 7305658333195195957270) (lf 136904298930329) (lf 136904298930329)) (lf 3473723)) (node (node (lf 32437673615379) (lf 1144030862041055260) (lf 32437673615379) (lf 32437673615379)) (node (lf 15235342531) (lf 7305766411889671651336) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 7674737332057157451802) (lf 8121032777) (lf 8121032777)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 11274616843) (lf 4630618117) (lf 4630618117)) (node (lf 783718705347707014) (lf 119858981978166) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082885) (lf 7453232280287582666764) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 11068532857727317475340) (lf 9371999948313946046548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 7969732111551181389844) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 7674755366246876266558) (lf 3162391) (lf 3162391))) (node (node (lf 116558434312324) (lf 1080947480969412632) (lf 116558434312324) (lf 116558434312324)) (node (lf 1107986125593821334) (lf 7305586267904576503816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410617757850) (lf 8560145016600784257046) (lf 120410617757850) (lf 120410617757850)) (lf 3490121)) (node (node (lf 1279039888305586188) (lf 8043600163634562908200) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 43435608825923) (lf 8560181037701221892104) (lf 43435608825923) (lf 43435608825923)) (node (lf 109412288176133265261609034) (lf 738678306127511584) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391869))) (node (node (node (lf 1122439) (lf 954863182198259723) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 14630469690) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 7674728317161321299980) (lf 6375989319) (lf 6375989319)) (node (lf 16712122584) (lf 909818390502785062) (lf 16712122584) (lf 16712122584))) (node (node (lf 3288473613) (lf 1053965465221333003) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 9372026976508780085344) (lf 11745452199) (lf 11745452199)) (node (lf 118761551593620) (lf 7453367392674450538516) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211553) (lf 8560226106682844512324) (lf 3211553) (lf 3211553))) (node (node (lf 1677910037) (lf 9150593950447406153752) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957843482) (lf 7453205256490795139080) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287299617) (lf 7969903249436533407766) (lf 53332287299617) (lf 53332287299617)) (lf 3473749)) (node (node (lf 12819095707) (lf 119858042454056) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 6124985642184786214924) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 7674755349754201849888) (lf 7584194605) (lf 7584194605)) (lf 83564762955787))) (node (node (node (lf 756683911430455428) (lf 475147) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289445) (lf 1144030862041055304) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 6124994653782087483412) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114775742) (lf 7453376411968333201450) (lf 17114775742) (lf 17114775742))) (node (node (lf 14027202705) (lf 1144046255204073483) (lf 14027202705) (lf 14027202705)) (node (lf 16174686377) (lf 909820591472197674) (lf 16174686377) (lf 16174686377)) (node (lf 6510288969) (lf 5903651740395191353366) (lf 6510288969) (lf 6510288969)) (node (lf 3457325) (lf 8560262142076933308496) (lf 3457325) (lf 3457325))) (node (node (lf 88520954929289) (lf 1053934678895296540) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564849) (lf 7453232278088559411208) (lf 1564849) (lf 1564849)) (node (lf 15772442787) (lf 720660609083113498) (lf 15772442787) (lf 15772442787)) (lf 3440993)) (node (node (lf 2617548835) (lf 12214255660) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 6493929530858903093260) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735727) (lf 8560054952304818077732) (lf 140203907735727) (lf 140203907735727)) (lf 1008889888475185176))))) (node (node (node (node (node (lf 286725) (lf 1053925882802143243) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1008918473160097836) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 675616916227932172) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913600174) (lf 792723700679311396) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 221195) (lf 139647037456442) (lf 221195) (lf 221195)) (node (lf 8560081976655523119240) (lf 1117015860944044104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750363153) (lf 675621314274443284) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195139) (lf 7969903260431649685546) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 10200776728) (lf 1812127763) (lf 1812127763)) (node (lf 450611) (lf 5460866824533992112136) (lf 450611) (lf 450611)) (node (lf 8120901657) (lf 7674539171474529533974) (lf 8120901657) (lf 8120901657)) (node (lf 3326257) (lf 1071984262045827166) (lf 3326257) (lf 3326257))) (node (node (lf 119307280490633) (lf 100060390408220) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 6494019600652427411464) (lf 1597507) (lf 1597507)) (node (lf 7047012391) (lf 7453232287984164061210) (lf 7047012391) (lf 7047012391)) (lf 3424615))) (node (node (node (lf 1335443) (lf 229387) (lf 1335443) (lf 1335443)) (node (lf 11275640994) (lf 954863182198407222) (lf 11275640994) (lf 11275640994)) (node (lf 8634058124478159274122) (lf 7674566187574735667212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 8560226089090658467876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112709673787525) (lf 13691314252) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 139651667968076) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 7010483405318030360596) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244301) (lf 8560199074089963962416) (lf 3244301) (lf 3244301))) (node (node (lf 5704458261) (lf 7822239225953552613400) (lf 5704458261) (lf 5704458261)) (node (lf 11437260579116744491030) (lf 7305577260705321746440) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454554264) (lf 8560036930209727168534) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244351)) (node (node (lf 85232590957989897410068490) (lf 16107044892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 7305793433487435923464) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605859799080) (lf 8560199061995336056858) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3539315))) (node (node (node (lf 13221568645) (lf 112159514787884) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 128655075131446) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968260748) (lf 7969759128750899150860) (lf 114362968260748) (lf 114362968260748)) (node (lf 1728691) (lf 8781505954281794551846) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 14630838362) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 8781397857995132813332) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162395) (lf 7969930293024530235454) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 8855355973274968883224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 335897) (lf 8559964864919107715080) (lf 335897) (lf 335897)) (node (lf 6510338127) (lf 7969876227838769135638) (lf 6510338127) (lf 6510338127)) (lf 3457357)) (node (node (lf 6375612447) (lf 11274764328) (lf 6375612447) (lf 6375612447)) (node (lf 598087) (lf 936823495592640520) (lf 598087) (lf 598087)) (node (lf 131407411962027) (lf 7453250305681208459296) (lf 131407411962027) (lf 131407411962027)) (lf 3539325))) (node (node (node (lf 40133852209157) (lf 12214919222) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670217) (lf 16643981370) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 8781541968785162420236) (lf 14027448519) (lf 14027448519)) (node (lf 1007675) (lf 972868785286086694) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 1144037459983581280) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (node (lf 6376022087) (lf 7969885233938512265236) (lf 6376022087) (lf 6376022087)) (node (lf 3162407) (lf 7969930297422576746566) (lf 3162407) (lf 3162407))) (node (node (lf 5972893719) (lf 139648178307096) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 6493992579054663139336) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 972859989193064470) (lf 123709622460577) (lf 123709622460577)) (lf 3424599)) (node (node (lf 10625473221738958618640) (lf 128654135607336) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57730333745223) (lf 7305577262904345001996) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 8781623044573571514400) (lf 7584211023) (lf 7584211023)) (lf 83572212203544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368305192988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 15704342572) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 7010456379322219577356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 7305793448880598712356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 123151745351687) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 16643981384) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 7010456383720266088468) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293443) (lf 936842187290312746) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 7822176175558769311768) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 6272523563778688778248) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 7305631311597431685142) (lf 66526426865689) (lf 66526426865689)) (lf 3178809)) (node (node (lf 972861642219094152) (lf 12214255644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97322144410151951708749891) (lf 765686709752250376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1612349146718289958) (lf 7453277323980437848090) (lf 1612349146718289958) (lf 1612349146718289958)) (lf 3457387))) (node (node (node (lf 1089541) (lf 139647037456412) (lf 1089541) (lf 1089541)) (node (lf 11275640964) (lf 1080963973643829302) (lf 11275640964) (lf 11275640964)) (node (lf 44535388921869) (lf 7305649320498383061004) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367650955440) (lf 8781695104366632828964) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 112159649513604) (lf 1080976068271767559) (lf 112159649513604) (lf 112159649513604)) (node (lf 59926403964965) (lf 123159530176596) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 7674566191972782178324) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7305793463174249873470) (lf 3211535) (lf 3211535))) (node (node (lf 117108257235091) (lf 9150404799263056248856) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 666607517949919240) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 765694406333644822) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3547567)) (node (node (lf 981871590588432522) (lf 92363808931880) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 116561924366530) (lf 882780300064096264) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108036264) (lf 8781623041275036631066) (lf 16108036264) (lf 16108036264)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 360459) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 9371999931821271629878) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 7674638245168773726220) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 7969876236634862157862) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 1117012562409111563) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9372063002007264231514) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8781415872393642328084) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 891820484667686980) (lf 3293467) (lf 3293467))) (node (node (lf 711652314142883974) (lf 9371900836136794882072) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1405189058061467672) (lf 7674539163777948139528) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 8523604059) (lf 7453376400973216923670) (lf 8523604059) (lf 8523604059)) (lf 3211601)) (node (node (lf 4228112407) (lf 1008898681950765096) (lf 4228112407) (lf 4228112407)) (node (lf 113263053914246) (lf 8781623031379431981064) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857655943338) (lf 7453340377673756033056) (lf 130857655943338) (lf 130857655943338)) (lf 3441023))) (node (node (node (lf 79791760605869319544422404) (lf 1080963973643681803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 1008918473160097864) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 8560199054298754662412) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 7969786166841337839658) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 16107266160) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126824) (lf 909804098797781004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1540279456575832086) (lf 7674755343157132083220) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3309863) (lf 972886377472131142) (lf 3309863) (lf 3309863))) (node (node (lf 5972893717) (lf 92362869375004) (lf 5972893717) (lf 5972893717)) (node (lf 96114251522628260181950494) (lf 7674584199774221926408) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709555343520) (lf 6051252716781923729434) (lf 123709555343520) (lf 123709555343520)) (lf 3440987)) (node (node (lf 123705863954585) (lf 9150638995239772962856) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 666609716973174796) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735119) (lf 7674593222366639472676) (lf 8523735119) (lf 8523735119)) (lf 83571943997464)))) (node (node (node (node (lf 1335429) (lf 9060286492) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 100060390441014) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 7674539165976971395084) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 8560172045895129923620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 24740957921293) (lf 1105992) (lf 24740957921293) (lf 24740957921293)) (node (lf 90067113590792198824411146) (lf 1117024657037197384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353741) (lf 7674539170375017906196) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 7453367408067613327408) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 9371702677753190219800) (lf 14161207443) (lf 14161207443)) (node (lf 169328146415636) (lf 7674476113383164837896) (lf 169328146415636) (lf 169328146415636)) (node (lf 136904298930389) (lf 6493992586751244533782) (lf 136904298930389) (lf 136904298930389)) (lf 3359035)) (node (node (lf 32437673631771) (lf 589852) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 8560081958509419560968) (lf 15235326147) (lf 15235326147)) (node (lf 8121098345) (lf 7674728324857902694426) (lf 8121098345) (lf 8121098345)) (lf 3408241))) (node (node (node (lf 4630585349) (lf 1008898684568207400) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707747) (lf 116560447045686) (lf 100616656707747) (lf 100616656707747)) (node (lf 12249124497688531386380) (lf 8560027917512914272268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811091) (lf 765703202426667046) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 1008922874092453972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926672416781) (lf 136353669906516) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 6493992585651732906004) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 7674737351848366751806) (lf 3326223) (lf 3326223))) (node (node (lf 116558434312338) (lf 954846689523990552) (lf 116558434312338) (lf 116558434312338)) (node (lf 855784546461073558) (lf 6051207670890045292552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698561690) (lf 7453340372176197894166) (lf 14698561690) (lf 14698561690)) (lf 3227973)) (node (node (lf 18143888187405) (lf 819747495050919976) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 7674737322161552801800) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 59930564976683) (lf 6493992592248802672672) (lf 59930564976683) (lf 59930564976683)) (lf 3187075))) (node (node (node (lf 188423) (lf 100064618299446) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 589882) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 8781505939988143390732) (lf 5302214727) (lf 5302214727)) (node (lf 206716307046488) (lf 891803991993270310) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 7453340371076686266388) (lf 118761551708308) (lf 118761551708308)) (node (lf 3490077) (lf 7969903274725300846660) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 6493974564656153624584) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 8560181045397803286550) (lf 53332690018385) (lf 53332690018385)) (lf 3375445)) (node (node (lf 10805829783) (lf 9150503887250951602216) (lf 10805829783) (lf 10805829783)) (node (lf 113263053914246) (lf 5682263784414951669772) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742797) (lf 7453376406470775062560) (lf 7315742797) (lf 7315742797)) (lf 9060286475))) (node (node (node (lf 92919001391241) (lf 4832313355) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289447) (lf 1008922871206674504) (lf 128104984289447) (lf 128104984289447)) (node (lf 62127843434573) (lf 8781695091172493295628) (lf 62127843434573) (lf 62127843434573)) (node (lf 140204310388927) (lf 7305793452179133595690) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14026940553) (lf 17046790270) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 909811795379175450) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973385289) (lf 8560262109091584475156) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 1071965570348073030) (lf 3244331) (lf 3244331))) (node (node (lf 88520954929301) (lf 981877083783626780) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325167) (lf 6494001586253917896712) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 7305631313796454940698) (lf 811075) (lf 811075)) (lf 3318163)) (node (node (lf 15100813457) (lf 918834384642424876) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 5903633720499123699724) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090831) (lf 7453250307880231714852) (lf 132507192090831) (lf 132507192090831)) (lf 981868290710913048)))) (node (node (node (node (lf 1597575) (lf 116557561364508) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 12214288438) (lf 3020234789) (lf 3020234789)) (node (lf 8043708269824413548682) (lf 7010483400919983849484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992432) (lf 8560181053094384680996) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42334217805837) (lf 139647037456456) (lf 42334217805837) (lf 42334217805837)) (node (lf 95668988559498) (lf 9150593979034708475980) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898670284) (lf 6051252713483388846100) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293449) (lf 891809489551409200) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 1008889885857513496) (lf 1220629) (lf 1220629)) (node (lf 4228309031) (lf 5903624711100845686792) (lf 4228309031) (lf 4228309031)) (node (lf 136354476007636) (lf 7453232285785140805654) (lf 136354476007636) (lf 136354476007636)) (lf 3506491)) (node (node (lf 50031738740763) (lf 14630469660) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 7453340364479616499720) (lf 14161633475) (lf 14161633475)) (node (lf 8121032745) (lf 891797394923503642) (lf 8121032745) (lf 8121032745)) (lf 3391859))) (node (node (node (lf 4630814725) (lf 11275427880) (lf 4630814725) (lf 4630814725)) (node (lf 819747502366670982) (lf 8855419040162426601526) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082829) (lf 747674510265991180) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 7453340380972290916390) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1144030862645379156) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 9372026969911710318676) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 738671709057744916) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 7969903271426765963326) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 1116976278525247512) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 7453160220494521352200) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338139) (lf 8781505945485701529622) (lf 6510338139) (lf 6510338139)) (lf 3162443)) (node (node (lf 1302559) (lf 8264961092519480180776) (lf 1302559) (lf 1302559)) (node (lf 4899528771) (lf 8781541966586139164680) (lf 4899528771) (lf 4899528771)) (node (lf 109412288176133265261609002) (lf 6494001599448057430048) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3416479))) (node (node (node (lf 1237127) (lf 981884783385329718) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 1117012562409111610) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 7453376395475658784780) (lf 7449731143) (lf 7449731143)) (node (lf 16712007896) (lf 8560199068592405823526) (lf 16712007896) (lf 16712007896))) (node (node (lf 2214731785) (lf 1080987063388209163) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (node (lf 5973368855) (lf 7674728321559367811092) (lf 5973368855) (lf 5973368855)) (node (lf 3244321) (lf 8560262135479863541828) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 9371954879332323426328) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104749883086422042) (lf 7674566185375712411656) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457315920) (lf 7969930271034297679894) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490133)) (node (node (lf 12819095703) (lf 9150566937645734903848) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 6272559594774731063308) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 7969903254934091546656) (lf 7315497005) (lf 7315497005)) (lf 83572212072472))) (node (node (node (lf 756688309476966532) (lf 1138746) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447385737) (lf 1008926169741606984) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 7305586274501646270484) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114710206) (lf 7674737340853250474026) (lf 17114710206) (lf 17114710206))) (node (node (lf 7674638256168252833928) (lf 1144050653854679160) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030800529) (lf 909823890007081008) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120967257) (lf 6272586621870053474326) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 8781623070961850581072) (lf 3178801) (lf 3178801))) (node (node (lf 119307817394327) (lf 1116985074618007580) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564833) (lf 7674593206973476683784) (lf 1564833) (lf 1564833)) (node (lf 128658095751330) (lf 8560009910810986151962) (lf 128658095751330) (lf 128658095751330)) (lf 3473761)) (node (node (lf 2885984291) (lf 1116992771199516716) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877828) (lf 7231799293808627335180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773485263) (lf 7231916400593078714404) (lf 140203773485263) (lf 140203773485263)) (lf 1008889888743620632))))) (node (node (node (node (node (lf 155659) (lf 1080947482513244184) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 13690830892) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 6051225687487578062860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144046262788145326) (lf 8560081973902582349860) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 352267) (lf 139646432919563) (lf 352267) (lf 352267)) (node (lf 1044928033423917192) (lf 1144037459110920264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 101553310987325458780586000) (lf 5903651739295679725588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227907) (lf 909820589526040618) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 1143997876691763224) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 5682227753418909384712) (lf 483379) (lf 483379)) (node (lf 53332287332425) (lf 693636812295585814) (lf 53332287332425) (lf 53332287332425)) (lf 3391797)) (node (node (lf 119307817394313) (lf 918834384642424860) (lf 119307817394313) (lf 119307817394313)) (node (lf 4765294659) (lf 7305676339897124077576) (lf 4765294659) (lf 4765294659)) (node (lf 6644359207) (lf 747682206847385626) (lf 6644359207) (lf 6644359207)) (lf 3457383))) (node (node (node (lf 1597587) (lf 1138716) (lf 1597587) (lf 1597587)) (node (lf 92370051022980) (lf 981884780365283382) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 8560009903114404757516) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 972867685774458916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 79174300680324) (lf 13690830859) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055131661) (lf 9150666036628746534988) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 7231844334202947633172) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260685) (lf 8781560002974881234992) (lf 3260685) (lf 3260685))) (node (node (lf 5704491029) (lf 8264961083723387158552) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841255) (lf 7453151213295266594824) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 6494019608349008805910) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 86871821664394) (lf 16643981340) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953832472922519257092) (lf 7453367386077380771848) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803241) (lf 8781559990880253329434) (lf 136905372803241) (lf 136905372803241)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 116557561364524) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 131953610063926) (lf 2751782949) (lf 2751782949)) (node (lf 112713499443340) (lf 8560054939110678544396) (lf 112713499443340) (lf 112713499443340)) (node (lf 135255098540210) (lf 7305793449980110340134) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302663) (lf 14630871130) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 6494019607249497178132) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 972881979425620030) (lf 3195163) (lf 3195163))) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (node (lf 991273) (lf 8781325793804024987656) (lf 991273) (lf 991273)) (node (lf 8523620447) (lf 882787996645490710) (lf 8523620447) (lf 8523620447)) (lf 3490125)) (node (node (lf 2080595991) (lf 1116985074618155048) (lf 2080595991) (lf 2080595991)) (node (lf 5302181955) (lf 8560226073697495678984) (lf 5302181955) (lf 5302181955)) (node (lf 131407411765419) (lf 765699903891783712) (lf 131407411765419) (lf 131407411765419)) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 12214255627) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 17046683706) (lf 7046832169) (lf 7046832169)) (node (lf 16040730831) (lf 7674755338759085572108) (lf 16040730831) (lf 16040730831)) (node (lf 1007725) (lf 1044926379995152422) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 15704612970) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 6375923735) (lf 891794096388620308) (lf 6375923735) (lf 6375923735)) (node (lf 3211559) (lf 936857580453101638) (lf 3211559) (lf 3211559))) (node (node (lf 18143619751945) (lf 9371999915328597213208) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732412989545260630046) (lf 7231862342004387381256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101264080) (lf 8781623039076013375510) (lf 15101264080) (lf 15101264080)) (lf 3490135)) (node (node (lf 87046200935750735069642768) (lf 131952670539816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 7453151215494289850380) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210991) (lf 6494001601647080685604) (lf 7584210991) (lf 7584210991)) (lf 819738704125280280)))) (node (node (node (node (lf 1106053) (lf 9328492572) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 16107044908) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 7231817308207136849932) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856946257) (lf 7453367401470543560740) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1400971) (lf 123154362794056) (lf 1400971) (lf 1400971)) (node (lf 32438747504683) (lf 17046683720) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573325) (lf 7231817312605183361044) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 7453340386469849055280) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 8264898033328603856920) (lf 14161191059) (lf 14161191059)) (node (lf 100067571941522) (lf 6493884492663606050824) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769417) (lf 7453205264187376533526) (lf 66526963769417) (lf 66526963769417)) (lf 3211577)) (node (node (lf 972865490711134344) (lf 1116992771199516700) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13356277955) (lf 7305703361494888349704) (lf 13356277955) (lf 13356277955)) (node (lf 1612345847780524070) (lf 7453340374375221149722) (lf 1612345847780524070) (lf 1612345847780524070)) (lf 3285391))) (node (node (node (lf 872488965) (lf 139647305891868) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1144014369366540342) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 7453223273088327909388) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 7010528451209908797478) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 139275) (lf 981901273039798283) (lf 139275) (lf 139275)) (node (lf 59926403964941) (lf 9150593983432754987092) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933443) (lf 720657310548230164) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 7453367415764194721854) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235077) (lf 1008889885857628184) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 8559955857719852957704) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696388194831515674) (lf 7453277321781414592534) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457347)) (node (node (lf 18143888236565) (lf 954855485616783400) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8560172030501967134728) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644907176) (lf 1071941381092261914) (lf 16644907176) (lf 16644907176)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1138732) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 9150666024534118629430) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 7969786150348663422988) (lf 5436465223) (lf 5436465223)) (node (lf 139654621749430) (lf 7453376409769309945894) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1695903) (lf 1144034160575987719) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 128657893703776) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 7453277320681902964756) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773))) (node (node (lf 819738705199775878) (lf 8265123213309972791320) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576115755) (lf 693629115714191368) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 7674737329858134196246) (lf 69825364451407) (lf 69825364451407)) (lf 3244369)) (node (node (lf 6375596055) (lf 11274879016) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 1044909887320735752) (lf 113263053914246) (lf 113263053914246)) (node (lf 129207784521898) (lf 855771896439357472) (lf 129207784521898) (lf 129207784521898)) (lf 3473791))) (node (node (node (lf 79791760605869320014209030) (lf 1116992772206690358) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 13690830920) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8781559983183671934988) (lf 1712209) (lf 1712209)) (node (lf 1720444884832075870) (lf 8560081977201117233194) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14026940557) (lf 16643981319) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 1044912087619141644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1540282755110715414) (lf 8560199058696801173524) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 3326247) (lf 8560262136579375169606) (lf 3326247) (lf 3326247))) (node (node (lf 2214797321) (lf 92363808899100) (lf 2214797321) (lf 2214797321)) (node (lf 12819292335) (lf 7969732104954111623176) (lf 12819292335) (lf 12819292335)) (node (lf 123709555343520) (lf 6125039693076896153626) (lf 123709555343520) (lf 123709555343520)) (lf 3490139)) (node (node (lf 15100813471) (lf 9150666016837537234984) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 8559955859918876213260) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 747687704405524516) (lf 8523735087) (lf 8523735087)) (lf 918817896196046872)))) (node (node (node (node (lf 1597573) (lf 4832067595) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 954863182198292534) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 8559982881516640485388) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129722695761) (lf 7453376408669798318116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42334217707533) (lf 1138760) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 1144046255204073544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 693635712783958036) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 7969876242132420296752) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 819738698689380376) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 630578720930889736) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 7453223278585886048278) (lf 123709622493337) (lf 123709622493337)) (lf 3391803)) (node (node (lf 32437539397651) (lf 13690830876) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 8781442887394336833544) (lf 13624729795) (lf 13624729795)) (node (lf 7584161865) (lf 882790195668746266) (lf 7584161865) (lf 7584161865)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 11274616839) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 8855392018564662329398) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124496039062568972) (lf 6272640659568023879692) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 679987) (lf 7453277330577507614758) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 14228185172) (lf 1187979) (lf 1187979)) (node (lf 59926403915789) (lf 139652204838996) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 7305649324896429572116) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 7969885257028256448574) (lf 3195157) (lf 3195157))) (node (node (lf 954846693886673028) (lf 1008889885857742872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161190) (lf 6124994647185017716744) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698496154) (lf 7969849206241004863510) (lf 14698496154) (lf 14698496154)) (lf 3408201)) (node (node (lf 1279039888305635348) (lf 819747495990444072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 116561924366468) (lf 7969885227341442498568) (lf 116561924366468) (lf 116561924366468)) (node (lf 61030076604459) (lf 7305649331493499338784) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 319495) (lf 100064618414134) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 13690830906) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 7305793435686459179020) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456473) (lf 7674755353052736733222) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140957193) (lf 15033171979) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 9371999954911015813216) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 855765299369590804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3522845) (lf 7969930296323065118788) (lf 3522845) (lf 3522845))) (node (node (lf 18143619768341) (lf 8634085116382599184408) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 7231844327605877866504) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 8781541974282720559126) (lf 53332690018337) (lf 53332690018337)) (lf 3391829)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 5903624713299868942348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 7674737335355692335136) (lf 7315742765) (lf 7315742765)) (lf 119856096296967))) (node (node (node (lf 6198790635083801870468) (lf 116553870163979) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 14227767368) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 5682272796012252938260) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114775790) (lf 7674728333653995716650) (lf 17114775790) (lf 17114775790))) (node (node (lf 11879587985) (lf 1144042957541720170) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 909815093914058784) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 1044916484390502420) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 7969930299621600002122) (lf 3260715) (lf 3260715))) (node (node (lf 84122774184073) (lf 1008898681950502940) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 7231871349203642138632) (lf 17114325151) (lf 17114325151)) (node (lf 811043) (lf 7453205266386399789082) (lf 811043) (lf 811043)) (lf 3375457)) (node (node (lf 1008894837821472912) (lf 954863182198259756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333810761) (lf 6051207673089068548108) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192090799) (lf 7674611236765148987428) (lf 132507192090799) (lf 132507192090799)) (lf 981868287690473483)))) (node (node (node (node (lf 1204363) (lf 119852807454731) (lf 1204363) (lf 1204363)) (node (lf 3020201989) (lf 1080963973643714614) (lf 3020201989) (lf 3020201989)) (node (lf 8634004080183119200394) (lf 7231844329804901122060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577312604388730732592) (lf 7674755351953225105444) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 80999653353768227677749252) (lf 981896878281670732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981793255562) (lf 128656551526476) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1008921229322190992) (lf 6125039689778361270292) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 7674755358550294872112) (lf 3326217) (lf 3326217))) (node (node (lf 5704425491) (lf 10200907800) (lf 5704425491) (lf 5704425491)) (node (lf 4228309015) (lf 6051198663690790535176) (lf 4228309015) (lf 4228309015)) (node (lf 123159866671256) (lf 7674593214670058078230) (lf 123159866671256) (lf 123159866671256)) (lf 3522875)) (node (node (lf 85231410240267290920763402) (lf 1053962166686400540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 7674701293364533772296) (lf 15235375299) (lf 15235375299)) (node (lf 7047028777) (lf 7674755346455666966554) (lf 7047028777) (lf 7047028777)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 1116985074618007559) (lf 9463472261) (lf 9463472261)) (node (lf 819750800968704134) (lf 9150566945342316298294) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912724033677) (lf 8560036924712169029644) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7969849215037097885734) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 1008926169741606923) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 123159932829786) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 7305658332095684329492) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227927) (lf 909831584642318398) (lf 3227927) (lf 3227927))) (node (node (lf 3691192343) (lf 1143997876692123672) (lf 3691192343) (lf 3691192343)) (node (lf 450601) (lf 7674521149379438624776) (lf 450601) (lf 450601)) (node (lf 53332690034767) (lf 7305793441184017317910) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 2214846491) (lf 100066832859176) (lf 2214846491) (lf 2214846491)) (node (lf 4899528771) (lf 7674755336560062316552) (lf 4899528771) (lf 4899528771)) (node (lf 109412288167125515646877738) (lf 7305658338692754096160) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441021))) (node (node (node (lf 1368199) (lf 981884783653765174) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 15033172026) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 7674737324360576057356) (lf 7449862223) (lf 7449862223)) (node (lf 1040507) (lf 8781559997477323096102) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (node (lf 6376071239) (lf 882786897133862932) (lf 6376071239) (lf 6376071239)) (node (lf 3277089) (lf 8781623064364780814404) (lf 3277089) (lf 3277089))) (node (node (lf 2214797335) (lf 128653061865496) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 720650713478463496) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457315872) (lf 936831192174034966) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539285)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 6493920523659648335884) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 909815091967901728) (lf 1957999) (lf 1957999)) (lf 756688309341978648))) (node (node (node (lf 756688309946753158) (lf 131948912001035) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104984289417) (lf 14630469704) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843418185) (lf 7453160227091591118868) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204243271870) (lf 7969885246033140170794) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1204243) (lf 819738698689249304) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 909831586588475454) (lf 16174686353) (lf 16174686353)) (node (lf 6510288921) (lf 7010456384819777716246) (lf 6510288921) (lf 6510288921)) (node (lf 3211569) (lf 1071971067906211920) (lf 3211569) (lf 3211569))) (node (node (lf 119307280507017) (lf 1144006672784883740) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819243169) (lf 7969741112153366380552) (lf 12819243169) (lf 12819243169)) (node (lf 7047241799) (lf 7453223280784909303834) (lf 7047241799) (lf 7047241799)) (lf 3490145)) (node (node (lf 2886000675) (lf 475180) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527523827993837576) (lf 7305586270103599759372) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 140203773485231) (lf 7453277329477995986980) (lf 140203773485231) (lf 140203773485231)) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p30338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba43d38724a137094c5c85099863a0c7c68e50979b0a363c5a58d8d1a060b34127832301be05840e68faa8e831cac3a04f5380863d4a03bc04100ed42563da86c482af04040ab8144a127009c00983b280f7016c03d4f3580863cd2848c1d501a5423e0a3811aa013402414d4f19811e3c62846c0451e453e6e15880db1f35422e0788fc2a113039c22880b48d631ac405a504580ae4112843c0fb08ca034a842c27f00f53e8e02e8fa280ef05dc03b46af80a602d402986ab0d5e1ed43d386950d7e019c0a28243062e08e27a6c0531e99420e02f83d2a1031344099507fa06607a2831c38b20c541f61638f9ca0f303ec83c507b878a2a0239fc7b70e7d41e604782d301a510860488420a0ef03dc0fb47dd83321f72212c091084941d602f82d501a5400e037900303d141ce18e8f9ca0e30c8c7d5506f8536002c0cf506d8bc22a4a835c02f014541a680086f49e9b093c1788f4d1f39419683280b4a0cf1d2c2444fa19f4202d2832c6af200201aa35ac6b50169418e2db840c9e6315647985061854a0baa82fc6ab01693ffe05a86ab0f6a3ffa82ec1611f55413682680b48f3b1ef43ce8638a0b7014c124803300cd41661a98366a0af4004380505582ba037412782c11f55414e029803507ea01a2828c55909193eae0298fdf0eea1bb4119800b000a3eaa7efc0530d3a1b0c7ef504f8cda0daa826c6b10e4f1e3c393504b8c4e0c02824c559208f02d47d8cfb103d1411608281c7010e0d4c191819f20763f543644fbb801a02d47dd8684a0871dd437c47358f4e1cd2356c6ad01693cc605a848d1e621aaa820d00303c940fe1028222a07b4004352503b820a051214ac353052940e6258853d0a5940de29e8ad49f1f017c7c75035810e0a5238bc7bd0e2d40ce7ea86dca0631e3c37b502f80b60104079807aa05b0a5c815c09f20531be43ba86a8a04f022c0768feca04b07cc2b750238cd21eac3de87ba8d271a4c3ae4f8f85aa3e3a810c4a70abd407e3e5876b8f7a1daa80ecfd50de91eb63d787aca0371acc05a50198ece1e043e847578f7a1d5a7a5c6f11e960baa339c5470ce5405e0ed8378a02b00fc074805b1fc1404e0758fd28f8f1f243e38f78a02305ec03e500f88ce034a806c0e91fc93e5605d80c11f29402e02b86b10bda02d2804c0b51f761bca803c7b50de13d460218f50a00b1e9c37450038dba40063d386989ff3015c1278ff89fff1bf417847158f921c527fec0cf06f13fee37986ff05dd3fe601880669fef1edc3514ff59f320bba78dc6390cd23c6c3cd4ff39ef23fc63348f1b0f8d3fbe0778fed8092029a7f5c7b70de53fa60df81b1016a028435587b50d413f9e06d82b105dd3f96045803f014d3f8e35780b49fc3055403c4f4782c23f2a344c0411e8d1a0e02a80df04ca058405a86ab0d5e1a0c34486950d7e3f7e033800302893cce0218f329fbb027c1758fdb8d461bfe3db86fe9fb302447ebc46301a51c0e38180b49fab1e9c35f47038d623d140a2468f8d1e1c0a7e9c08b1f293f463868fcf8f6a1aea7e6c055006603740ae8fcb80ce3e5e05a8f970d293f263c786ca9f8f3d341754fa79f4e1b927e2c1c702893f0e02d80789f831ed43724fbf80b601da7dec7b70d8d3eee3db86ac9f73021c15f80e31f693e867d086b29f6f015c126823303ca1b943da86d89f6b07947d9c0b51f633e5c36c41a9811a06a27d7c10902953eb6360878f0dd53eae0a280671f531aec7d3c7b50d291ade3db86b6845b023c1164fa5807e3e8e0bd80789ebf16147af4fa184663e7e34786ec845b0b741504225844a00541164f9d83fe08ca7cdc2eb1f3302d437e8f978f6a1aaa7cac047014d3e4e05d8f91817a0de27c7c205047101f602d807c8f2f1874348c6910f2d3e363388f139e2619527c5c0451e4d06b604681ac8423143c24185a11eb9083e10782110c8d1a4e34987b29f1301d40c74f8783c2157a7c2c59b0ca93e0e0cc81b68e0f1ef43834f81878a13a27bfc64b0cb53df62af84ab0ef63dee3ac84c68e171f243854f798cbe19ca3cfc79f0c713dde24c862e9eeb1b443acc7af0eb13dce32486788ed31f243b44f7189d23dbe3aa87618f921d827b6cf690c8d3dae17f82f701a53da601280270af93d9e27f813f09d53d9616e829c9ec70b6c14f4f61883211027afc65f0cde186c3e387c90f253d7632a855d094f1eb43d7877a893b127405f84a69eb713d47acc4ab09893d5e0098027075d3d56103829c9ea7016c079827900ed3d4602d827d00f93d3e08481309e9b1b947a5c7b50df91c863da87209e9302fc06781f69e8f016c078818100f13d163c786c09e870314065802a841308241058646879b018423483cc9e8301841ea4f3980b603e479c4f3f821e12fa245c44d09153cf607881d502f607da79dc0f100b63ce60c380789e6f192432d4f3580b603cc13c807a9e67016c13e807a9e631ed43a54f2f85b2181a790c09107223c82796c4651e570184794c38f079d3c9e02d80f500f53c9602d8f1e9e47016c07a80789e4310ec231841c9e3f11941e64f1d8a5619a43b48f1b8f921ee278cc2df05413c5e106829c9e2b198c2ee82b9857219a437d87990f813c4e3d48f118f921f1a787c51b0cb53c3625b84b900553c2e10682db04813c26331853d096214aa54ec47f09062a72783c3c507f9) (ReplayFast.packedGroup 6 0x3d9623290829ec7198c81c46738cbe19ca7aac08f1ec53c7e0478f649e2f023c7aa4f0b80c23c7a20ec091083902b604580ac8473017c11c441f8122107a211c0910845090602f8240847b017c11e423b80be08ea11fc05f047d0a76047829c853f023c14f42a1811e0a82378c08f1e2d0a8e04782a2829701740a5415180ba05420a9c05d02a501fe02d807e8153022c05440ab811602aa0a7c05d029d053602e814c834f02340d341ab811a06aa1e8c06107a10f4e03083d2879b0e5c1e646e581ea3cca362c0451e751ace02f8f0a878f00fc0748fc2816b0b948074079878e01e405a8e3c8d33038c0df81ff010a0b0402b810302ce06bc0188ff90d2a1ed434086c50de2003434c8f9c816b0e0c73881ff1b1e021474782c11f5e335405a8c5301b60a9c01b81b3205902d66c78faf19aa39c40ff80851d1e0b0404580eb016a2e7406f907302aa3fe434a87b50de20a5c1528fed1c111a8e09584af1e351a660d082970aea12cc1aa82a91e3502d6075805d1f4901e61e380790dca42d416180b50d3236145a58c131b1635dc1278083054e07fc14b86bf1fc91a660e4869900ae1a8c5c48c431b8a037c127802f036205bc355d04100cd1a8e04282c306a607fc14d86a3049e3f82351c2c316b640cc5894699810a0b0c7198b7b1b8230ec1a980df036200bc15386b2816b42b46c58c4317123ebc664816b036638cc5c4824f01be015c0e4808500620b0c7fc86950d2e1a643da87b70f4e1aac3518701016a028417884270896182c23a90a71d0542b61618087215a36145a58c1303fe037c12782a71e9542b60438faf058607241a990b703fe0a6c37a87a7215942e659381b3162542de0438c3b19820a9c08181b305321b2c0cf4faf83aa01740ba8fae8dcb01e437290b59b1a38dc374ce6b010a0d4c16681ff0dd13e760428103035e067a372c079078e3e745c486e50705400e2ad83f9200542ce2bc802a8dcb38cc12780df00ae0b0c04580eb20e605540ba8cc9063a3fe434a87b50dca08cc0fd8fed1be91bee3cc86fa9f3b3e741c150b18a1e0d32374c29b0dea1e9c3744fef8386093c06f81ff00ae021c161808b02ce3fe434a86990f6a1e9c35586f10dba1c0405a829703d20bc4152847b1afe3fbc6cf50af82ce06bc84bc6c103c93e7604382c300f20f1c84b81ff20e605540ba90ad0f4e1bd414d83531696324c8548fa71f3942b616186e98dd23e7602b831d21363e72854c0df1ff1425e07582c300f20f1c5bd8d8500a6037c1a9907302aa05d466082650062019c34a87b50de2152a839c1d520b301740a580eb20b141be07580a6a0b3004c053c08b014d413602e81d502f6052a81dc2cd0de702140ff835305361bcc3db872303920c7482c4079878e01e41c1503381b60a9c0d886f8a05703fc08486cd0eeb1dd40d881af17cd1dd661181b319551be6043835305361be43ba86a90d9a000c04f4fe585863ec27f0c6f50f4e1ba402b82c320e53ec607182ea9e973d2c14b46ff863a4292376c2a7054a30ba366c08703920d4c854819e8d8f03c47f246c1810e1b7c36d878f0f6e1bdc363906e8d7f1bfc379407980ba07540bd814b002601e2359d02b053101e602e817b01e201e21e3c6bf078e38f47478d8f1ce234d416081c703fe1acc6e680e3201a314c0d8832102be3eda359c1ff020a071c04282c100ae1acc62982a7052e1bd43d386e906423ec2359c2c100ae0c841268f9d0dd61e3c360814502b6404c66a43c7878e363471b8e6b1a5e02140e48353059a07fc19190ac878f0b0c80686cd2076362c6958c43010a0724082832301b60f1c6fa86b31b8a06c40af86bb83923eac81981e48d67010c02d80f11fc203c41918fab0d761b043da878f0dfa1c343759096878f036c02b805b03f60914158803904661bb437287750f6a1acc34686a90dfa02d400680a305de0e141e384751cf63c7c741503b8586021c0ff904d2076340a826c1ff010e015c1618323215e0c8c0ff808700ae0b0c1a9904d053542be60982a7052e413682686f48d9b0b0c7198d851a3a30ec04381c906a6041415382990df21dd4366819f036206cc6e090a38d12330284bc057058609341a6823303f207ec6fa908901ce3a0c79c8f331d0a194c744508985e21654744827d044541363d386e91f6140ee1a9829b0dea1e9c3748057058642647d8c24d1f393eae0e48057064640ea35fc6bf2146363a794c0290455396e03380351e523aba364d0890ab23ec21e7c019004e0f3a35fd0971f5638dc7198b7b1b0a347484c81588a97021c045829b03fa3fb46f54159820a072406f805306a6021c1618159034a396c2a6854b209a0db20acc0530d921e9c35f903b02ba05646e090aba02633027d5d09721320b348558b4b1b1a340c06f824f039a41547d58d7702b2404c64950ab859a02140e490ab06a607fc856c29b0de61edc3919058a15739ac16681c91a562e2482ec24f20b942a6365829aa06317cc33e46cba0621b2a853c0f90941425e84b90a3039242648538e371c662dec68e82c304ca037c0b090591fbe1ca63ba8728a14f0724166909b214e2e446978c4b02c2035c7d550a7859a07248528d2b1712417606f905ca14b0b3402b81c920b242747ce509b849a426a851ce3d1d1e2e7469a82c101be093c0b090a1838e427e1908faaa13b)) (q (ReplayFast.packedGroup 6 0xeca57cc1fd00660a5c83480668dc7080c6e080e3201a137661d81b1054e0afc0438f4d000a3d2a23cc03903fa027c81482968637021c15286e284070afc03c847918760a9c06d8203072a090c0788fef198206cc01b809f0d4a1a847ea9007052e07f46f5804320223efc68e8155067e3e92101cc3b01b60a9c15f8203198206cc01b8f4c840730ec06d82a715f20afc3448b7b005e3fe40aa81750306019c68e8e590d2a1a5c34e854f200e3fdc347831b052e028c17784dd0406176478d4ff983ae00bc06d82a7057e0bac380900100ce05847e68d1c9d1f3ea40334afd81b60a9c04386e383fa3d2a1cac26516f50e4e1ca83930c8d153e0338fa91f4911e61dd8e5b1bd50eee18990aa82b31b8c37a407980f20c5c0ac8057077611e47478d8d1cd62bf462582c906a6072404281ff05361bdc7f58fc90e4e0db47fc8dcb036203640d186f90d5a153c15785ed20073fc43374ff99d1e07fc7f48ccf05920d4c18b829b0dea4014119824321363fbe078818100823efa7f4c1b3067911e623c838295ff1ee4391c77f0ab91ba6160824501b600e41588f4c88f30564126807902b21ba46c583bb18860cd406d8e71039202141608057062e3fa45c4802f0e461b9c7cf8fc11fee1a7480d86fd00d6019c22582f11fe605cc23c80a11d0a3a0c2138aff1f2f03e424f47239ce2310c19a8b8903aa0b0418b823300163fcc7f780db03920214160805702d61c8c7cb90a89fe707540d98fef999205d47e6c10902993d7e3a387b88e4700bc06d82c11e9a0ad40e48afb0e461a5434b869d212a1c847fb868f03420dac05082f10bda153c7e684751ebd1c8e391806a9fd303c40bd8fc79f8e37d47eec0431f853f1e06d82c103f60ac47e382329f9b0bc41b584750a9e1e2423046e982b20b041dd8079062e07fc3748c13054e3f3414b46e983fe0b043748fcd8dea40147dbc24d04653af68028fc48dd30a6c14b8353054e314a1ddc159201a0eec74786e91b19152e0ae8fa4877740340ac8079062e152c6c58e711712072412780df077637143cf8fe11a5633240238ebd02aa05e47428f8d1d063e5607780a69d7b0c5c3cf8f951a550eee73881c9010a0c5c8098cc902060eec0fd8df51cb701248374aff8aca3a1c2288e828e47112c1e183d31cf50eee8098cc90062037c12782c100ae08cc3738f9f0d3a406c225806b0d0a0e141dd8f411cf5152e0ac82c1201a015c03c8317010e152c3918b9d15fe363c6e6824f01be1e7c0df86991f8a34d466a8f9f00ba1a7480d844b1f2a05540bc806f1cb63af41f38eb28e4707fc16083171f6e093c5a583531fda0a6c7f587229f6f07fc16083171f8a1b9c3758f9f1fd61b7c389869d05360d4c5a58d7701be3fbc3cf81c31926340c7ca815502f201bc0f490b11b413e560848f950299152e18b8fb7173a093c7e28f9f0d3a404c2a58cd49f6f0c5c84d81ff05823f143738f9f1fd61a7414d83531696404c649854b82d642a21b3cfcd05350cf608186cc866b0cd431f833c8533194c1a6415980f20c5c6c28e3d1c6638dc1a982c902b230ec15382990dee1c9c7f641599b0a38f40e48e3305920d4c71b8079062e022c8068b7b01be056468e805d0a9637041b38fb70e4633047f5804702120a6c0fc81fd00563ca46f5454b9b0a07241a980eb0592152c7e6c6f70e4e0d9a357c05f0d5d1b2607386c89f6f06fc8574f9b81c63eda7c6c05320053d2e15f8f4a8df30b2437c4f29802e3ca27a6c0831fb91f260418f9a8f8b0b3c80547c381b23fa23e0c0411f851efe1608f4c8f7b07047e646cd85921b3214ac08705291eee22890508f6f0b0c17847b58112418a3d7c65f1fe5055e0e081568f4f018484247a580c2421a3cfc1c120a91e66041906a8f23197c7c6406b80a601aa033c05300cd01b6029806c80d3014c034406f80a601ba2e0c6610b8116fe33085be8b7b19842de45bb8cc216ea295c6630a55067e042819e8467015c11940a38106028a14bc087052d068604281a0834b02140d2409f8106027a204c0890811068e04281a2828b01540a244078112101a205c0890815028604180a08537021c14d440d81121032337c65f0cdd0d5e33283568a5f198c297452d8cc614b21afc66506bd0d76332835c86b719941ad43598cca0d62338c65f0ce10a66043829880ef017403b478f8f5e1e7a3c2c7af0f091d963d787648f131ef43d246cf8f7a1b3a343c7a70d0d1e063d387888e231e9c38846e38f4e1b8a35cc7a70d711cf63da905e8d031ed4340472d8f6a1cf238fc72d0e3d1c2639687088daf1cb436b477f8f021dfa3b7c7810edd1d9e3c087668ebb1e043ae47478f021d1a39dc7810e751b563c086d4871b1e641c6478d8f321e323c3c7990f0d1d163cc87448e731e6439c468d8f921a323c1c7c90f051cae39587908ea71cac3a947738f1e1dca389c78f0e251b7e3c786de8d0b1edc34247338f6e1cca334c7c50cd11ee63e186688f4b1eec33447a38f7219a23d0c7c10cd11e6e3df86688c731e9431c47498f4618e2397c7a10c711a363cd863888c31d24230438d8e5e0e32006c68d00191a2e345800c8d0f1a1c00646858d0a0032340c68100191aae06e80530d553fb61a981c905920d9a7f0c053037e037c0b3824f006206bc3554fc580ae41f27d2c10500aa3f127cec1bf1f39) (ReplayFast.packedGroup 6 0x8060068d8b01e21b1c37682008d8f010402186a599920c4c6fa46398d721a92100c00d0d8e310c1018d8b00f20d84845817b030234ac66480370366040c1268afb05820c847d286bd0d861adc7de8f9f025606840cf8233062212b41ab82010c711bb60e3803a8bcb016c225908701a63a0c17286e51d16160c7444461807e03c4190803b9f4634aa006c20303fe003415380db010e09347a5400d840600ec609824d08c205542f2800d02de0f1c5a545e582aa03ac8098c9302d60e545a54461840600ec60984610bca1b260e28da28d3305dc7e145e581c6093418d8d7f0092021c8068b4b0bca324c7e980ef1b3e3f847c6806700de368401a83e31b2634746cc45e581c60b0402b90a90d2a1a6c34e873d0dbe1a3c05381e905e203bc23d8d9e88c300ec6098d77040609343638b4b0dda396c6bf403b840601e401d86c908c205540af816918022bdc5f34461849a07fc071906915da06fc8428d4d16261a645f3804d15f23d3c0bc8c691f1a319c230803518b21794037869b0dbe07a42ab8c6a8bcb0f9c7968c5c88c3038c0df8f8d03fe021c7a582a90582015c03386950d2e1a6c34e90070e7a1b7c347829b03d20bc40cb85570bca1a143c483c908c13536126908503fe038c83481bf03be010c57c877518df05dc7a74af9849a07fc07190690582015c7dc81e508961b8434782f10c16179463782e50d461812364c03b040601e480686c902de093c0df80e315f2011c8168fd3017602fc0778ed31f1a3f84033806f006a0f8c6a681091ab63b560bc814c9ab73b547958ee29a9b35046a68d1d1ab53b4e6ac8ed31dee05e47a74ed3849e038c77c806700de00d41f38ed31e563b8277cc0e30d361b7c0f485571df140b612790329fc3038c04382c100ae40b257cc24f0dda06fc07180870582015c7f08cb90092029c0778ced205a2be2364c6c902aa057c0b48b3d15ee2c9a364c0e3049a0c6c5b58049010e06fc1608057014e03bc5df86c9178142fe1908fa488f30aac23c50bd9f3a42ee1838356a16f182c2d650b598ba161463642039b0a080c7194e5981de00b401a8e591d29338638a87a295f3035405f806f15f20f8c7958ce0a16300a41d850afa1021a72006c00d1aed42b62288ea2a157034c1728ea6a14f160c2c28ea720fa3a62843c4511d0d419e39e90668c731c7c31c508385ca181a840c68f05e11a8e2e7857b045500ee101824d001b080c0ff82bf00f2003406f803b0d46308c153802f052e1bd48008dd300cd41ae033802f1f9a42126eec38508960f247a08c5c8d470df403c403b801a01e401d86a31ba705ac655815502c2343c57bc1dd1f991a8e01d800d01be080c0ff82bf00f21bb46dc86a32066343c0ee810915ee03bc6ed8dd302f237741fc806f0d2a3f04119905f862e054a6e9c0ef1bb60424024814b062e3f147cf869d00ce01bc01a83f91ba642046ee4af78dda36e402480a68d97067c365829a8d4700ec00686ed1b72012457b80df040607fc02b82bf010e32ac08190a900621a5434b90070d021adc14b829b0aea0aa41aa905f0d45418e012822aa0bf0654053873d01de41466ed84511bbd00ee006820300f200ec809816b20a14166104822aa0a3037c18d8e5b19714106800806a99b711b4795403b8076396c37681d703fe0afc8198d1702ea32e485486951f8208cc18b906f0026054a01dce5b00752be606f90a900ce00d466d403b8dda075c0ff82bf202600ec65c90a90d2a3f04119831720b11bb606f82bf054a2be2006c20303fe021c00686ed2082308c15380db1e9541060aa904101aa036c5898fdd185e0c4c3448be6a08307fc043905120822c4a828c15501e23f748355041854e3d2a376c00d02aa1bb41e38b5a97673af437a46ed801a1aa480990408d5303ac1e5c15507290036101800d01aa036c8288c2316260f2c0218fa321090f2e06d81ff057e1bb461782970dea40141198317210a0c4c7d78be6807740cc68b831318fd003610181ff057e01e4828800d18462d6c15382970dea410c80286a904660c5c01d905f2066343c0ee8109029500ee611877520c632aa006c1ff00ae0afc043908316260a9c14b86f5208640143548233062e421c7d78b3d038e041480d83cb08962ecc7a08385071e003401d8ba6a10f2c4c85c9063164d420e34480f120d6010c7e1817b210a0a9c8415085a0663002841c1ff057e0a5c82186a9206631fc60080370366027a83ec2e520e711b4069506b83fe41a6043831b1e960a9c6175063806e027a828c20320a2011c8098b5b01d23f0c82fc17720a94146828900d16b53fee15f8ffb052d41568198d0ea0a34034820cb270626396c5b55033864213767e28fad1f490e5601f8fc28407080c6e084dd20660e5281cc7670e9140ce121826704b239746f58043206605547a8503381c606fc15f86e3187606c40f286db1fee3fac153900b813e001414b46e381d201ea29fc7690a7e14aa26ec2031b82038c3718b7b09ba014c07181bf057e021c0b7831b1bd601247fc8cc1201600d472480a701de395c727806f205b1a5434d869d0e7a1b7c34781e908f60bc2814d00100dd402e02980e3057e021c03386950d361a7439e86df0d1e029c0f482f101de11ec72b4ff9837e06bc01886aa9e9b03bc72cc43f0151393e1fc83e31cb2393c68ec4d1071e))) (q (q (ReplayFast.packedGroup 6 0x60412190331e9e34d26d1cc7f1fde090c84c8fc49a9b353469a4d93972232aa6c6cb911a1d356e37b8b270bcb1c9c2f24d4da06634be121807a989707fc16382970dea4014121896f863a3f12388c05d2121080e10180788db707240df8dcc8d5740340538b5b008e06bc5934203801a0b1c0ff820308e3314c1b3c35303920c741b34203a04e40345b58b9d048e1bfa03cc00d1b0a38cc1018b7b00f230ec3888d2f1b8206fc4b782d701ae00bc02980850d56079412186dd0db61b7c135825f20023fdc7de8e5d1bd601a404f80a108e21ac4165828f1cbe3e743118cc10602312c07d8e5688e3109c22584711cae03ec31384a09a5f00341bf871092df06c41bf8dc08e23080c5bd80791876035c7198d851c7a0b241a9896f15f21c446e04ccf81a2127a625c04d07de393c7244af9870200324b7c0791b0a30ec00681b1070237022f2cfed062e3ebc84c43bb8c4e129203cc20316f601e4006902704be37aa03cc00d04062dec6c283bb1b8217944b7803300f125be0df86aa833f0d4c1649095200e067c005829a8bcb03b40d78fd31981067e1a981c9033d0eee0069027077637aa101c00d1c66080c4b78c3b1b0a2be42f28dc097230b241a9871095f330ec1218e331fde330457c8afb86fe38f257ccfe903f207f46f58043044525be1018243001a03cc01f807a8407361471982031b82403461d800d0bcb179406c81b1037e1a9e01c82ab0443027c35386df03c905660fe829702b2088240cd0991fd91c460df90968df703cc7e14203801a0dfc10146a98bea034a2f2cf351bd50aee0798394840738cc6c2800d1c7a0d4c8068c3b040637ac13c804320220cd484c89b4840707f47f490a280f3409c6f5400d80f200346c686a902aa080c5c8816f02c205ac6e58d2f0bca333a101c1550406035415d8dcb02d21f0466742bb81aa055415d420382aa39ac80a8c4b0406372c0b4815f199e2bdc69742039c6e0b1c101815521151aa60068d8d1cd638dc03c86a91722426c8198d2f06fa372c0df86fb0632312a37dc0dd037e077437d80ef1d3e3fe47c68ccf1d42042476a46fb811603740df8085058e015c37d8e9f1cb202d40338ea70d2a1c4439e46fb81ba06fc0ee8085058e015c7fc90ad199e406c0848f9f20be3f12374c10902a502d60ee805d01691aa60068e371cd60b1c6c686a91b961ba41218255048e3a946ff80430dca3a7c03d807d01d2312c0d890ad01ca06fc04280570e7a3f8c36c8fd503ce42fc2ad8d2f02fe3a82374c00d0d52372c02d8e371cd6363403c90331a5e077437480d501b203946258e9f011600fc7e18177199e0c4c6ff86e5214e3a92374ce371b1a40cc6978dcb037e021416386e902ee05fc6678ea1020606bc57d8c4b08f237fc40c82030df520660bf8ea1017e03d403a8e9f12de0fac1ef8e951e563a6237dc177199e05fc7508afb189600dc0ee805b058e01ec13e8ea51a9a2be474c83e510321bea6a6c0570d5a1cf435b86d9214e04ac0f3850710312be62258af91a3b008c7a04afb80b60b1c02b808b01d22be439e86d903ce155c7514af983ba112c06982e51d4e1c4622f8ea28df7112c22e90aa8dd338dc6c690331a5e07746e582c7078e312c0d8820308f237fc7e180bf00fa09f475286c70b0a3a62363c3cf02991aa60068e3701e21aa412182471bfe1ae6021807a8d5303c40068e6b1c6e36348198d2f02f60aee3448fc3199e010c1898dfe840701040218ccf1bfe00ee0d98478801b01e4101800d0076055415d8b8902de05840b58dc51a5633242f2c1d71f99130e1c983b28577055415d8dc502d2057c6648af71a5511d60ee814c85771aa462180f102aa093415d8d2b1f8e03c40aa8317209a0c460098fc28577056c3448cc88077080c006824d1b1601e401d8dc5037e0aec5c4831118860c6601781b10d550c4602b82c1010a038c0df83111d061a947ca43119d0e114482442bb9b8a362c0df80e3049a0b041b08311217e34ac0ee82bb0d8e06c40f286e90dba1b846fa87110d1e0c647cd834d03f2422218ccd8b1b8a038c160824d062242fc69581bf0362079436e86b90db63fdc7de8057010a1b6439e86e10d1e0bc417582b508ea0c5c18c85e488eb06c40bb817f19923a140818037217a0284095871b08ea130c3a284328bcb362c6e281b1037e2bec0a580ff033e1186670835685770b0418890bf1a5607740df80e3010a015c621808b01d20aec2308177199206bc0f28f9b0db207ec39e85e51be911861e38c428577310c160824d062242fc69581bf01c60d8418c83c702ee33240d781e50db61b847de868f1f3a0bac17883570bb61c6c37d831305750c460df80e31f9e1b640f281b104034034621403b840600341268d8b058201e40eb820101aa039c06d80df1d06310c5c4808b007e118401d805b1f4a1b0c7cf823303f637d43728e890b061614745907d1cf5080603c8203001a362c1008af918860c440e58e86862309345c4802f00ce1a5c35b8ff70d2a425416090a11a56021402b83610e7a34740be81751d0a332408181b30342067c09580a1013e12b418884c30bba0d5c38d871d0e8a1dbc21984510a55347602b82c1010a09345c4802f00ce1a5439e844b214234ac0eb814d004e3d0473d845b1d0d2be600686ec95db0e3439746eda0de1a9602380490d49) (ReplayFast.packedGroup 6 0x2e740d0c353063a2ecc14d417799aa06bc6e641078bf219da005c107001a01e40bb800b1b16094c0d08c4306fe37140d1c1bf0631068607686a5014d002e0bb81071b1601e400682e71ce20b340e48253063a42840f28d2b0346310c01780670d2a1a5c84a8fc11fee08cc00582af013e068478a80a0855f06c47f98dc483470b34129831d034607960fd905b1f4e08ca0bbc00d06f605da0cac46d1e8105de0068107171201e40bb8247055d05de083800d171201e40ca800d020e01e46c58e7103ca05dc6fa8f53008609e4621831d01e60f546e281b10d7634ac1c6814912d505de18e82cd03f608cc3758f451f5634ac079831302ee33220f2c107188601e40068d8b05b23a2c738831d03920b34079808500ae0bcc1e18df500860f546e281b103ca1b8436c87290e7a17b41b543d5a0223fbc19a8cc9036625aa1e1c31d059a07ec11986eb1e8a3eac695831300ee33220cac19517110abe79a8df4832b39c40798d8b032a068e8138df4832b00fc18e82cd03f608cc3758f451f5634ac18986991991041e03c800d020e06540d183c31826094c0178af506c20b1c0ff80670d2a3f048038fc505360a5c1848359055e33821e1c25303460f0c1bf86c91aed0f0e076808b05ae0f54163808700ae3f0439e8fc508960c841e48d028347068c1bf81cb037e377a1d1cde10b1237520d1c25303460b1c043805706fe0e8c05d80fb08e60f0c01780311846319c5f38f8d18d205e48358c6b0d2a114439e43c383fe0b1c1e1829b010e015c03386950d361cf436f9051063207940cb8ddd0d010e8e16b82c707461a547e08fc5062e11cc0ee8057010e1cf422583c90d17007c0a94473858e421418c84728747019c03783a3006a00bc62c868b18da09ec112468b87d20fec62e8f2d18cd0e8e82d8067005e30ba0d1c37f04a60b5c04580ed058e015c04383a30d2a1cf422583c91f9e11cc2598ff9034512ce0768fd288e7428468743c980ba077406943a384a603b41d14195820e065400680790792363c1298c13005e019c34a8fc112dd0f5634a905b204e35fa1e4cd8f04a603b418e8fc51f3e1a741d1c067005a029a0cac10700f20b1c0438057001a065407680f701f61b6c1d18c531d7600bc12980670d2a1cf42288ebe87471b6c16381ff06a60a6c12983c2832b041c03c82530329079e34f87530919066e6178fe9197106560838079058e07fc0438057001a1a2c0f381c90db60f24629802f00ce1a5434b8fc1200e3fdc35b8fc505360a5c18b819503360aac7d780a10d02382466a8427070a04ac26083a31d5e0ed602883b48793072436d901319aa0c4c72d8e0883cf003403c81070d160b1c0ff808700ae0f241e1829b0cca0d4c1aa8c53005e019c34a86970d363f0439e8ff70d6e1b7c7e2844b062e0f5466a8faf1b9a06c405081e7084e154c2398ebb094618943138ec30b063b021ead09509650f0e163808700ae1bd47f590010d5a019c037844b006a00bc1e18c591e5631721e4c00d00f2041c34586a1079237347fc8fd319a90f2602e82c703fe021c02b901319aa040c01880670d2a1cf4340844b070a0f241ea8eb28d430b1c0ff808700ae0d4c14d86f51fd6409c80086ad20b6019c037844b006a0f0c7078f2b1c2d12ce08181b30d020684050812b0aea0f2425983a315d91a2e16381ff0d4234d41a9829b0dea400482d80671a2e00bc34546a1858e4282345d0271801041e006837b020d1a162fe86768a7f0c840a244af86fe35da1c6c05b04f22034069897b060217d42e64203802201ea0d1d0bf18fd067e2f985cc82ef010434c4157848e36e2083c079058e07fc0438057001a041c07980ed01ee03ec5a58b9d16b62c4c36d8bbf06a606c436086cb0536067c0f380031fd61a8435684730141041e03c82c7010e015c00681071b1e2d2c0bb8d770386403460981571a06068c18e81e50dba1b8436c86df200a1ca439e8fc506d6112c12a866b0f8a36946d386231e5d068e0da8c93008231ba0abd00d182605dc6bb81c315ea0b1c0ff808700ae0c8c0d18c93006e06d40ab81010d7a3d143458ff70d6e3fac358900b014204ac15783a3095e15d41e4838d0f41068e191900d182605dc6bb81c3058e021c02b8041034635fc7a981851b42080c12a8da50dca1e9c6cf8d990ab6113c82342039f8a1bac36f871303d213f41a641a3858e07fc15582970dea40146978fc482ef0b1c0ff900d1826068c681817b1ea635fc155817683470b1c0ff8323039a068c6498fef048609e47e28d7f0dce0aac7f5829683470b1c0ff808700ae00dc08081450d7a3d1434286b1070a112c1e48f411b3105de1238297063a2eca083c079058e07fc0438057001a080c6a686db1ab605dc5748b9d16b60d4c36686f90d820a6c08382af03ce1bdc7f58fc90d5a1e8c29f81a282ef0b1c23c81771e6a38220bbc2c708f207fc7f490451b1a364c0bb8f53172236e26adc093058e07fc0d8877516b63734020835305361bd47ea8fab1a1e40ac0bb81309a9b0b1c0ff8dff1a9a2e741a98fe91ab60a6a6a6c2c708f238dc7048279008640446a64e3d85b2188c1804e37858e07fc1a986cd1fd2411414d80ff0dea40146d1817b209a3d4c18b8cb91f8a090c7f74dff81260b1c0ff81b31b962e7485c85e586a60a6c2f286f69b9740ec66a80411fde)) (q (ReplayFast.packedGroup 6 0x3c5a636c5950b362a2a3e3c7c70f51229645283a5112931ae216842917c531a62b98a4498cf407c2964c5d81f203ac5f44c599aaa355c2c18d1a98a716dc0064c4d87f20fbc6a24c4b8efe1ee2611c5b70be1304e04782dd01a52f06080810517a90a5e15f81fd054a0a5a5d9c0d1017e2e7611d801500f52e4630a82f097130764088815296f70b54139830096d7077c2af4b5b863e34825a5c4ab09e6131a57cc4ab15f12cf62a386730abe2bee3bf87d095f313cc33984c70eb21f3257bc51b0ad104ee08581a6826b04ec009813495eb1b3c3bc4aed896a134a574c5150f89206626983b78c7a196a1d6c3ad002e0eda406c43d09391f1625a84d48eeb12d426c47338a8e19ba397c2fb0c551be617d86308def106429c46f3892a15ba376c4c70db71d743dc46cd883214ca365c6d50f711b263ab85470d831de42ae46bd8dae06e235dc4ad1ef61db235bc7330e991ab625a85328d57076c0d346a5893615aa350c5fb01a51a661be856a8d0f049c0dc45e583b600ea2bdc78d0f4112be08b81a688f30b7478b44738cca1e8c183871506b911c6811865487ab0c1c1ae43cb85ba405a1e1c08908b21cf21dfc08b01d6034a1cdc01304450e562c687870e5d0db61a9836c871b1084212839108910e161c681c707090e361c68cff039e36421c6c1cd0392074468343858396072469c433d81c2035c06f8c4c863300d406f826907ea01aa157c2af1d360fcc74942af87ba0f9c74b40a9807e02a20dfc111209906860ec8111034d066e13d904a82ef0c7c0a2415781e601140ab41598216040e0e981a68077069c0d481190a65003615281fd1ff5002e006800b0076040c5c4838102de3712081c15501e60e046e281690f82332203bc08500ae0b340e48fa08077002c0aa800d00ee00ec0ac80dd01ae040c6bb838d02c206846878af71b99040e0818c13202605ac64941038206404c0d081be82b300ec06a800b02aa05dc0ac8b4b1aee03641ca8c1282b305dc01d807700160554006815903360e145ad419b8076035400581550f8105660aa83191ea603540aa8fc3007e0f540cd80d902b105de0bb82af0d122d2a157c39b02ef002c0aa800d055e2d2c6498f5302ed0abe01d80d500ee002c006837f058e05541578f5300fe090c19e439b80ee00341bf8689055d00ee005803b15f20e6c0b78d7687372be401d800b0736002c03b803b15f205bc0d08dcc874715ec859439b82de374a1c6c16b02de32aa15dc57d0c8d068612981a082070dfc163810302d6335201dc0770016055401d82bb16962d6c18c8385855e057c57b8b3c86332d6c0b48b26857700340798077001605543e082ba83430b1c0d042bb857635dc0b48c92857705547a980f3058e0f2c3ba819b08f232e40b48db883372f9c0b48c22807701dc16381ff001600340cd82bb00762d2c1bf82ae807700ec649815b02da340c6d085651e79066e0068077058e07fc0cd82bb8d120aec5a542af858e07fc15742bb86fe17945ce419b801a01dc0ff805700160aec0cd8b4b17820dfc0e5845100f22e720cdc00d001605547a9819b02ee324a0cdc00d001601dc01dc1551ea60c641bf82c7067a0f0c0cd8c53007638220cdc1ff048e066a18cc0f707950aee0aa8bbf19da3d4c1898e1e80ef002c03b8b7b15f205bc6e0420187360e643234077801a002c0aa80f30f8201da03cc08705920d4c80440778016330403b81691b8101de006800b02aa3d4c6f58cc11b0a07f403b8c3b1fd22bea03bc1550575002e005807700f22e2406e80d71b8a1bb462140b586463eac7d6823280f301dc0058af91b8a036410040778016003403b80dd00f20e046bb4079801601dc06b80dd016201e400680b50632308a1b3c2531f890c6608181bf86fe314a081c253034102d600580d51fa6002c03b8079001a040c12982d70116038406e80d506fe376c82a81dd016a1e941d14103801601dc07080dd00f207fc05780b100ae003457c8dcd1956376c1a9810300620a6c37a90010d0e409c1c28db9049201b41df8f0b1ba901de0058079001a01dc5a581bf1b1e403460980d9095d06fe0df900d182603646bb81811fde3d4c6bf82ab189506fe6498f3502ef0c4c6bf4077801a0dec03b4159862636e20abc27f00f501de005807902ae05640bb847300ee2c4c06c8b5a82ef055c03c81ff001602c4157804701aa01dc69790330d3234d203bc1ff016203541a9829b0dea1bdc802872712de090c03b881882b306fc0ab800d00f207fc00580b102ee0564157c3671739056605881811fde3d4c12182af18a6382401c82ab02b10abe7f78243023a07fc1a9904505361bd48028da31f8a0c5c7d74177823a372c0bb41bf82ae047403c81ff001602c400681bf1ab611c400680790016055c05880d5023a1aac0dfcdff1b962c4c0bbc319071a06fa0abc07903fe002c058800d02ae05dc3798cd51e6a0aba239cc5301b237321eaccab01b22f9a19ec1a119aa0abe1898e08834307fc0d04177973a0cf4593415782ee0abc3ba9027078606bc0ab43c3848e32e2157c177048607fc6ff82af071a2c4c6299011048e010c0cd438d8486409c1c6824716d50e3601f9010855f07fc18c900d18a60abc600431983fe2e7459e82af86a63eac80e829a82ef0abc0ff81a102ed0abe0df8dff201a1bfc62941bf83fe) (ReplayFast.packedGroup 6 0x162477f47e98fd214642788b9510b223243fd84f1180a0f14464805f00ba025c44e836310e530161b083c5113a300c44747fb80c2017c02e8d53064239523f4c8c909e21fec4058b950fce1fa41b08c028fd3017c02e809706c61fa2601cf790e471c8c3e84b958c961962469c24517291fbe4698f668fb31fbc3ec4bfd878a1fb247fc8ff06820cfc3ef48ff8fce0d1441848c98c92196433d88c911fd216642b886111ca21625fac3c510652fce02f8bf304ca097c6f34bf380be016c5ba825916c12e5e007801b04512cc659883c51072018402d824d04a62e3a598c06100b620cc1268253172e16245c748ff86e6219247bd0391f0123962558f810aba234e3b087769193017c02e86771052398c1908d5e9053032c05c88289183017c02e8373066922d613f807e9163005411c48ab82c2427a450c6410c8a085a44fc17f0299224e2698136911341043a7487d808a01f2434cf431e81217e1c8841c90a7070c7da48518c9a19e2425c26705e1212629481a4908f01540e7901a905f0e7c3234827802a04c2411c0b9016e0e44027802a82eb05d40a64821809e0ec2407c1f5101d207623585c3073e107a1c6c38d08890d760cc835c9037064c1ac480f892e15aa3fec7f9120a04944cc47f98242049c4a347d98fb2049c3f847ef8242049440d47e580ba053400f80d28d17017c11d802101a5151648b809d11fd026e04e809a899319341b9867a88c3075c60943bd8832111a147c5dd013a1e843a28438813706ec7ba84c88133145c3e240818a32196a005c87d0d1621a40408461077a002c04d865b10420264428409b901e024400f8011011a145428d8133108e1f942558123027e363c63b8c7f0a5214dc42440998b661a2c06280c301821924304837910a617ac1b18d3d06423912005c827077a1a2c06180c1011a151429381990016196c324882106f2026c04c82930a9a23da04cc08f011a360c18e8d88801702340458bf3013a007c008808f0a2a146c099828f0aca026c0058d5511561fbc149813f19f9002e05b80111f860244011808f011a16cc6d1800b07661fbc09f80988a8b1ff42a28293103a208432d85151b461fe2410c091011e36e23fcc68b0116007c008851b02663294458889f0ff20274091813f17a52076048808d0a6e23223fecca506c2217c3eec6490cf515161de83090d16030c060808f06ae1c643ac854506f21924652865b0a2a146c45887f90faf048c6c845459c5e0c8469444619b4a23ca1e0cd8b1b4502066d2808111e50ebe184836308c10a4672583211a850a3e046808b17e635fc1908d9f18ed065e23f861a8133022c0468095113e22242948b311a0a0fbc6804095812a300c2148bfc812b10b42178d42810321a434580c3018200840468ca5010219241208379012a026c04b836310be066441740979a720c847204095812a23042a388d2812b14f42a688e4810303140608ca510d21a2c05b80230022023432d83bd012e14647a08fc303ee0ebc1e0813f0fba0204411853d104102060e58091011602040478199032e21243eb88c10a8a07846858bf51a1e34341478291012a02641c58fba8fbb33ec0b78b3087831fe429e87fc875f023404d83af0fba1fe21d7c13f1a2205bc5a14097877a3294434868b011a025c40e88b5116214f40cc809b9a0e0c846c340978d1621a465283af0cb20ef432d84f109560f0404b8da30135025e29e854711a619dc42580910116008c00883b30886025a425c0c5016e20a631084a487830c2434580c3018202dc045808f011a0f0442583211b0e38d418f8293054e0aac72088291c7237bc1bc8c1d04f60c02425c4ab0cca02dc048808f011a13ac6838d2d0ec60a4c15382ab0f3a20a46988d190ae2174413d8e3c878330141908c3c877b030c0108240875f0c24046884b101e211c4248199095a14f42968d07063e356c3b8409b912619946e288a1074a323204bc8a9018a02dc045808100460044047808d1e82127c1d78897074a11f46ca8d431cee3b2462d81c7020a01541478291077a0f0404d80971f753736625855e9b47024404580230022368a5f9cbf3064230226e5c75d0e9137162ee88a89b8306647b14db98c76173a6d3c3b109b136961a188689b470ecc2234da1993a06c45ec46bd8d7a19a26cfc1b519f53666048808b092a1112652c091011a14da414cca51051364e25684c69b1702440468d8a9b2312ac27c84c69b1f04fc27c812309d63dbc2634d2b852610146958e709b1b10146fa4d2b9a560c8c71947098e121d7a6c5c4b50a71361601780669aff022c0468d6f191606d46044d718f421a4430d435d8bae0a4c1ae85bd1a9b1e3438d47978f2e1e8242fc8d306c6217a2bdc57b0b7932960cc88c8983b0244047819e88c319942304c0d981a353465281b3183930366068d709aef17643dc4d5b8e3e0d626abc5410a591a4e34984c6982b06d40d78c149aab02440458444991b1b6c262468b81821a2a606cc8d036a30326a6c1af03622f826a2c2db041a08ea69acfa9028934be16a820504da08ea690c63509d1346e32f85d70bd6345e3c487cb0ce111862eb829308c1084e10982150c8d340e3b587790abd33fe04382bf2035338610282710475335604484570e79332616681d11fc533060eb80d2997311b41e94c938c4e11942504c6f85a6)))) (q (q (q (ReplayFast.packedGroup 6 0x118c7424ee3824e1bb276ac4ab0dd93b4e2a38dcc9d87188433b4ec188c6129275fc4630acd3a562f58e948a5715342954ebb884a118c2244eb383c2312a71ac091005604c471a44a78abe129c32a4eaf8686291a753c0d108491b063b586c09d4b009c00b81369d47168432a4ea18bc616543c84e9f81f2129274cc48318953a562a68e949d2f178c3374ab98bc62ae274ac3c51de9241e0938125120d3a2e26284e907ae1572744c0e720cd3a1e2488e8588d618ba6f0cde1031d162e1e2858a8b8315cc2f585c09d07049c5a54e7b88de1122548c5e3152139c62b3856b1cd707cc2904e698bc619c2733c2df0c5d398e1a18a409cbf16146c14e5d8cbe11c272dc7ab0ca924261a18349068e242272cc1df07051af609386bc80f3072403c409f81c6027a455c2531155212e161884a9caf039c5c84cc980ae33221b6c2c906d902d616680b49c9f0b0482e4e4981ea1f023dfc0df0f7d36962378da4814700e40514cfb87d233ea424c1cb1091324e07d8c92833703ec0cd4177839a05da722c1671ff10a5616482948f7703943dd47b781c61eda3dac4550f6937d61378df4844f01441134407889a101a6b4c1871ad1356e16a8d5a814300dc050417583aa05d25bdc0f316f5390617182408f4f03cc3d3479981ae1e62371c5dd109d00fe01f86e28de30b6c3784e39809208aa71bc421083e12d471ac39109b138ce042808707a938be0928d909c3f0dcc4284e1785aa08fa707c2050479382619a886e9bff191419d4df5808640fa6f5c26d1f1d37860a886e90321377e07780aa9bbb0a947f24ddb88d60b7c2e386049bab07ec12382329ba7013409c4db98eae131a0b6c16d163136961f18d0693a3178c83645998b2a16644e84d9f94ee049c4ca4d8f824e2be26c4cc6d151903a60fd82cd046502a607480a8844f09ec10382269b0f12d429a4d839e2619ba203c3890852101a353c0b3016206c43534d7f841a3d526bac1190a6206b26b4c0f100fd357e0b780dd00cd356e13a823e807b00f41f683a69a7b15e420b85c89a6325e410e8980873f024402e83330656083c323839f0055180e10282408c03180406886029a5b18ec3208275041e34a616a823a9a1f012c0534b2b965605846414d0d808a3f0a685c68f05d522d607988b499ff005c7a048b389ee13f4459409f836a027a625cc4b0ac5088681a904319fd03660da80d90441027e158809e9a0f341c1f783f51dd1341e76483fb1d9d02860da80d9014134160638019034d04ae01b80d902552d765ab8b5d07ae2d62680c3d7167d33ee1f08cfa99fb006400781390a2e04c2051c2b101452efe2f1858a83cb09240f248b7977e10bc58a48a5914a22da67dc3db1751234e4698b828f8702143e14c8d859a41c2610c02f1f952d2600e800f076504ae0da812a96372c6c6ba81b318412c6e0da81af18212c2631b84e8960f10642e4488f8716101a31cc639163a2c140d88b1a8c7318e458481b3169118e60da81af160d04ae05086390255222e324865890b31dfc5a5855f023a20d60ef81888777216441a83bb0a321ffa1ddc8350776047446a84f1112a223c45b481589563e021ddc81507760074007888b076631da447c4ab1f023dbc5a5488b902a216441a84f100ba016c3f6888f111606240ef8f7c902b21641dd8c8d19f620541dd806100be007400783e307de0ecc7234cfb80620384328806100ba0074007825300ce1a6c389834d06420ecc40a83e307de34fa646cc8d102b222c0938814991b323402d801d001e0ecc5d64c8d8776018402d83d71771216600c800f02aa216409b8bf597ea218263bc06118ee31fe1f183ef19b131de030805b180b2c941eb8b2290c3017402d8c0490b3017441a805f10b20cd41b088c109e20eec430888f113a19cc3e8877f1f0e2052430cc7900ba016c1f183d716862eb40ad84d11659216641a83bb00c2017463f886110b20f8c1f7816b02c231f42688d3e90c32184646885690c331dc0aa83bb10c2120c646886b0b4e23fa646c13f00ba016c5a1486180c2017402d8861027e0f1459d4c7f906a055428f4c77972a31fc63b4bcf80c2016c5e78ef307f62ee263fc3bb00b631e45e7c3e307c22f3a63cc06100ba016c5dc81611aa531de030805f00ba215c09f8d231aa616146b448598682215a41ac8350776018402f805d00b62f2c6b28e651dda0c841f18f7f10ad20d663b8859106a13ec41948598776196c06580c90c9219742d386070fd221641fc88990bc6227263bc06100be017463b8e5509c6348a63bc2530fd3018402e805b18ed0eee3f4806100ba016c1dd8c7797962d0c2718bb887771fa41dd865a90b3018402e8f031dea138c6b543bb8fd2192c324865d077631dc2d3885898ef20cc41883c50ff50eee06580b900be094c1328e63077638e2602cb31180a05a461ec15f1631301602e8b3100b62cce599815b16392cc60b7816b02c231e23f4c7e902aa01745fa8b3102c205bc6884bf5818e02e40fb4b3180ba016c5a1815f16bd23261bc838290e721cc7338e550b0239a2439c8731de6160c77a48738b0a162478247e98fd22324030805f00b621642d388731cc62e0472a86271c7209945fa48738fd2232442c85a710e620a43138b3090e7018402d8bc51dce094c5fa48598196032405c806100be12943038e631dce) (ReplayFast.packedGroup 6 0x19362e5828d07a9027e42a91150c9a445c04f8899068e193a44cc8d1113a12c48448f848c9f2354328864f106720441b087c70b2620cc5e78c029067017c02d88331d420a2417d889890ab235427e809e9023017c02e83348c9b027c46a911b0c7a44343268e550f561dac1a1885d10aa3704408511b89fa235288bc8d5013e445c326853d0686445442e47e786860d243f35119860e0d62781cf03036d397e02e805b031a063c0ac85349cab3e141a1885690b3162472f409fa23a395488c88590c9a21bc04f88bb11aa447c255911b16961d543b0832109d9447e88e8e552232027c030805f0a3a394a88ed119078a226a42cc8d51caa446447e910b1176027c030805f223a3994776911f0f9621643ab8e2f1011447e2c4866ea23b395488c851ca237049c415485980ba016c3e587d10eae216288cc3bb0c92445e47091158c7a4432889c3dd1db5238646a854711c144462a3880aa21f151c44e510b8a8e23f272ad10f11aa442c47e889b078a31e62a38c790a8e018402f805d00b61fec6a98bb91caa21bc1298335069a0d84386867311023f3c7e087cb1f4a3f1438b83d4a21f2354324864d113621bc1e287fb0c9218f429e88cb221b341429a510b91aa018402f805d0776192c88383410a8e227440583c509f6146472983211aa1442609d8534a20f151c438510580be0174691c31f063a348a810c50f20423e12881c13903194406321863b0675395e33283070d19237e00c800f02711a4e349865491671d5c7ac409f916622ec27988de806f00dc04f4e4f858a395a1b6c1c906d9036e1908e4e8147036c0514a698cbe29a20bac10902e943fe3258f0e8e07015438150fd863a03a2425c2c320361a3c4254f5787de00d403441339eae04ca87dc6490cee0b943ee50f98c923c3a87bc0f9201d43d60fa90f08d4317e435050f3895a048c2638f751f0543c61bb837501a543be28b8f12a1db0bcc1c147c78f8e195286fc5411ef141460a3833a9ebf0b8c3154e6d8c8618ec19c4e03896a12e40d64df98a8e2bfa627c29308e529a6332866114d110ce23e9051086618cc7af4c458122437a619cc331cda313c1558e02986730cc15282b1188930ce61982a71bf10b4e16982a0a1d70b4c16c85caa1d30b4c14e50e785260d5a835c0bb20d543960ec814c96572cac0b5815b1681438e0ec8111029543860ed81ac873700941cd50df872200aa86ec3470692245286dc11502a511d619d8475066d4366170823aa1af0b9430450d59d0a1082864c631219218aa869c33b21a3045432350cf8b9e17dc14e50c78616431a866d0cb0c5d3d360258f4ca19702f405f8608a11342247c050c988ce127a863c30d00554316171823a91c3238429e88d0a18712c42a68f80a183191419b50bd8a8e15344a749538a7a254a85cc64b21710436086810f0c8d42e6186833694370c1c1828a1a80f307fc03c4a7b94f613d485c4a7b929a140c53d50b989f224fa859c4bb083d252e71e8f72927b252c27c893ca15b12b43b4494b9296140c53c493d89ea24f259ccd4316720f8c69f50ab867e0d0448943b7876e1352854c2071c71429e1c783d0a1470a247ee82828b1717842c547698ed21e8a850c6370cdd319e2a684b118ce19ba84fc497091e034a7f9c3431fe5426e1a18a3aa133047426a50978c323fd2848c3a909b118de80c84ea8a5b18dc2964221857e0882844c7610f51421e1828748a10b0d044ae507d89fe340e6818f08a0e712046254a0d941a174c2eb8a0ea0e301848394ef5805212fa54fcef5153d41b61008f40a0d7033c24f5069822a053a3f7c7ef0ab9419e06784a29e7b1de43e58f3c8ed31da429646c98a0e1b247ad505d8a3e197279ec5471e7941562a38e968f271e0c3c94731874a3d6a340c5df0ced0e9e3408731074d414628383a508fa131421987450eb5355e2568d569557198c3308aaa955f0d0c5124a7594ea13cc27e905094eb29d427b905494eb2abc2808a74a0ab13d4542505189f629e2824c14d06691b067b1853d0d81411e2358f4ea08b15cc2f085bca0830d841c1503b85ce0e0a75dcebb088d40e622380ef094940d64378341101140b61c8841ea0470d0c811502b8a321972813c54709fa1c8e391866e8447151c27e8d828413082411150238692249a295c4b10a55407e28785a11cb94076240809d086940562a38f86a01707846e644238722108a804c4e90eca1db2506cadd0bb628327fec1e1036d3fee076862e9ff303447fe4ff3869224a27f7c343068e26fa1f8c47d0ab90f961fb83f107ca3b22410c4b510413fa680984489fcb175c4c0482189a61f141c888209fc313c426a478b863a1e2c3c2858c9fa712d47e3c0511f73013426c4fb58b4e0bec1414faf8686292a79ec66f1e7a15727d5c5eb0cdd3e9e2738bec9f47192c19b4fa18c7a19ea7cec5730bd6162a745c77f0ece1d7425585471d153e6e11b83349f1f18f432c4f7d9efa1ee27c6c12512013df63ae8e2e9ef70bec3174f6f892a15aa7b3c64b1dfd3d5624a85669e9f192433b4f4b8b4e222a79ec46f0bbe18a278ac04901593c4e0f985689e0b12ac263482f873a20ba2ddc7a10f1a16ea781c1930a693bfe2d386588b7715cc2f585ba886f027421b4ef988de18c277bc46b01a52a7e50685dd153d3bd62eb85d5140d3bce31e85349d0b)) (q (ReplayFast.packedGroup 6 0xe042b55139860e15cc1ae513583e60e0a6d0d1350b36225a6b6c4ab09ee131a683c2ab054e32d221cc09d087132762c983e91a0d32466d08c88983330646b681b31939306e12b826904c6379a58dc1b318352c3e58d8c90961b2c3489c8b0b054a2c3a89cc2a705562d9289bc0b7040544d60058593172a23ca5c2c091011e173a5b1c4d107652c365868b6305622e12899c029004e0c3a898c4bb0a6534b66a28d2d0b9540f62ac81c503d11e6681e8798a25f11b4388512d941608744ef512b868e2442894c5090a1e2ab2893c14b217b009412042f585ea08dc1444953a17a254c4ae4b6b81ce2daa892c65f06c6345a891c1d320ed0436086802aa2430cdc19d81dd21a6053288fcb6d07ce3862858c015216138ee02380ac8b17165c2c548d39c76234c5b94e3b9c76093c1248e069c7737c412d8e3aa23b014c02a80591675446e72f825b1d652146435837310a20e0c0f886a08c6f12ac339854709e618da88bc04f09a544567ac8f7189563dc2888c36306120d5a887c10b021e14d2886c1b5035e3022860c63d2181275627885930ca619744ea510b8cf61802883c2df053d441623283d2a207440c133826104aa379a881d103048e096471d51039c0e09346f850eda1e219ea872c5a70cb935ce2b380f90ad1307e6b981b3035e307a6b9cc0f036a35ca648cc9117c9322e6458bdaa11309cc5e7507f81ea3c2c011801701a601ec1b790ec993f323c0d88ca6992332a40d88c909917322c0d88c9ea0cb2f6c82bc58917c932c66588bef036232622ccd0570b3135f60da81b31af9415e2ce859513cd168e10e89fa8b3327a457185a30b31397e0198e5ea05b09a40375021804a3c7a7ebc02502613e660aa814c9f0b084c14e4ebf84263c7a759d05705d539967ea81769cbf096c0334e5986c2396272ac5db1401382605d80cf0941374628b81909b57118c8164d6587c631f263cc1a711f3004c47c4c3d82d2077c5988c3c97eb01448588880979f0cb41c14b6b858a3e6472748fd97be2f6418d8bdc91f3009c1d848e18052009c187839291ab070483f814491a30afc17848cb81ea01fa464c0132021231610682db047122f608890e4917705440a780bb06212296084814e913b0b8c11f489b9d7e14ca44cc53d0abd22162268488910301441154871895613dc34945f59d0a17d42e4486b83d621961b8838290bb1e1c3e74859972a1acc141485780a2311241cc7790f961574308866e90671994759483183a6023407c8fd6905b014c83247e9841e08f21b3c26f040a08e201ec42900790a861908366842b023c16d80d284230a8414e82150b91032e2f9862a813f1fa404f8211118221bc19f884107761fa404f8211118221bc47c88d5019602e4030805f00ba226c252848310710eee02f805b001e006c41642118fd20eec46a8343068e08422a4c5f30b95084602f805b001e006c460883110ae1524108886b105b0bec11582809053077c8104549818e006429e885d034e361a1ddc09f0fea017402d8019001e20ca04fc09f0fd21fd479b851911163d3c41688950cf60eec19f886487770eec46a88290a9120e61e28d4f064239422a4c53d0196032400e800f0766152443888390b4e18122a4c54900c2017c02e805b1672216427385591c8e2e946e880db06fe3a4a438c8a51ec2231242cc06100ba016c59c84e71d91215628c8f3690671474881482d91821fa240dc7570e6d1fd63f488d511821f9c416834110120eec79b853d10361fd2416c8d510de0eec79b853d10ba206e40d851e8ff7037c03547e98ff61fa4416834911aa13c402f805d00b620cc19a885510160df40c4485586c2235432884f10a8e19cc3e8877f0a46017402d8b6b031120ce1a1805d00b6441c3f3818903be157c3bd87ad1ca920b63fd87e9013e0d0c46a84f100c2017c02e805b106621c419d88850c8a341444e882d0a6a238446881991b3a2d3c1f186c090670d0c1a3854710661f9c418818310aa21ac108885690ab032406382fb119120ce2a384f110651fee42a87fb02aa2fd242ac7fb02aa2152415c34110dd1fee3f4809f11aa017c02e889910b20eec47e87fb10de0cd419d83610c8a19cc44087cb1a0a1c5c29a91191056066446547fb91fa0474278805b0ff622f445d84d11136441460183e307ae2eb245ec8fd220a2be242cc8590fd2226446a8019001e442c28c8138913321643f484f111aa017c02e805b0312077c44c88fd2216157c3bb8f110ce60d848828e089133017402d81890fd223541dd85190a8e443c45e854703be018402e805b105a049c5a5875f0dae06dc0dd88991632139c592489980c2017406b802f11320f1463e489980c2017c2738cbf04a60c842a74859979e23523f4c8d500ba016c3f4818d10b222645e7c80922220eea44cc4ff1655216602e805b031a018402f84fd1656202c8888eed10b239923f4c8df1132027c46a87e909fa13fc47e808110151fa646f8899013e235402f805d179e1fa47328d651f0a0c8440588710676341441686451cbe22146d5819911a12f3e40d88e0913300640078139103623841dd80c711aa00645e788cb105606b463c889909c636ac0cc88809133017444c8d649f0b13fc0b08d64979f235427e805f1cca018442c8eec913313ec44d48558032003c098481b896a4432327c3091035) (ReplayFast.packedGroup 6 0x90c802873501d22f6c1e68f0b04ee2f9c5f48bef071200f28d6c2c306d619b48cac19517e145d623680f1011e0b7c3888bd311922fb25d9cf1717b123262708beb0ddf3cec2a1c0170329122e245807797ca23245f8917500ed122e02d80f108c22f747998bd9091609fc5ef82c703f6090c11781d7235a08cc3738feb052e46bc5f885b722b1122e02d80f103ae08bc03d8011002e034c1728bf11e824192203c40717b609dc5d9440788d22f9c2328be90896016c07881d7235e2fc42038bdf0f4e055c13f914f2329101e16780f11e662f640fd822f00ae2f9c0448bed17d20934073861523622f8c63591ad04661b9c37790050e7e1d4c7f184070a86122a8d8cbd903f608bc0788d0d02f646b45e982331f3e211a8d7c2e5032a11b401180d2a35b0c5c0788bdb06420c465e9904d02f60c42744c6151d1126b6152825b135946ae0e081c3234f2f4c868c32d17c11ef608990d0859303ec5f4918f01aa03cc58280f717ae469c5ed8087017e02f47d38be522f608ec12082430f7a0b245f091a9864e0cbc83651a783820b1c45551a582aa05740a58bd2a2fb139c8be51a3839e072c0e28bd317aa2f5c0df914916093cc62288f30a34316cc14f51959ad22f8c2218c6b17d6272e1f589caa29f010c8a7515f84863ccc03d8bd9002e40a41238bdaa0532ecc7a04d7f80b603cc069461d862e0cb48af8bd2828f0f145f684df17d605f45eb81c51f82461c18b815500a603540a38be1065a2f6c129806f0d3e1d4c30e873d001208ca30ec0d5017e02ec05c8aeb058241e41678be90ab21eec24385d90f121e542c2861c828f07148c3814702aa014c06a80bb2346465439e8bdf059a0b4407d8bdb17e22fa46bf855917ce07a48cf86dd234240a28d1c08523314686121825f17b240fe028903ea33f03ec5f480f717ae03545f18c6b1eae0fbc34f8753090e46762ac8beca33744145f2519583860b0c39e4d7f865a2f84171832b0666461c0a3814900ba0c5c048846b01a603548ca8beb02fa2f5c8cd8d7f17b9466e0e1808705921ac43938fed2333069c5ea5197810e0b247f1519581aa11ac048806305c60554278819101ee2f7c161826507261a6c34e87130d1e0a641788bef0c16376c3028ce1232316cc47e5187a32244148c3518b82fe462a8c9c45b08ae463283cc2c1058e2f7c83c8bdca31705ec8c7918b17d146465f4918f889e11348c6d15917c9462e0c8814900ba112c83f9187a2ea2f921c9c05f1cbe019c5ec802d040a00d4015839317c546061e2918723022f7a8c4c32d17b5461e237840302ae110c63580f304fe3ccc03d89cb17b200541238d2917b5460622680e500b202248c28bed038a156427384df0e7a1ac45e98beb0e961dcc0bf87bb230222f43058615017a02fc5ea8bf10c0e14a43358550a30b0af415f82c117ba2f6c106827704753efe160844f00b2039c05f846b17da2f9c0448fbf17ae07142ac873d0db21d2c8c083d717c634348c1c15503d14606227848718d6139c26f8d0d17a605fc5f54fbf9f7e45962c28beea293459402c8bdf01ce096c019806b0d2a3f048a48bdb058207ec2c4823317e20c5c2358bed17ce33540e781cb17a62e245ea5149a2ca2f7c073825b006601ac34e868f089645fc5f8846b17da2f9c04484e709be2f4c5f5817d224e22f41968bd517c207248a4517f97be096c07382c5215e18546a282ef054a2f728bec15317a545ee05f9144a2f30814137823aa2eb116c5f64fbf88aa01dc5f888c98b122f6c13b8d6917d6138c5e986b783aa05ec464814c80ef1adc7d38bd303aa03c40bd814d117a05443f2801317aa0c5c16c82e505be0b8c7918fbf17be2f845ee8bdb17d2090c07381ff00ed1ade0678bed09be139c5f58bd3030e05340098f3a870f0e1c8b28da122e245d45ef80e70c3216145ed82e322f211ac5f388850d6e00f28bcc0f10e2245ba8bbc0e100d545d68b8916917d6061c078858517b609cc7df8015218945ce2718bd2a2e316045f8516f97da139c5e9516d86fe2f828b5c0e70c3212328b4c4df17d9459e2c28bdaa2cb0f8c1ef83d7160a458e5f586c517c5458616f846b0b8e107c014829e9aff171c6bf48b1916201ea8afc15f1f494576043808917ba2f9c2318c129b5710ec6d5515b83a22fb28acc3cd17cd036e06d8bd2a2af0a5c8aac6f117b942be5ef90af22a716045f750af858a039c12183e30b122f6c30a827117b200cc857806aa2a316245ed514f848e2f620f3c45301c2099430a81e700dd453609d84d4a297041c0694bc385fa18c407a828a97572f0c5d583e31dad2f0e1eb83dd1785345648f85dd12852fee8a5823e97ef2fdc15582a517f52fde5fb82a71a29452e301828a929b241c4a64ceda29633b42178be8a29710c42148be6a2930b0c416488981c2222444251478b5e18a28a2c0291e8143ae227855b07be12326f8c45f0e791d3621488850b6e1d3439f84089a47013c09c488588522212611c04500f5306e22f87bc97070b2c61148d391a637c41358b6091a7097c1308b82812f348c04b41ed83da15a2125c8d30496306c87588d30496306c5b2424b91a60974131824b16e943ae1288b60987b43ac2fb862a9667367c5a54b31966230f45994baf87c60f5c5d7514387da3b928a0c01500520eca89fc5150cb944f61c08860a277))) (q (q (ReplayFast.packedGroup 6 0x22c63c0805304d606f406e8c1b0a9e3f2c5ea82d103b62f82215c0bb019a22c2135c26b048602ec0668b9c84d70334582826b17de3384215426b84d62c12423c0cd04751e060b78bd703aa1c860b08bd288c32f4c0ea816f17ad0db622e8459231902be12180af03ae076c5eb8bd517da1184042815d0d5e2c12057c243037a2f8416880af007a09dc1398bd717de2f7c30980e3063e0bc437e872106d604163368bec815f2f841218b05020a02140008007015e2f540e98bd702ba019c34a8fcf02ed04165828161160a2f84168878117ae074c5ea8bed08be0db40198bd904da041406f8bde86db2fb4336845f03a62f045ea82d1048601540de8fcb01be2f7c18f81770d861ca41b68bdd041a43a23c0c1df11922fbc377c275070511860ed8bd517da02143578b05070e118437787808d5f117c13b827317de2f7c162861301c64204423446197da117c0ed8bd5178206f406780cd160a03741c384e70d5e2f921c3c2c508c20e1a60dc317019a08fa464c8c917e22fb42738a7199722f924eac54b17a92326582846104d62f8418f8be117da19b406e81bd1fbe22b6394836a8f0308145ec474f8c260bc2082c105010a06f418f870288c3033c05d80cd018e2c1405882cb05a20b145ee8be117be083423081dd03b62f5c5e98bd502ba31bc5ec803304c6153c18b82408d5f021435780350bd11bbe0eb8bd718362fb235fc029032a07f235bc2bf05922f7a316c1dd02a518566d082bd01f641d43d2846722e22f922bfc2731a511226697842b84be2f621a8d171019e113c01983fb22ee1a7c3a98695212a038416a846b17ce2fb426f84e709ca15fc5f58bd30c2a12243dd842b17ae05f41a84615819e00cc1fd91770d361b7c34a909505aa185c1a8817d067a2f5a1a8caeb029a449c45e80ff065a2f544248be106a23c6a19ec0e10c590c4612182e308de09dc13a8271160a2f7c19e8bd900660c445f283e322ee1a5434d90070dbe1854067914917ae2fb4316c16f207918565ef82e30c0a16cc8ab4311806611bc2368f2b06222f8c2d983ef22ee1a54803872d052e2f746ed8be719da11341c48408880f184430a838797de09d45ef431185c611b430242ed84ee454a133c58917e1098600a823a83f70c7c0fd8247059a08cc0dfc6eb200a3d147f18007028901de1398382807b01dc5f7840704ce2f8401e8be5037e09bc5ec838717d209841768be307b60c445f58f390026413451585a5863e2f4a188c03d17ca098407884e306210bb601e8be50d8a422c3c08bea84c3101c0df8237007a2f9403b8bef04de2f641c38be91b42016c1308bd303aa1692130c03d03fb3e9c5f241bf80ee2fbc6b48beb007a2f9420384e317a6404400a90c522e100f601e824300ee2fbc07882610d722f6201ec40700ee2fbc6d080f1007a07540bd908b17c606fc5ef827305aa41d46b487a508d22fac2218ced13a906fe078807717de3684203803d0dde2fc40bd908b04ce2f8430981fd037e1ada0fecbef17e2184c16182e717c6112c232846917da2fa43168be7088633b40e883ed011222b474441bf880e09bc5ec826717c20b0c0ea807717de3684078805b01a6085411b8bdd037e0a940fe8bd505da1afc14a46ef85c644ba35bc6b7007b2fb4203826717c22f4c0e688c917e20b4433686ef007a1c3418f872106d51bbe5e98d6909c22faa363c6c71e4900f6203826717c201dc5f7827317be0c7c01e8beb02ca0a62203d163080e2fac3a786ef17c91d3e3a78bda880f2f6c03b8bef080e150e2c28be4880f458c236840700ee2fbc6d080f10a862f4c0bd87111fba0b641414543a2c603c453885431f8529c65ed916322ea2f742368407048601dc5f78da102aa29c45ef903305b22f540e98d7e99b7336c5f2517397d245967968be4a1170114845516380ee2fbc5ed858317e1101e5ed840717e201dc8a7c58317dd101e5ed80f1080e2f7c6b48beb0e9e2f948ba8bdd00fe29c60ff82c100ee2fbc128815502f62f4c19082330dd61c4c14c478182f645ca3a7c07722c9101e0788407030e01fa203cbdb080e0dfc3a7440780ee2fac5f7865d06fe2f8418e82550ca6270203bc40700ed1d3e35b8334880f03c42038bdb04ee1cd681486c7802e01ea203c0f1080e2fc40ca80171f863cec0bd8beb0e9e2f4a203c735080e2f8413f8bdf063a1b1c5e9803d0e9e2faa363c0f11e662f6439a8243080e2f8487e90050e0209fc5ef8e4f17d211940ea817b0d8d1d3e2708bec8e6b101c5f0822f01e235a4611807f00f62fac5f1817b002e453c5e98335064626dc1f58f0b17d112366ea8bd884cf03c4246807b05c2075c078805b04de09dc5ec8bef1b42099c0698be522e2119c5f48387870e45a48b1472597da137c5f5448d85c2075c02d8011008601145ec8be3091a09dc5f7826717ca0e1c5f485a5a1ee45c2246c01521b1099e02d80f103ae368417080d308ca2fa42368bf10c2211a45f38bed0896164c1bf8bdf0c5a099c073848d17d61b145f1844318d60fb4538448d8ca60fdc2aa848d09171d3c3c085a4880f101c24545e99e820e3c5f1403d839a0b0c01e8b0501be22ac0b0826517b63f7c394868f06d60bc4335860b0de22f740438683089617a45f882e30c0d00f60e680f1030e1b147ee8fc300fe2fb45f18bd9002e00f439291ac807b) (ReplayFast.packedGroup 6 0x11645f48be517ce02443d2426d97ae03545ef806301fa05740e0831705c601b4132848d028a3d1434d806f1cbe09b45ec853f99c22fba246c0ff034e2f02244c24300da09d45f78da109120be483a448988da0d445f24487849e1fea230c2751a890a6601e8bd717d6156c237856d079a11bc2368be71e820e3c5f1844318d60fac536429588da01b416c8d7f002236843d38bee84df36845f7426b85b2403a0ecc45d00b20b2c04381d903a203a45f041d987c602bc22e80590596021c39e86950b122f6c6978bd90066122403540e9815e0dfc5eb81c51f660cf2072c087054a3fd2070c2e1070502be07080e5053101b60368be5019e0f4a036c0af17b616245f8806d17d23e9c5e981d517ae039422781d917aa02140de80af17b6015c0ee8be1059a1cf43a58bed0ab203a458283e3090e109c798860b0d621dcc06780cd0b0a181c5f7866b0fba15442d885270a52090c5f3882d10be00d45f140e9815e2f6c02b806d17d23e9c5e981d517ae039422781d917aa02140de81dd17c20b347f190050e4a05fc0748317117503a60578bdb01763f7403f8bd9048603a20cdc0171f8501b60368bef015e2f6c0678585108d02d614e8bdc80db01b4582803d17ae02bc5ed819b17be0b0407180b4833702ec066827f209502d60368b050dca2f6401e8bd7015e2f6c05a815f17a607740ec826b17c22f545f69005010a464c66440b5815e2f6c5f69193033602140038bd503b2076c5e98be1016a0c8c7d680af17b601b458286e50919066e0368b050dca2f640578bdb00ae06f4358901b1e8a3e7c135819b17a509ae0578bdb03ba2f8418e8dd4833701b458286e517b202bc5ed8057037a02d45e081db03f62f8205ac0af17b606f429f406d815e2f6c0cd8be103ba076c14a8bd317aa01b47a290be80db01b45f7819b17c22fb414a81db03ae2f5c06e826f17ca09ac5ea8085015e2f6c02b81bd0d36416c5ec80b50d610e1e3618be6816b02bc5ed80cd058202d2137c387033701b45f780af17b606f406780bb059a066c5e981d903aa2f545f68bd7010a037413785a517be189c23086d903d2154c2524461815e2f6c02b81bd08c11b0e1cb81948b4b09bc0cd8bd303aa2f5c06e81d917aa02145f6806d17de02bc5ed81bd019e02ec12785a503d2154c25280af17b60b3402b81bd0c1618843db8bf11be21bf22d2c19b17a607545eb80dd03b22f540428bed015e2f6c1668057037a1b64230d1930e7909be230819b8f0202bc5ed8323059a06f40cd8d3517ae0374455419b815e2f6c3618f9f04a602bc5ed832300da2fbc0de80cd191a03a406f8bd9016b066c5ef406d815e2f6c12b826f01ba2f5c0ea81d303ae2f4c5ea8be106461e0469a80b51e8a001434d806c88571894252426f815e2f6c1378542870f306c5f0426f8f0209ba14ac1d703ba2f5c0ae8bd284df0f345f38bed230e09bc8298f2d17c509be04480af17b61a548008fcf19922f840ee81db17a642fc5ea426b88ae4562057c0af04d62f5c01e81d50e422c12136c3f507d210aa135c0af052a077c1358b0504e6057c5e981dd070509ae0b780af852a06f41378fcf04d62f7c13a827317de2c14057805304da2f845f6869b20021b7c2d28bd701ba07a4464833d0aa62f4c5f481d917aa02146ee862517e20e1c22f8fe29bbb033c05d84a48b4b07542d28d3484d709ac35fc0e301be0a665eb803d160902be14c829503ba2f4c0578bf10d7e3902135c26b0e0240041368b051cca37745f24e65807a0b9c60d83829bbb0a6406780cd228a0902135c299052a09ac6ee8bd90d662f7415f90609bbb08141388e4117de1d3c5f84c1b83ba45ba137c299052a09ac34a86fd04da2c1401e827304de2f5c5ef8bd90d662f7415f82a51f611d3e162874e84db0a541368bef04ea09c45ef8bd913ab037c72f426d852a09ac4ea8bdf04da2f64019806c93ab033c06f8319205a2f8c1f488b19e562f9214cc29511622c1414c826d04e22f7c5f780df13aa1a5418c902d17c60fec1f4917293ab0a5414c826d062e3f3c69a8864853322c45828295062e09ac5ec803318362f7c13a8bef00da1a547e789d5053101b6033806d01c20fd41f48be9085745945f1429991620a545ec8c1b17be09d45f78b0500660c5c13581bd1f9e34d45eb80dd1192357c5e9869b02921b7c38981e905320d342a9842a9a6b07540e98bd31f4a2f5260dc8b1160a00cc18b826b01be019c34a8fcf13aa2e745f049d583ae07740ed8bd713aa2f4a5cec0df0586446c152915491630a5401e827310c9211e1e98be4885719442918bea852b0a544238b050856052405d807e908f0a540ea8bd702de211c14a81d517ae03740298bed03ba2f8413581bd01760334033869b0d3a400436f87130d1e22c411c88c5040a2f745ec8ddd232e2f7c22f845106022fc43128be891630a540ea8bd717da09ac0de831702920d340f4854709924372423c0cd00662f64102823a852b0a5442346f582c22c1214ac0bb002a01ec5e98b05052a22c45e9429582c2211c5eb81d717c2074c5e08bd504d62bac0fc8205041a2f645ee835312da06ec36b8669055a0a5473286f4916322c45f886bf108d22c6582815d01ba06f41b68c1b1162000400180330e062f6416282cb17be31bc5ee48b182ba09ac60d80dd037a22c403380071a69)) (q (ReplayFast.packedGroup 6 0xb7c5f08bdd063a3af48cb43cf88ae034a06dc05b00ba036c582436997be1afc036805f05c61a2c10a82710c0a090c8c8420380da2fbc23380fb05b210345ed862106d21284252856517da2f5c0e28203160a0f3c5e9805d034a115e6d185150b51103613a868a840735fc13f8202879f057c06e8253191a0dec5f0436997de119c3108f2f06ab3cdc2d44353a09e2f82198c07900da137c0a6817d17d50a6e03c806d029906b680382e105362f742db81ad17ca33845ec829717be0a7e13a872104750a6e22c829b08c22f7a14dc08900f21afc359832d0b4a2f4c39e81c704d71aac5ea41ad85c2401c2db81ad052e072e6708bd8835b1cb43da852717be09d47e7807900da385c0d6837f17aa18745eb41c980da017c34e868f1b42034c83a82e317be2fc435f82690e9d069607d826a833b45b45eb40b189ce2f9203cc07917a602c40fe411188ca2fa207fc25317b502c60138f4101620c5c03c8bd3004a0344120832117b502c61e78bed00f22f4c22581cf08ca2fa405780ff016211a45f380890e06055405f80131f861bd205ac0b500d504161278487016b00141194079804e02d45f888ab00f202d45f882d917be0b8c5ed824d05ca2f8416f8bdd12de01e405a8bf105c62f6c02b811117aa0b945f082df17ba0d4c0ff82d917be1afc0ce80d1010a02c407f80270dce40147f58fbd1fc60a6c0d284550b66072205ac079020a2f7c16a80b517b50726293842517cd041603c80d1004e0d540888bd500f202d45ed82e117c20b6c5ee8353033a1afc04280b103922c14029845d0d621c9c0828368839301e405a8bdb05c200f481d40b580f2034401380b4833b044408ac57f17a902d67a0905680f301e45f281c9079d01e603c8bf1016a454203cc29f003e006403681c901a6035403c8be1016a2f6c02b811117aa021408a81130162009c0e5840d0b66115c5f3833108b6191c2e2837917ba0c5c0ff8fc50dce40147f5873f1fc60a6c0ce88ce866301b403c833117c1115e2e183310c8d10360e581c900f2435c5f041cb853e007c00c806d0392034c06a807917c202d45ed805702222f540428115022602c401386750c8e2fb40e5840d17ce115c66a85290d6a1bf43a088cf0c0a182c7b582f117bd0a7e0e48027053e0d567a08be4853f02d45ed8267003e02d45ed81c914da2fbc03c8be106aa2f7414f86070c12188c31085c717be2fa45f3824f160a00f48c08bd6853f044c08a80250ee60a7a1aac0270222044c08a81c9003e006403680d3016a2f6c22d80d500f22f8402b8bd5010a02c407f83310c8e2fb40e586b10d6a3f243a0835517ce10362e188c8866319d4198837886ab2bac1c58529109210341aa85b90b69102e1298b04839302d45ed861503922f74225805702222f5404280b10cfe2f94234846d17da2f9c5f881cb0a5216dc35a8741081519fe05a8bdb0c2a07245ee844b00ae04445ea8085016203fc575858917e211ac5f68be7039614a41c586b10d6a3f243a08587109210341aa85b589ca16d478d4615816a217c5f88bdb015e1fea0e4c11117aa07242bfc1cb17d9072622580b517b6015c0888bd5010a02c435a874103922fc42bf846920ad15fe0888bd5016a2f6c012829f17ce112c04280b100ae1ad43a085b3081614a45f6440b8896009c009840d08160e2421383b117c50726225802508da11ac5f28bed17ce14a41c5857e80f302d45ed805702222f5404280b101fe00940e4861510be22b47e48079089611b423586b517ca2fb45f387410a5221241c583530cfe1032536c06d04a2095c5ef8d7f160901e630a885f02222f5404280b1039202d45ed8057004e045422d86b50e8222b47e480ff004a2fb403c8be70a5221241a98bdd053e233e2d9840d071622aa03ccbd500f2232629a842480f3015c2d985c700f22f72456c0270c2a04445ea81c9010a02c405a8bdb00ae217c358845b97da116c455c19517c9217e00c801f00da035405780d308ce2fa23fdcbe908ca415a33fc5b3053e2f7230acbf1016a2f6c013858907a22f9205ac61517ca42f41968be1066604445ea81150032007c03680b501aa02bc0698be908c6119c5f3853b17e22fb433f85290cda41ea05ac61517ca01640888bd5217a0cb45f081c9022604541998647062e021405880b517e21fec5f4844f20361ca40128fed17ba171488347fb82222f5485e8317065a2f8430a8be5016a2fc400c801f00da43dc23380d301f62f3a05ac05903920214058802508ba406c3948fed016918560888bd5217a0cb45f081c9022a0ccc18b80850162009c0ca83cd1e822fc45f3844b08ca2fa45f6853b0cfe02bc294866d119e22b480d457fa3421032058c025057a1fec120857f17e202c45f287fb057a009411d861517be0b0c5f0832d22dd18560368d2f04e609d45ec8b0517de122430a8be88aff02c45f287fb057a00941628bdf047609d48a940b3806605842a740b18ff602cc05882bd01fe009442f831711562f841968bd311922fc416582c517ba2f7c6378bd9047615fc1218b0502c200cc74781449193009c0ca48ab804e0b448ca485f8ff60af485e47fb97b60b345f082c720422f723c0c2cf17e201b423390788ee719d42e286468e9719dc31d85c88e4b376c5ee472180520f42361c06d02a5169602a805723122f4a2a8c45308ba) (q (ReplayFast.packedGroup 6 0xb7c5ee8087052a2f7c0588bef05c62f6c1288057057a1afc070833117d218643db86fd0e7a11341c341c181622fbc2c08be50b062f6c07081c1017a45ec11d41c181622fbc070858117ca160c39a8bda82e30a9417740e181622fbc0708bdf04e62f6c0b88bf1052a150a0b8c0b117de03845ef82730b062f6a070c0b117de07a45f88da100b605c45f480f500da070423280d305ce00f40fc80e117b507e6058914e83d302c45f78da100b605c45f480f500da070423280d305ca2f841718bdb05be2f7412180790dfe46620e0c17117d22f9407a80b117de368402d806d0b0a16045ed8bf105c6403a0b8c243007a2f5c0b88bdb041a2f4c0e0815f01622fbc30c86bf007a2f5c0fc81e90dc21a3c46887b704062f72106c29b03f200f45eb80b117de186435f824302fe2fac1fb8653041a2f9424590ea841b02c45f78beb07ee11bc01e8bd717da15b422881c50532224444681fb96d62fc20b8c0b117de1864121807900da0b040b88bd303f206fc3828753113e2fac1fb916b02a6462c0a641bf8d7e0bc20b8c0b117de150c01e8bd703820b0402b80b117de186435f824302e23ffc226915882e302248ac40b1807a2f5c0b88bd300aa07040588be9015e06fc121827f04ee09f45ef8bdb17b2057c8c283211baa1bac8028f9f1e8a1b7c380814504c20bc4003847b203506fe0588be9015e00f45eb817117a6070402a81bf17be46140fd8bf1041a2f940ca83cd002e2f9c03e8bed19aa156436c9182841b05c48b741fb81622fa422981bf17be4614057803d17ae05c45e981c100aa057c5f6855904c21b8436c868f0e7a393c0438007049a2f7446a8bdb062e23120dfc03d17ae44dc0588be9015e05c45e981c100aa03cc0fd8bf108a63cd403d807f02be2f6400b818b041a2f948148bdb06420b3c0df8dd4841b0ee4106906483f702c45f4803d17ae01b414a822117ca46045f340b182e22f4c5f681fb17be099c05841fb8b26036c5f8817117a600f45eb80f502be2fb422f86e517b2070402a805b00da1afc8c282ed066209dc5ed83211baa07ec8028be122ba3f8a198c0f50d8d0bb60b881fd17a5099e2328cff0f4d098635f81e8844311ac16c8d7e82e301e4036814d02fe2fac0b8916917c905c603c806d02a605fc5f5803d17ae016c1e68bed038a05c45f4846520fd05c65f3846f02e22f7c13f815701e62f8c2218c6b22be272a0b8c1f9230a0b9c01e8bd7015e01e4036817117ca0a6c0aa81e917da1b641e6815317ce33542d2838282e301e4036817107be227c5f5417182e207e601e919d17ad05c601e8bd723022f9c03c817117c6016c0228c4503f24614237806d04c240140a9814d062e05fc1108fb717b50986057807900da1b747cc81e882e301e4036889f007a2f5c8c08be7089e01648c280af17d6156c0b8826103d22f6c37086d9049a1624347873d05e22fc4043860b0e49098601e8bd717d6156c8c08be707ae11bc110c03d04ee024402d8079044209645ec82051e66010c01580bd00fa0e741b3839f031508862b789cc841b08340bf916e841b0bb403f807d017a098205acbe517b602d45ec820d04cd02d61608059015e112c05f807900da16245f8846b17ce2fb404483c50442406c39e85851f3e1a545f7917d062e02d47998b04844307140e78bd706622f4a106c2c105ce11ac5f38bed078a0224057844b01a201b47df8b050066452441681c517ad03961738bf108d62f9c5f6808903f20164057844b00f201b4575822f040a08345ec8bdd057e0a9420680e52036088430c9043052e16e48be84e509ce0e545e9834f21a11036068806d080e468a14fcbdf0c321afc236846917e22f9c14f8205041a2f645ee825d18a50a7e2348be701122fb42368bf10d7e01e4120823b0486101c14f8b05007a2f5c357908917a50a7e1fd829e880f073c0e891a6853f014c04482c508963a244168c6b005a0e3c7a1426f9a5e2f64019826f08da11a45f88be7053e2fbc1fd82630c2222241e7d0a717c509be136806d06d21034137436980da09b483a43559a5e2f62197c2e71cb10bae5ef826502de46ac18b86bf00f201b40478e5917c20cb4197832717a60e4c34a8fcf091a0512164c6951f9e3e94135426d81ee2f5c0b78d2f17b200cc07b8bd701f62fa406a826d1c2e090c13a848900ce2fbc5f8869f07f6101c3a987bb17d909b66978bd9006603dc5eb80fb17d2014c06a91ab04da097c5f7806704ea40046a2918f17ba465c16491a684db03ec5f480f717ae34bc5ec80d504c60fec037869b0dbe0cf45f64203841a3c7c5f040db84062f7c5f7862108ce11bc06d80bd18ba03d45eb8b0504da2f6c1758bdd06aa0b040b786bf062e07945d9435597be2f5c5828bdb06aa2f4c03c86c285d7080c5ef846f17de036c62e8bd701ea2c14233862104da2f6c1aa8bd300f201b482f820317be0b0413286bf0bbe11bc5758fc50f7e401438082eb055235c21aac3210f3d09b65ef826517ae05bc05e86bf19c218145ec85b311fa1acc1368b9d234d036e5ef862108ce036c5f5836906aa181a1b4c6bf057a0b9416f82e317c22f745ed831d049a3f148028fc10e021a5417582a517b21b94582817300de0fcc1f38cdb17c5036e3108467094a12845ef86bf00da15945f68bd7232607141b48bdb00ae093406d83cf05ca) (ReplayFast.packedGroup 6 0x15c35f800d17b60b040358be508d22f9c1278bed19aa1bf40748be908da2e445f8411581d22fa4072806b17ca015c0068bdb058200f4582824f0d7e014c0438fe3200204445f1838f032a07ea088c03507de45da074c06b233503961b68bf100d629c205ac17d029901ae0068bdb00d62fa4046c5890b0a036c5f8406b8772015c0068bdb058200f4582824f0d7e01b42c480b507c6113c5f8806b17ba023c16f80d300ba2f4c04687d500a61cf47f1882d0d2a4014002806f027e08ca046c1cd01d22f82035c00d17b600f45828057049e16245f883b9016a01ac5f082e501ca03a45e983c9011a0452074c2e500da071c5ea808d1a0a034a072c00d17b607fc043844f007a2c141f180570582093c35f805300f201b439e8fe30d2a4014037823302aa04fc0e0406b801a2f6c0ff8087089e00f458283e300ae0b0412786bf00a601e4036806b0e7a3f8c34a900500de08cc0aa8323038101ae01e8b0507c6015c0068bdb0582093c35f807900da07345e9806b04663f0434a8f9900dd01ae006831d17b5003601e8b0500ae1afc07282bd05c62fc416d8bdd001a2fa40748be507c601ac5ec82e7215e40fc5f1803504ca00f40888b0481d300345f480e505b62f741718bf1057a034402b86bf007a2c140b88f2b17c60f3401a83ef17ce072c074417181ca015c0068be905b62f7415e86bf007a2c145f783fb00d606b45ec411180b21a743478e4e80d700cc12d82a51d6601aa006c0e505b62f741718bf100ae1afc01e8b0502222fbc134861303922f6400681710b6616dc3808be7200236ac18c8be2839304445f781ad840a015c01e8b0501ca0b8c5f880d10186017c03c81c906322f8c028802b071e16045f2411182223d945f2411181ca0b6c5ee808705c22f841718bf1057a015c35f803d160a014c22e81ad02222f9c6d58391087616cc1d8915b00a2406c5ec9043052d044607282db17ba0b8c5f880570d7e0b9c2db8111048609c447e411181ca0b6c5ee82e317e216dc0d680570d7e0b9c088903f11f906b607282db17ba0af402b803d160a2f8c01a83dd035a072e35f803d160a090c138806b17b21a741528d0a835b00f45828be307ba039416d8bdd00ae06b470789ad17b106b601e8b0517c60f7401a80e505c62fc422e82db17ba021c15e805704ca1afc01e8b05105a101c5f64111807a099458240e580be015c01e8b0500da03945f48fd917ce06b45f28265022106b60728be900be01b423280d300463c2a088cbed01ca2fa402b803d160a01e4036811107d20f9c06d8beb17e206b420381c5039e2f5c5e9817d029506b6162845501121afc01e8b0500a601e4036901b0e52139c5e9917d065a0c5c1a9411188aa02240728be900be015c35f803d160a04445f780db17e20b140d6882d0066072a0d6c03d160a01e4036840703a2073c5f08bd3035a052c34a815500dd04460368da101a6119c8b840e580be015c35f82e7007a2c14029806d02222fbc6d082690c32034c225829f17ca16045f880e508d609045f68be7080e02242738bd3065a212c5f0411182222f9402b82e7007a2c140368ce117b200cc12d80590d3a1a3c8bf81d90476039434541d982222f9402b82e719c22f6401e8b0504b600cc02c869d0d1e45fc5f886bf0622182c0b88bdd03b21aca0b8c2bf02e1076602f805705ce00f4582806d042a0bac8a48bd68223015c35f803d160a014c03c806d19c22f645f6803304b611440888bf10e420b141208317080e0f345f380890d0607647e5411180da11b4088405780ae2f7a070c43b094102be01e840a80b30f8c8bb405780ae03845f2405780ae2fbc02c8be919263cb41e6844680b300f4582805717de02bc13d8bd90066090c02c844b08d211b45f38bf1079e067623783ef19da22241c491770bc21a54396840880b300f4582805717de02bc13d8bd9006601645ed824300da3cac5f183ef22ee1a547e090fd17c20b5c08840e180ae01645ed80af05e603845f4803d160a2fbc13d8bd90066090c1f1917717da1a5434d8fc10dbe43f419e819c83b305540e0c14d17a506fe8d28bd681d311641f78389216e1d32057c05917b6015c5f781bf0c16188c31382f717e22fa4167858917ca02bc0368551007a2c1402983cd17ce2fb404480e917c219b40e886b50e5617c45c185b305a62f720dfc0570b5a2fba088c0611a3a034a070c06d01b62fc42c48be508ca34743d2405980ae2fbc13a82d500b2412c5f4405980ae2fbc13a8d4517ba01b402c8bf105aa1a2c0888be5007a2c140ec8bec80b309d471e4057807a2c140368da100ae03845ed805f06d234bc5ec811117ca16045f881a500b1044616a803d160a09bc08840e19b4201b42c1858517e22f9416c90708163083c11d405986a22fa202bc03d160a095c131835517b500f602b8be501622fbc8b381c117e2038401e8bd705c622746a290c522f246ac5ee801517b201ec043805717ca01640588bef01aa03cc07a8bdf17d20afc152825d089e425a02bc1c117e2038402b81bf17b645ec86241bf81622fbc0e08bf1052a2f7c02b80f517d21864160825103d21d4434781be83d302c45f781c117e20a545ef805701ea2fa430c86bf08da3d041c7839717c62f9c1f6888480af07045f8846d01622fbc6d0805b00da034c01e8bd703822fc41728be10386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fdc5fc42398736374a099c04f09a204ca119cdcb1695089e19c833b05c202c2110c281042b0b84120420d9f062bd444c420389e62cf2100c05702e7190437b416d82e605b20ffc0e50afa3da441341fd896a1b320fdcd210b1d07e63e587170ed614b41ac41e9975210b45d341e7812a35020f2c1d113a507660278ea50765024e0498bf71a260ac469341d193ae0e944e741cf85620a9c6f941cb81d602aa0e4c04b098507163328788838317cc70f41bf82f60cd202cc29300b101de03b8334835b07c47c4419f8b7a35341ab419d8d963e0a0bbc20107a105ce12a88d282e336242cd859715c505b64698253048e2dca0b2c029053a0a8c16f8d3c82bb19242d741478832067a0a2c145028e2d541248dbc828f096c1228b52828b36d45a8824f1b6104560c28e48822317cc33c41058bee1aa207fc3ab09b103de23f8d7081d3048c37640e5804e005c09840db8122017c1718ef6815f14f483e4005800a314461a82a5188d02360468c8102d62cfa046c15b02c22ca203ccac10a8e2b2a037c06f1a2205845af406f82de057c5a1406d8c7a191419c406b878a1642034cbcb179a19b45d0406597560fbc5db40598ba6411202bc4190b9d00f633190ac806b190c31d8336801b2cac0b2817302d900261728cc0800f0c741b54005800a39bc1558e06800b0ac41538dfa80071804303846b0b9d00060018317000e2f6c0048bd30002001402b8deb17b21adc5ee82f91189000e0048bd3007a2c1402c8bd702ba000400280d500f200345ef80fd058a0b0c0018bf117c22f9406d83e9059240b2006c007001a2f6a003c00100f20b345f0826b00122f4c1908001058e2f7400280b90f022fa41608bdf000e00f4582805917ae057406a90bf0a9e3d1401a80330d362f8c5ec806f044e0fec5f74007807a2c1407f803d000e2c1202cc00501ee015e5ef800917a607f4001c00105862f8415f8bdd05822f6c00280bf23521aca000d187007a2c140008bdb0006001e121826504be2f7c5ec82051a51000e0048bd3007a2c140b0800300122f4c0e38bd5000e01e43554003800e00045ed805700122f4c00280d5007a2c140298fcb000600cc3818bd9062e03a202bc079010a09aa000c03d160a00245e98161000e00040328694800302bc00280d5007a2c1403380590002015a032cfcf00122f4c03c90bf04d501660048bd3039e2fb202bc0af000a035405f803d160a014c39e869500de0f14423400780122f4c00280d5017e00f4582805317c207340038bdf01f603dc5f48bd702ba01645ed8323191a095c0f28bef00ae2f6202cc007001a2f7a003c06b007a2c14003825b049e03945ec820517b5001e00280d5007a2c14029800917a62f840e680071fc640147ea873d0d2a01ac05f806d17c602345ed8323191a0414034806500b222c2046c06b007a2c14046803317b203a61028005017a0902046c00917a62f840e6803d160a014c00280d5000e3d1a036c03d160a00d4036400780d62f840048bd3000a02e401e8b0500f2021c0448001000e2f745f3808d17b2081c42b8be301ca01b434a8fcf02c205da072c005017a00f45828243049e08e45ed406d800a035401e8b0500f201b4088806718ba06fa046cbe1007a2c140048bd302c200f4582800700122f4c0e6800501aa0c7c046406b80d62f82046c1451f52397a035c06b010a2f5403c806d034d01a60048bd3000a00f4582807900da3174034406b80122f4c0e6803d160a0c5c035868317bd01ae00280d5007a2c14029800917a607347f18fd5062e01e403680f700d32f5c2a5919880af015c39e87030d2a000c7ab806917c60f8c4584057800a03ec5f4800917a6035401e8b05010e001c5ee8145044e3d145f1869b1ead002600280d5017a02dc01e8b0500f201b40a9814d062e055402b8bdf00122f6c196833306562f84161826507261a6c34e87130d1e0d34178806b17b2165429f406b82aa00f45ce8b048013015c5ef800917ca01e40368153029a055400280d5007a2c14127808d17d20f8c035405780122f9403c806d02a605340aa800501aa00f458280fb17d20f8c02b8be1065a2f6c129806b80de051c34a4057800a00245f2807900da054c0a68155062e035401e8b05001a2f6c16681e517b216242c28bf117de188c13d85ac801b001401e826d1609002603c806d029a461c0aa8005017e00f45828009016a3cac88280fd233e4562004c07900da0534002803d001231740c8400980f201b40a68005007a00340048bde801b00f4237807900da053400282e703e203f2004c0f70321001601e8b0500f201b402b806b17ca03a45f48009000a11b45f68bf1038a073c5eb8bd3001a02d45f583f90aaa079a006c00917da073c5e9807900da3e62002c06b17ca00f4582800d17b600240028bd3039a2f84036806118262f7408a86951f820a82002c0e917d203940358be500c2015c0068bdb058200f4582824f00f201b40a98317022a1a547e08fc504662f74002808f079a3cac0698be717c60b7c0ce8bf0822b03a45f4806b17ca00f45828057001a2f6c12781110bd100260748be901ca01ac5f2806100ae00345ed82c1007a2c1412786bf00da04545ee817117c600d41f78111105a1a5404480091f822f9c119846918260c745f0417180d62f941c7806b17ca3d0401e8b0500a6) (ReplayFast.packedGroup 6 0x203c1bb90ed208e0942256cf551cd63dba14fc4ad053e162a2dcc5b9067e0d0448545b9936e0d14490429f801a192477f8897139e19641a2833f12720a7c515458b951a12b444b800d06920d0c1a389391456273c17d8850895b29dc545858b14aa171453f8e550c923c3c256805d150614f42dc45c592720d042dec4c91455162e2c58a7909922aba2c5c1710b1516e613789948b6f1324516458b951a2a2c72a84588a4b17cc3a54489804a3bd222cc05d09ee11c221bc5fd1e9d0eee2ec8a8a8747049c34941e98832179429b4137880610da05cc00d0745027e0068ca5091219da030c4190d9a14dc25e81a680bf17cc7a7405d8cca295202dc6631e3900761d484d280370d244f440198f7a0532007c1e91621003604f80b9003a18f400780190ba6006c098829700ba016c00687f10fb2018444a8bfd09ea339200dc0b90c96027c2e9801b00be016c32b828711fd007604f80b90ba60064007865b0a2a04dc44a801d10c2027c05c85d30ffd0076007809f0172174c00c8515026e00742b287d9076617a2199c3dd1c95031e2b9858a8037003c00d822a817302e400780190c2204c489e8333001e0064308813100be01743f388c105ae031c27884d50b71031e02f805d018e0cd41b080b905f618443044333801e006430881310c22202405c805f00ba21841bf83351055031e30880c6819318cc34940c78b6e116205cc3330192149405c800f003204c427885b710c20e0c40487df06c21f9c1dd88c10c1102e606380b90aca07da292c0c90a4a07cc04f452580ba016c0c48cfd013d116630988408193017402d8019001e032422c8131001a2022064c0c908b316f404f40c98b6e032405c805f00ba016c00c800f0262149430987d9001a0a0405387e10fe21fb478b850908b1149600c800f026218643fa43338b6e017c02d8525013e171430c88410502016c199805f00ba40d430a82d709b1186602d833300be017430982810c2a136416b87e68c2b006c44045c58a4a027c00c800f0b8a04c2309c3490fbd149646f805d00b6184c292851d03191496309806100ba016c292800d0c321fb2309c05d00b6184c30a87ed0a42003230ac06100b6185430ccb4900c91856290861380ba016c0f981888bd3018402d8c7719c633741ee8b288b6f0d1c1218b97067e16dc2f4886e8c23027c0f9805d00b616f467e81888c1320244038ea1101517c612f82531bdd17a61bd88108b6f16dc1298bf28ba7146c2de45c58a2e16f602e805b03e6063a2dcc50509ee1fc226fc4df1a7116de02d8bf3048e09361268b648b6b057c5ab45a5863e0c74692445b88b6390a2cfc5d30bc2186a2c7cb070c821b32150c5750541163626f8d368b030664360457f93d2167c546434f869e2f1c8898ee88aef17242e782df1f090d3e6d2834f1775156e07881871846136a0cbc5d9032d155e1a389b08aab0d1c4f24543959e0a4c52f41b38a8632420d7c1af036606c465641af800206bc61245519d5e16842a7c3431455150e60c81b5035e301a229c45316d514fe04e80008a5b083c12044e98cee0de2272c3db2285138e76e8eef07ae3bea217cc5f1dc210bc76444e1810e020c0448c4289bf137c27384e11d6d137e75c84e31d8d123632381e7897a12ec0154095812a079c60084311ab1122e12f8d5e821f043c6e944898cf615a40048566890f192c040447b893618ba234c65f0cca29aa230cad10a8e2b9222fc3c5161d0a9e6fb8c31054e380222ec54d15a9116e1908d3a821b016c020810c88b3000466582a719a1059e683800080cf00c406e816700cd115e07d84a488a3021c0418c40889f137c2708d32889b11146878440885b2a8c2ee8a10885728442eb8ade882b13d47ad881b07f9103603a8280881713ec258853d11ed101e186908e87ef177c58343e98be619da1e7c7091b2500f625681990cca00f4376855703390ee624188328147028c7ed8fe6874f1a6c4ea439f9afa309c0d78c16873b0fcc1ec8b24872f241c4a6812113350e5600f81308727009c00b81388723260c0938a1681af035c6c2438f895e3db40d34389878e21f44658448825712543184101820204aa1c3c81d0a650db6384831486d7076c25743699d5e2b8a1b3c1130c59045e08b81aa86ab12c42a684e886a70d8c339412d825a04bc015400981f200221a8c4f51d150d3e1f08bae867b1054898433383e63742195c455111d096e07d825a864706143e040b583aa02d218cc20b11010c4612390fc85e30c348694249849224f2177c34321550bb61c7839909b10bae540854714f90b860988135009e2bb216dc1eb0705038623180e085af18f46ff406580ca2eac1f383df07b22ea2032c06505ae0fcc1f58bb485af3b241fc8ba480cb019476542cf8c76190c0bb42c985c208fa163c54718050b0e0ad8d10857f120c15ec6811ae10a862bb83a6853f387c311885084e7151c139429b8a82300a14cc7390ef90a5e28a84d4852b053487f815284e70d8c3d7426f83321da2136c0e5076109ae2ed879a8013119c0044269809641ba133c4b701ca4242032c0651dc9098e6b984a10acd098609381b684bb120c78340538106014c06b8c2084b7119c2154257822e040a12ac5730bd61632128c03b0a6d093e2ee87888493140428284f71269076626881d8848b013c5b140938126)) (q (ReplayFast.packedGroup 6 0x1fb61bf873c8fcf39341ee8e5283ef02f40fb47e19ff237747c884a483ef03340fb47df84ca097c1298de68f7b2da45b683d716cd19a63de8b7c85d719a4175853d150d1ef65bb83d716f10cce129803180620fbc1f18e4680630ccc728402f806200bc00046f593a21ef21a7c6f5069d1f660b087d5167116d62da8b388fab0fbc1ee8d4e8f6f05ac0b08d6480f31edc03c47c999723d3a3dec5eb152d1eee23e8aa680f32b6c2a680788f6f14f403c47b588fe0e9421c412388fe048a3d3cf491d3d1e965488a92899711fc3cf4415874a1052091c3a50246100440d84ca8f3f0e941e284148f3726940cc8ac48f0313f4238477da026029c24b856e8ea30b8c33c44f78a0213da2cfc731140d167615287508aff120c2cf42d585aa0902245c59d0afd0dae31f836a806700cc2454773813e2a3a1b3c32906cd15ee25b909084df199413744338cc215ea0cec66503390b361d28432800f0b3400347699c0645323a9c2751a591d4606f911a8e9f177480e474d8d5a107c067813b1b0d0dae322836b0a691d0606786c2829f053c45284b909a91cfe258854d04dd1cf66f081dd031d1cd60f881888e57049c6b644e988ce13a2394c305143d1bce2a386f28e4f14f452d472597f60a22390cc8b221a2c6c6b7470b86861c12384c2fb05160a247af86028a8b1514491470593f6175c52247039fca268a380ca090bae2ac237bc59b0ded1bf62c390d6870f18ec1c346f78012153a1b5c36b0cf51bd664e8cfb174a0fb45da46838a2e1a0a262c63309891b7e2eb8c4e8c870e9455043878c820e1c33b42278c86089a03bc07703111ac67f887328d1f033405d8300894702f406884a28793126c24983c88c6f0cd42eacd45218a172a0a3c371028d16ee22485558932124406944058a0a24c217ac9051286027448f42038baa10142dd41ad8d9a2b8209ecaf90c6e080c08e813d106900266368009035a0dbc1b8859d05f636842c986310e5e119c35841ad801231b42ce8da10b260bec3158631070644d423380f903de034c17190a2801300242cd8618825f199434740098dbe31b42c981ad05ea0dbc1b8859d05f618c46d0859308ce002406980f517860a241968235031204bc11542f58dbe31b417a859c88b315542eb8556835b1b7c63686510b26167417d851d05ea18c41b7886b1b42164c23380d3035a03d4196828885eb0bec43585930706116417a82e3037d11666d085930c6211641c146e78f5e1b9c379c45d157d1b9e2a387ae8dc30d1c4ef46df98da164c31582fb0b3b166c2ce89ce842308442e646dd8316063c0208f268db3127c7cb80fb07051b2e28b90248d8f062461184d88d871dd463c8d868d8326a4509809d15490d2e328912b0696006e00d89108d7f12d432346b78d5600aa35ac04109b10ea645987ca828f052419a412d828e135426983a90259051e25b8147025a0eac26d46b18936034a0e4c4410392111227bc4f714ed1abe24980d28d57445c26a469f896a1a7a085c10b035503a625580e88d530be41c146a18692251a186c30d20a11a7e7e990588c1b151c306469d8bb241ca349c34713cd183641c860d0f111a3e3308a608c2f0d244b0460d8c2e1834813436d8956049c1b684c683f30d8c86f8541033207e2346c1d71f2207da341c1f30de519a62a682ea8b7b13c42b442c5858a1f222dcc5e3224906de72a8a8a813f13240db85bd013e192477f88550b71185617f8f768b6f194c1c141b7836e027c2de8855068224e20b1c09302c62c320dbc5b70c2a027c2de8e550d06132442a89211452285409081e100ba19a436b81b7032606746c38a268d0713244c24615813e18542de467f85f20bcc06945bd951a0d0c2de42e1a21e0b8208dc11b01fe00aa0adc16102b62cba218c1d502a110a61bf867a801f003c45b842908622c4a329c3730016161a30ec6050cf9186e870867a8c330d2449c46158a2a3cda309d13320d918460938f8c8c13189433e45e9877e19f2246c0ed01550036006848c83cf00340f3412d801a04b2004c00d0011041600681048bcb00347ec41a5801a06922e9c00d2295171600688508b1700348764587801a43c2256c00d21e9116600690f6877f003435043bb801a427a16ec00d218d0a7e0068e3484c700341df4233801a3daa069c00d01a500ae006802a828f0034786409f94ee225c04f829f028e29541dd8a8904c62a0c2b9823284c71924083858b0cf60b7413143bb813e051c3248eff139e070419f8a2a85bb076c0d384bd071d098e29a90b30a6d08ce255805d1b3e0c1c119414794ee0a7c04f8263095a29d4088805d1512367c25586ed0bae2802088c5f30832051c58382110c760b74088426394ee0eec1318a9f14ea01742558d9f0dd90eee006809f053e3294738849b092643c4876867d0c7a17ec31285350a6620c41c1426384c6027a192cddf1ff602aa131c1c1027f153c546409f94ee2a2c22c829f013e395409f805d15061e6c3ac8b32827f32942c5409f88b2027c5458a6f15060eec2408a8b1e9e177c02e888b0b2635c204fc4590c92295414f8f0f0992027c49a83411449027e324867b06c2027c27884c91e1e017449c8a2b027e12ac18489950246131c3aa870b0ec21a34192858709d9027e04f82630c7a226a22cca8b151a29dc72a817108b1162e00686490fba) (ReplayFast.packedGroup 6 0xd242388aef068615121d1c3a30a9e144c284856d03e616f22b6c34312490e8e2b781f30ad600142b786510b520f2470484a108ce118c12880050ada21bc3a583a28adf001432885a9026a15bc714831319e915be32885208adb21bc72e854f154a13162628ab6879301d417c828a85070be4179800b01a5001600286510b3604fa0f6c5bd1cb900162cf8005050624240f981ed0c4a15aa0f6c1f303d90a0e17d800b0ffe07b63e28382800b0014484859f03da13c455741ed83e607b4312856c83db07cc1c1856f00160b941e486dc800b0bec2cf85df1fe607cc89a836105ca0de405d80ab03da15ac27886210f220a0c37880051425167e328859f15b6287c33e4adb8b3e2b6a575c24703c92abe1a38aae943f0dec50f4adb8ca204fc1a38501155d167e17d859f096e19f22cfcff303e616f48778651027e167c7d74acd860e0db22cfc6550f561d5c72e88450b3e17746b68127132d1f162fc800b0ca612b4352426d89aa1aac13684d2896f11ec31784930ca5007625b801c84071984101411b8af6046a205c6630815156e344855a85c30b843e24acb869234520e9c1d31b0d2a5e0f883828bcb361c09d86c28a8744b45058a9b157e2b3c2a18d8c8a4b3bcc33b40cb8a4a032c2f982f705fe18a42f28377206126d618283071369108e25a874d08462a5a560cddf039615aa55ec5e3032d2aee505891f14d6260255cc50f07e12abe4f58a5d1cb920be899882e955712346ef8630898b14241d28e5b0eae1312113c641044d2a9e0f788648ed312d43b446bf896a12bc35f44b9829a12e426c4a9d83aa0cd254bc74d0ee92a4e19a830b047506fe0df828095232f0c8644a6d9f1629b2547c1f3150f0a045e78188837f06fc1c147698ed214d2542c6f12181039e073831a9433198c3328a189503395c3aa499f8cca1e02304c6090ad51ffe0f787fe8c6707d408243a388e2198c319866115560e8c4cf474d81ca1d3253fc37d0cf912be257853494fb0114140421384263afc874838294f3119c2b34007981a06cc3908311213a001a3ccc79901ad29ce0c8818d03aa054a538c46708991316262878894db055c8668c22864b02ac865832494d713fc80a4a5d936217744e94a5b8176419a516d00d11a1289e244820e943f16bc3154a1788ce19f22ffc5ff0bfa034a3cbc2e70f2d28563c089de8c3b033406783770c39281e28f8f7e88bf117c48249ff8c5a19ea288c20f0ea10ee628883b88c0b43ec302434f869e027a4eac533083e033c88449d18ee606c44d448c191822a324e6c235046e22224e5cab516962b4a469c8d315bd26b632085791b4d268e60f8c9f00011d4612082150ea10a1678a848d201a02ac0568285017a0054120499b9d8615aa4c1cf19045a19e241ac1a903b619ea418c831106924ce0b38cb285fb0bf44994165874a265a05cc0b902ca00aa206c40d01a525be4378788929b27fc2ed8a62927b2b442ed8a0a83d31b340f48fa0904320843564933a19611ea491caa50bba284a413c65f0cc62b3227cc5df0b1d03a627c80e8859f0b3c413490781a2090247fcd4716860f746a9485f90be2842211c4230a6523f665c91050c5123de2ee899691330f3444d80291131237e28c90e491ab1f0416a489591be235444a48df9d5a2e641f38eb090af215c48f48d587e60f645cd48d394ca0a4c50848d18892111c6ee80f50bc91d0676084468847108c3a08e3689cb13942f58ab8919f217473448b391662b8a20bc57902cb059420b48c5817a02fc30348998af22262272cabd0bc22aea271c4e307be0fe45de44e397920f9c77543e58cbe400a064c0c908e10f861f083e5118a3b6c1ef8ece87c3138c2728ed707c23b2a462c3eb07b23ba23eac7d5006123064608ab4908b28242ee8a9885ab0a2c16a82868dc73714371884485bf173c16f85c891830e945514839953a20e245bc0752191032632f80c9156d22ce2ec8aa29163032423848ad928617644b048ab9d8a2e841f18eb681272c340b08092913f025c493489b9e8206541e680d10421226686785c8912b2e841ee8eb69123198c3328a5c911f198c3328a5a911b40dc5644889853a000a20bc4170b9d22165598d93158921f63328a6690df21bc2ed85d9140d21be50785dd154121860018a0c90bf176c57148578bb625823ecc48304a5190e3218ab28b6b1f642da48498602115a129c84904be094c6f6484996da091c5be481d87ba38623fdc81d0ff520ae4158c5e8603034405f8300906720cc5a241b1961e18e41ee8c1f000221240d88c8e90a331fc66e83dd19c5212e6028b289093329c1ee8ca8908f211c489850f121d211e289851113c121066ae8c4d168120e654a8a7309022a1241ac93b1266120449b48339ac20fbc6a448319062256423f8940904f0f3441347d586422ce43ea88328b6b2d742da815f1067340459d433386661ef23d2c1f707051bd637a87a4906311f42418944905b2de41ec8b7690570c842a248279972174240ec81d16fa0fcc725481d87f20fac5bb4811848e2e02001c0030b950b7e16f829c9017172c2e68091017120265b78e2107c6386a403c04f07651ffe0fa83be8ff72dfc72683ef1cc11fd63fa8b7d07be2de23fac3e707f239423f3c7e716fd1fc63f88321063a34da3f8cb5b1c7d19a65bf8e5307c63982018c0310cd1))) (q (q (ReplayFast.packedGroup 6 0x192c549416f9b7605bc5b8425f84ce097a549ca9306712c6e03f88cb21992c5e2d68b9484cb38141328b70839f0eb40f28dfd039e30aa577c13506262a7600081670562331a538ccb504ca2c7a3dfd06f039603ac00b825f884a11320e9c1d30d7d096612c825f164105a62f88b7081cf08943df816902de039c58f47bf844a29c46da8db316a21efc6d84a719a62048407347a583ee0df4502420f841e1e92502c64b016a08ec3efca9d0ad902d6012830b0169093650287df049a2d82502c259048e097c5ba49ad955e084a4cfc3ad1a62268c575872085db0394176414586f6172c3a9803481cf08948968d3103c205146568ca301ce32823d2c23b21b21e92467c8cf04a923264cf8495089a099c75344238822108a428c19922310ef63258475172a132457c8aa70c9611d45828aef101e004c069822b0779212e428884a882702fc2098a71042122261e388d08e1f2e541c18af904ea0c2c7d146f584ea0cd2161c003139a3c5c1404037806e1bd40b482c28deb32140af8cae806f12741a688310e1e3aa47118c7119e2378c7fb8036858b00647b4814c838f447430080b30dea23fc37781c70f6e05845b88b93058a2c5a3dbc34d1fa23e92377cd9d1b2e0f745a7454b835200642a5402b8c963d9c1e3827711a20114178802a8a972cc41a689530e1a3f3c41c83130a9500ce019845302de2e8c5c08b8d214a2d3a229cdcf1b8635ec8528dc6806712740194079a23a1274300807901660e9c37a808d0f6e114c5c942638c9611d45ca82670afa098c45e86bf066a074c3774263972a3d9c13183830d5209d47d1856d155e045c6ee80cf11921132131c1f71e923a7c212826301761132131c2630719152e6dd8d8116e2152c68c416b997a05ac5b848219d52388c18d8e8c874f12741a688310e263aa471183a7178901e624e82eb00f228144a941339a1a04ca2dac6bf1b0e04ec0d38013135901be24e85b500de00ce1a688310e26378c7118bc50d3600ca2dac2eb0b6a254a099c49d11f204cc0a68b311062254c6f18da919e239145e24237972a3d9c444823704ea0e0c7a488210af122267b3856d066a22f406780cd0af3181c108841d005215e4444410581a604147428210904322f458983348a47148c4104b139cda27322b6d0b9209103f605280fc882315b420880d3046e0cd4588d0c1034214d2208c41104a102ce5e88e2b1ad636bc75580df01652c363a686c285c3148c1704a05811a120c3db847f161a28121decfc307792c1605f8413091e1132577c14d101e2bbc0694af985e60dec13a803511112bd628a8f7e8c670bec24a862f0c663dba577c36f1f352b6e1158bf5004a04c43ba4ad99ece19044e68aae816b02d419c4aaf8c9619043229120917b22f46c3440b860e102a54ac65f1bf10ea61d487328f271e4c2bf4a8f80923e52537c507078a151c88a46b18cbe178c35847938f26031a364c47d0d91287e28384ab0a8e3e0250ace0d1c220f8c3de44dd9c96365426e8e76846b0bec43585c5090e036c0d48a0b06de08dc11a4a0b8aaa267c86586dc846b21ac860838309aa07c411a499f8aaa034c743844c81b70bec4358487096a1dd46c386ad01fe069c208843b004a1b7411590cb21ae036c0df4839992e3e9464247bb90722b643dd8a948af721bc7b3842c877b08dc14043bb83e644d4435836f077615aa16fc4191ec20ef416f80151f290136026822a894f129c3e34407819a051c1b8814910d61bc473682fb10c108d60c1817d0af60cd40368237046a03fc2038f4301a523de2098210914f0f1470e48a380121e02114c021002208a223ac025061608d423a487d86023cba438c37706ea161c2e9863b0be90a0e14183828fff177c2378f7a8f8b177c36e47918332355a3a5c2fb092a18bc2b385df0c6613c4820879089f313e43c84729987e162463146e3860a0db236ecf7b228d129e72c84a68c6707bc31946af809a418c0984667860e1ca20f6c65f10f900161a381ed0cce001452e86af0cbe13244f546af80122852333cfef03db0d9426481ec8b3f199452f41ed800a0d940f683c9813e093e2878e6283db07b4636886f0b3d07b61e4800503da093c2cfc4710cca15461a18a1c849f199c32a824f0f550f261b284c91fe50d961b280090aa20d94004800503da3fca1b2c00506ca248c56a899f14cd0d961e4800515360d944378aa1203e29ba1b2c00507922a6c1b2850f14dd0d961e482fb114e228c0028a9b0486397432a8a9f0f523c445378a571132151c33983c50e663d741b284531d390f2600284c50791144e1a4891e898b13f41f8c50115050f260028e5d0caa17743d98a0b0efe28042a383f0849f0d0c519824f13f507b617d859307924322002c1ed0a26001400490ef068e25e44eb812710e107b600284c90a2607b44378005001243bc27b8e5d154a13143b941ed8a2607cc002800905f621ac89a836106e60dbc87783ad0b3e13dc35781ed13522a943608773156e0f1409383a518ae00041c983d08d5f0bec49186e30f22177c7bd847b0d5d167e71d80a9151d15be258826e8adb07d4354454f8e7e2542289c005099200140048acb0692259449c85098a0239721d1c943128e0e9449c428591ee2602002c285000a1542142cfef050a14042a742858746001432885a9050a43bc32885a910de) (ReplayFast.packedGroup 6 0xb5c19d85770616100c05c899f03660a144cc8997132a0b344d040fda1b202c624480b081cf09340c480b107263cfa06ac32d02fe0932057c9eb12f2277c6c789d680673dfc325838302fa02d411386368033001c00c803280ef0964538407393d615044ed40338c963d9c7bf80330a3e01cc1b0837106f60b1458d82270d7e01e4126820f099e2cc448f895f0bae01da03cc9eb13ca346c4d840739efe192c28f8f67172a0e0c17f82f70c4e2a4c16288bd019e097c54f8073068a01de0f68965120a153c498406f868a01ba039c9eb13ca276c10189d280df117c49c40378c4600da00cc64b000e3d9c7bf80330a3e019c4328019096a1b342da4019800e3d9c019806710ca3dfc325851f00de190455784cf0032175400a807d166225944aa8905126219344a8406f800e3d9c019806710ca0e0c1b78105017e3dfc325851f0b662e5418b8ebf041e01bc113833b0b9e172c178830b0c420a7c00b841d071203f2037c60b029a3f34009802709b201f41d8824d0aaa039c4884067972a192c3118753135a0512003c4c9000d018e32284ae800f001c58b40378ea60514860821280671e947bf40079efe13c43258651048607b4003808100c615ec4b787cb006e01e4019811d02f20e4c0578361007a275425486ed156e13943384033848619442bd864b010200dc03c81ed0f721d747bf84f1172a0c5c0338361045a0dc41bd8a8704ee05fc186833b05ae069c25780331b3e1b9c5528731156d019e3288243062e05541a687130d361c347e0864b01023dfc2788b9500ee019a01bc64b01023dfc27880370e1e0d841b8837b00de2a1c140811d0276273401e86410a6901be1b78f7f172a192c13b817f05ae440475f800280c7192c003808103da090c7bf84f1172a164c0398a0d00f2018c037811d02f20614057836106e20dec09d82810a6a08bc25486ed156e2ac44678ab2815f2e5437a838280df0cf403b836f06f601bc5434077870601dc13a8b1080c7090c0038073141a01e4328831702aa0d34389869b0e1a3f0432580811efe13c45ca8063023a0e4c01e880706c23aec259838280c707b450687b90e76164c033836106de0dc41bd803d150e367c0318075201a234403780d30742103c200846f0899019e5068243062e0e0c03b827504fe0b4c0d0803301aa114c0338b8d1f8a2e02019c1ed0f721d74300803d110a00cc2f085e315c101e6325808103da1ee43ae87a30f06194418b8155069a1c347e78f7f09e2077c0f5838103060df40be8187067201b4257811700f202bc06ac6f3016726a40938ab6815f18040598dcd15aa17ac5674079910a20e437982eb018e2b82039c64b0102090c7bf8317082e226c01b870f06c20dbc1b8837b00de2a1c161811d02f2201c2b88073027605ca039c15509e219440d4803d127a25340db80730de6102c564407391fe1edc377403d83da1e8c3dc8f110eba221473489a914ce2b54564803d156d01be039900d0766234201bc38106fa05f458981be8067331466690a5193500ae3df838c800f02bc1218f7f0c960c5c23a8a070056001c1b8837d06f60b1458684f10ca201e401980e503b207fc08683d100dd00ce3288033078e00da03cc6f312a626a4090811a80672cc44a983a6800f02bc0158a07172a192c00388bd0e9a0cd473686c304ea074c43240079efe2e54057802b0c9611d4151824309e2194418b8007023a03940ec810b1c7607fc086811b07a21bcc03c838304ea00ca03cc6010ca20e040ba81c70bda02ca003c64b08ea0a8c1218b950ca20c5c03c838304ea09fc24690b90ada06ac0de80330de6001c4d440798c9611d41518243172a194418b8f490702072c3ef842107a609dc27080d50672095c1c2807881ab0754162402b940e192c23a82431efe2e54328831704c6099c1b7837106fa0dec2be86bf00560a041938647099e152a057c0af04863dfc5ca864b0ca20c5c5038ad9046e3afc1b7837106fa000c16785b50af206a405f813309b23f340378277220102be7bf84f1140e07f4057811d03b20354387836106de222408d86f3055a05bc42b87ae823726a45338ad5159225940f0820c81ab3d2474f8fe8815f281c0fe8b950c9611d457c8ad9082e03fc16e835b015e0dc478f837d0352046c1968281078e3c8c0d989a1130226540b589a4815f0d6c20b8a0715b203fc16e84d903fa2e54325847515f216cc0f682431efe13c438787df0672077c0fb8f491d3e09a436286f10e22111406a8403015e284c572877315aa05ae24182a6815f1bcc057816b12a90d6e20b8a0715b203fc16e81fd172a192c23a8af91efe13c43bb836106e206a408d832d05020f1c791844508060ab44d48ad5159225940f08820855b07b43798f790f961f4438b877f15761e244a682ad0bb61e6c1ad4777882e281c56c80ff05ba13640fe8b950c9611d457c85b303da090c7bf84f10e1e1f7c19c81df03ee3d2474f82690de21c4422280d508061ddc0578ac9104314f468140af8de602bc410477793422afc52f893d06260672057c55f0eee3c443378dcd0c1e215c0578ac48b5716642d58e06964323041d68e14960f1e243e586728fa71f4c339464d860e197c0cc84b118ce37042ef876d0ee21e3c38f85710c99173658384190c8218ec10985cc8e831d0424e42f18c96009411d82f09527)) (q (ReplayFast.packedGroup 6 0x13242348a8d10be43bc55a84f509563b8c4d3406f800e01bc42f857b077a2832037c06f0992031c039803d12c62ad432f8f7c80e713245ca8f7f0b2613c40f6807301ce1ff404d40e78ee62b9455b84cb1549026e04d87a10d223b5453b8abd1531026e5458961156626943218aa1095638bc1e2809b0eaa057c3b084ec818f01bc00381350ffa031c290896304922ad45798f7c818f13247bf83bd09e207b407387a10f0e3b5453b80c71561039e4b08ab314c62b7471784ab0ae62a02039c91f1efa2822037c00709922bd45468a1115c6217c01e89630cbe140c3d087b90e8a1a443b389a700de2a8c23f8439013a10d42018abd07b60d543568ac680df2bd44d3803d0cbe217c532873f158e07f4086405793de176c4d9403581ce27a2003c03500ae001c1a389ce80af015c01a8a8280b7415449d4057800e002401a877300ae13f42a38f5d0ffe360a02bc035000e017400481b70f01001e01a8007151900d602d80350dc200d402b82fb00b60d244aa85c515aa268400485010caa1eac3d487570ec2430c55f81470e562ab202bc03500de2b4201ac4c90266016c2878009000e16bc01a851d1606015c03983ad1dba0d1c0f240738a3a00240a484710702116436684190b9a18f4322825b0391015e780834700e500d602d80090a1e19543d9877f0f523c443d5876b0266089401a8007000a07b402b84b50d9a11643c4405780ae1bcc2ae866f08de1f12099c03500b6001c0a281330a3a002428786550f6607b40a68471108a0d44491414d85f605260f680090caa1ecc3bf87ab0eae11c40a4886b00c21c043958702829300f409a87fd1576334415982a9056a32ec66590a90001051601a8145028f001c17d81470a4621ac2f2414785f6001c170886b1b0e018409d8234828b016c01a81338a1e002417d86550f561dac02b86f3094d015e4d48a671b822b2201ac06f00b6002428786550f661dfc3d487611e221ec43c38ae508c23e747bc90c3078a2ae40fd8add06c22b14550822f006a015a02dc00715a6132402d411b8aaa111208bcfab01b721747ce405b80b60d1408b80071422087457388ef11e2036c0198ab481b72b9c2a384fb0cbe284425a80db15461b34469842b160e0ae41978dcc822f1324003811681fb049c07e411795ce2b1c4d3854109622994085826e81fb1aec3c8405b8992001c02d89e881b713ec2ee847d1529016e02d800715ce036c0038ab514ca0c1c07e410d8856234c56f85730bd610ca07ec65f09560d443e887490f721ccc2b8857b07ee10aa06dc06f000e2b8c17d84b505c221ac29a813b0d5a179420c80da80b7016c003806f14222b1c5718e1f038229942ef89a722722b7a02dc00701fa26cc4be89f113ba150418b810d02aa0d3438684fb13e22774413883f00b6175c4f6864d138d016e25885411da61ebc1f2805b0386078c16883c2821b211c4898f8703c204843bc86cf1f06271a07ec00700de209c57384fb158e2b8c4d38a6505f6150407e810b8c9a10aa07ecdcd03be0e0c1b087ae81ab12d406a40e7868a258a02bc00909f21b3402b8361150901be03780e70c16002449e85010b3e11c2073c06f000e2b4a06acfd3041101e62cb879280df1324003848309f607b403785db15fe151c4518ae680df284c508854700123d7201ec96506922b9a019c5070a8e0d4450f88e50fa21d8c3b2848508ee1ccc33987570ef617bc5a5855f024e214a00cc5470aba2bec74b4007800e00647b382248033001c03782251efe192c04084f1172a164c328827104f609f40a3830d034e374c01e8383031211e41b0837306de0ca40f681770066218400187890f2a1f2c00c807915ca1dcc2bf8ae080f307b43c487cb0ce60062019c64104160c6429a8e3913a200cc379893d0af639ec601403d9efe192c27881df02fa440419a82d706c20dcc1b78ebf03da218401e406f800e08945ca800704e2281c3258475155e08ac4408fb880db106c108406380de01e2018c247006100f63d18f110032373423080379d323b4c3b940338dce02cc01e401995aa39a456840078992192c0038f671efe2e5400c8081006600dc1c0837b05fe0bdc3138a93029205e40d0817f00da018c19b81770476005405384c313a216ec03c80d51332265c4ca81650d92268206ac1b1036602c610e8a0080f3273c0d8897880db3dfc549817f034205e4325808100da3e8c181807904a602bc37989a9159202cc22e87270ab2066464340af82d217c4408407993d627944bc89c5136215cc4ed85eb06b901b6058823a806f00cc003864b003202047b38f7f172a21ac01b836106de0df403c80d5044e0bc40d3806d0a6a094425d8e8521ae034c30a841e80db08b407380fd201a061453685bb21aa150c4cf81b31332265c4d4899502ca1b2201bc86b0c9602047bf8383030605f46b48a93066a01b406882e3071e14d41e9803700ee02cc379831304c900de4f589e5139e3a544ed4033800e2e54325803307020dec01b4033800e192c00c808103da3d9c7bf84f110d600cc1b0836f06fa041405780d5044e0bc40d3810b00c614d4030833b0952351486c85cb002a177c09c80ad021a268489681b2821b04346cf80b30ce2345c3e883511089043600086c10ce2345c3e58db91089042e3258361015e035411382f101ce40340c2807101fa) (ReplayFast.packedGroup 6 0x29220adcd5102c2057c5db86891bb102360038341131a001c445913f026a0d040ec81210cba19640ea81e30c7a13c41e2808d19d2165c51b8a51095636443aa875f0ec21b5c86184ed147a057c781408d800e429c048910507a60f4465c80d1019e00a40a88241011a059c0b0815b07da2c8a0ead13f0682076432c863d0cba13c44458007068a26e44e187d7078a12ac3aa875f0ec21b5c86184ed03aa26ea0f1c135000e0bec384812b078e02440f189f513ee0e941e28cd90d8a42342b541e385f604ac000809d1465076609a800700b606bc1a289b713e60bec384812b078e14fc51141d78eaa3c443ad87870b2e178c338831d0b2107560af8535032609820e9c00712120bbc49641cf8c5e3dcc30a84910b0d072677f90e50b4e1c2431e851f1f861f0407f41c794a2178452641c3a1c641a429a41178bae0a4c184811681ef03dc4f041bf800e3fba0dbc02711f21dd420e41af8c2224d40908992835713d440a419b9142079a0bbc2ab0d0d038621d8f2101c2127485883ad11f2208c57440038c020b8c3598002828b22ac061c145018505ce4c7812714710316062858c82df140c7c0416b800e3fca0b4c5470e45059e4198167166e160c5a3416787f60fd46a1414d953a24ca0a5c0151fad05260038368828f169422d414587f20f9c75a413f8fea19a209bc007001503a633f840c80bb27a410e8a1080b7016c003813e80b7016c3b98a8b036e1ac202dc0e912722a2c09b87730bc6016c2c98a8b036e01747f8867106c20d8c3cb838303e6294a09bc007145504ce0f98af681d3001c1a08a2a80b7001c099805b0f961f443ab877f12720d04074913f1c5e2892074c88b000e0d045178a2914d6261202dc1330cba13c44458a8b00ba03a449f805b126e44fc4808935123212ac2ed8ee281d3222c003805d068228bc82a8a29227e27cc4c28a250bb603a2099d02b0cba13c40db8a77095601747718994822f0d8c0cf40f19012447c1fc83df16d101fe0788c2280fb01fc03e80bb0026052a086c207045504163098f4081ef0cfc52140cd8176033482540db8de62232064c1d70fb9031622784de81872e6c1ef8b9e818318947a740bf9c2e227431740b7817a333a05ac2c9113a3dca049c97b12da25d44b489711a5625aa048c3d307a202fc0cd408f85da0f42045c3c5127d01de12d8f4e80df32e433b406d88ce181a018c025002608aa010cfc31a1a1ad2003c06d0042001c06280c3018202dc0118011107a08a41a388f3172a121c1d9889700f63d0434585ad049a189c018402180ee001c0378023003e004401088f30456213c0028d99112e21a42d483c51b42022c0478e8118c60aac70e407780de001c479800711b2368427e86550f523c4403b84c911e901de00f8011011e1ccc2f585df1016239a037c007018a02dc048808b0046007c00880210c963c3c2438f6711b2225c43483b311da129424183c5088610bc454406d800e004405b8803069223cc1a2883d1f86225c7b388ed172a368406280c301821f94036856d22020d841b98b8511ea239c06d8e6880db022c047827104ea024c42740678c0a3d3a031c9a3161e0f5c01ec1af1af206bc60a8c94806b176415f403180620cca015c65f0f02088c27e860f1eb900262a38116800f018c003802b006a00240f982251ede0012004c063006a1a4c0158007001243bc27b84c90aae176c01e4063800e00ac0f9806705f61a940314067806a001c01584c921de07b400484f700ce21bc2384067806a001c01590ef099200240338a0d080e2c1433f83ba80cf13dc01ec6550f5607b43c4402b899200d41a5803500560d9478a80090ca200f40f68acb00de2b2c004806d08e100ae003806705f62a9c01a80090ca2125401e874b141603441b7841100560e0a037c06f0d4204d43fe80010192143417a406f9fa62b6a036c4050a0a153c4824067806a185c2898651007a186400485db0a11018e0f98aa7226a0dbc06984930ad500d6264800700de03dc11280b500c628444f480350b5e122c10e90ef1641018e0038af5172a43fc32582250ffa04d40998063064a000417a8067154e189c89d406780ce22d41628b3080cf2c6c162807680c7001c87f813300c6019c5534063800e43fc44c8af5026a04cc1d68b95020a0bdc1198623116a123403681a900c504160038af521fe1ff409a8133021a192c112838306de041423d8137034e0a54113807700fa00fc00a81670baa3c7c4cf8cb280ef2cc403b8910826f08940128013218a3c7c03e80ad049a2bbc0e741339efe43fc0f7856522760df4317856d05c6281205ac06f01ee089405a8a1113d216bc2458a8d043a23f445340b5800e3dbc7bf90ff0c9612540f7913b06fa18bc2b680b5218904364d88345123d03de2d68b950b5a089450889e90b322b9c571821d05d2178c2d5887d1c59039e1e683d1073214ca063d0191d2d026e2cb85e301ed01be0378f6714ca001c4d38a1105f62a9c546809b156a12ac09384f5098e1d6c3aa87450ec2395c2b98adf09922b9c8618ac700c209442bd8aa3118204da04dc06f1ece2a341e28a65000e269c50882fb154e43bc4b1812101362b04551809d0002039409d83d1182206646c38ac6813743bc26482fb154e3d9c31982fd141623241b7842280e740342468f15051501be003806f21fe)))) (q (q (q (ReplayFast.packedGroup 6 0x182c032811f0cb618f40328f371efe182c02d848309f60f1403c81091dca0f441e98165004e033c730815306423572084c3c509f6154c882849d1dda14f40d68ac880db42dc32e40658c16015432d863d067e016c1a0806d00ca134c55683c503ae037627a8f0480cb3dfc32e865b067e0d0403280550c7a134c78980dc81bf0c8431a84ee81bb0d04305805b026a244445d809104ee0f1465f832118f901b603280550cb618f479b84d315aa3c4c09a809114f6022c67240658c16016c02a865b0c7618f432e8f371efe019412585e70bc6178403683cd07a244141e98165004e005c06787fb02a60c8442080dd0322224a06ec4d7031a29ea036c05b0496093406e806d063a162444a862d021233641ce8ce481bb1acc2d6827104ea037c1e28b69171e2e1c592831b02ea037206fc27504e2094415783e707ba037c73c831b1c2509461388275055e037c12883f31cea0c6c70642519cfe0c6c70d424d80b6093403686b3078a09541298e7f1aa20c7c44a82c904e209d41288e1a84ab016c59d8b25063e225410a8015004a224c1be818e84a71acc1f983e71cea34fc18f8895059209c413a8e0d04a31674157424d864216246a88b3b07e634fa036c7e7105a0fcc1f38e4680cb016c02a865b0c7a3cdc7bf8cb9118a0194036846705ca0b6417184a5070622542698f13063e0c7409a843118f5092e125824d1de23b7c1ee8bcc849b093476883e7176109361ec83f31779092e1e8910507a6059401380cf0ff6054c1908d4b1ace0fac6b141919e26172456b416587a20f4c0148906829f0e0c7fc908282530d0448841259efe3c4c0a740558252049487280551e6e0934556805b156605fc55b4129823a196c31e84d500aa092c1a08f130ff2240a092c055049a275c19f824a823f05fc02d405580aa3cdc26080b280ab015409381251e26241202ac0b1023a0154093824b024a047c09489a109ea151c5378a1f11ca0e843b2846f0ef6157c0ef8191007e11240b24129a1ca269208fc21321ca258202ac24b024e047c09483051342178c255865f09e6151c82a817f0752006485087cb090201543ce88170541093632d863d2131092e08e83b71efe28d47bf8249824e2632123c4f7098a43bc0b5423b813e143c1f842378cca07fa11acd1f0b12353a116c007137908ae2ed82be845325c423e8976844f261c3cf8988841f13ec54a402b8a8e197c107802a82ff13ec0bf41c594ae21bc0e2422389fe1fba096c025003e04b48494213867e24420b7d047083d031e258854d018e05ba0bfc483003101f60bf807c8417033c1054211836e186a023c0470ef9083e27e860c8247142c091420d8cc61cfa105c0d109d108260038eae82d304847fe414d8c16016a058c05b000e28ac1a08343067e02c449c8a8d139e237c53b40b1800e28ac02d830506860cfc54689cf21ca2654278836d14aa016c3b98219016228ac500821d0412273c54485a705f643947da872f0c6221643848bc309e2177c2fb846f022a40341208169029a00545418d9f21de3f0a058c05b1ece02c44e74209875e1dca103c5df0b21080e331826a83ff176c3dc41fd800e0cfc52741e98b2e26920f0c72918e906de65281fd036e07bc25681f501a61f7433e85fb03e6154c2d48116836f07f426485690ad607847a786770a4a19f431e83770ca60dd429981a70276203c24d80fb01ea080c0db852083c307fc05d8251017a15ac24d80e7101e0e1c07780f503d20dac2b484c9013e080c0e185e5026a078432385311662117a101c51b0b521c9411f8225000a092c4f441ff83d207f42db41e98ad607f4652862501f6069430e81e9094107f606781fd0ad6118c12841fd819e09442358a7e83f717844b341e78bb21ed20f1c5f90b150786324852081c70cfc51f40dd81ba2d640718b8e81bb037c06e8dc883a719ec1b386468037006c0e941d98706001c1bc41c99f56217412a41bb8b4626fa0cfc9eb043a284a00ec01d0d6d006e0aa801a80b30a4c18485730bc201643c5819e835f0bec1c186310c560ddc172867501ea174a08bc12b00e6045c1a080072046256a08bc12b00e6222c1a0895d022e0d8c497411780e604ac1a0888b12ba0cfc48781af0376255c2b9891d022e24ba0ddc12b068201cc32c865d126e0f14278863d067e243c445895d0376256473485970f9a1f3c3b2869106aa2af44a786cd128106ee32c863b00e6001c17d87090c6217d407a81c9093d06be2ef85e30e5e2562095c073000e2904046812b037606ba0eac007068a26da0ddc65d09e2197c003854714560f140dd900b131906ee2a3898d03c2048453587790ef61b3c383876503762c244fd82b7062906be0b58167800e2922095c007025605ac524412b800e222c525408d800e24a2039c007011a24a40468905011a01cc4a1808d02ce258409584952275059e0b3808d227e1974278888b128e182c02d83c5024e12ac26381d712c9059e046809b82d6258a039c08d123e05ac0468963084e059c03985dd013a222c89f813500020e5c0d7865f0626026c32e84f1227e059c04e8427011a001c371893512920f143848aab117602445ff8c2d064237d461c416783aa197c2ee816b011a0cfc36d816683ab05ac046833f1226222c48a4167922644fc48587311219006e1a2801a811b0d2404680070682) (ReplayFast.packedGroup 6 0x7c7b187710e3e38cc3f5407f80d6007c3fb406b80060214041851900d622bc43c8e330e3a1b54343881e80d7000c28c806b0ee21c7c719806b0eda1d9443b88750a7a06aa035c0891e11019602a8085011222fc258852f0ee2297c38f8e3280ab01544788065000613c40358a5f110e197c03f808110ee14643f585472016204a040c08501061af4409407f8bb6210a035c065010a021c23985db10990196032806b11f6237443f807f000e21b203fc085010e0c241b1835f00db1c7c3e9406b80da2e5403f865900d6226431d8c3d017e020420d808a817f08fc30182fb1521022e0428083010e02fc0458c09186e0f2c8b086d90c5102fe0408083010e311c8b081e08117020c2c1858518ca171c22840818112020c85a8c3a80ff3e3c366406d8006169c32b806d0832163c310844d01760182036c225010a020c003806b00da1bc403f84b5075a02046078c0915d6301a040c4bd0c820f2c29881030b92188c1c1407f9f0a0bdc05b8e6680db089404280890106021c6058c431852068429881bb17f21fa41908c3680d7072c246804701550196044808700ca238c52f88db1c661c6c3c685c080cb21ec0328085010e11ca032c003010a020c3818e330e3a1b5434381690e0214643f185d71009015646b88f100d60154032882500d601540428e330e3a1b540b4880080ab209432480850106020402a8e330e3a1b54343800710b501563248081010a020c02a406b904a1924042808306822004040806b1c66015643b81270d0e3dd402a406b810a020c38e86d50d0e22e2032c01f0fd5015643a80dd10ed014606888f6809f00441ca401f8682013c0328155009e007c03480510256001c02a85a7148e290450e8109077101561a28007137d007e028804f068a001c03289bf02aa04ac2d3805502aa04ac00f84f10b26001c50e8a35078a1f5c255875b0eaa1ce43b08e5709da15c4634816102be0ffc09190f3074228cc16f8a3a80d31454001406582aa04ac0ea85a700b501560038a4680a3001c4c6404f8692059a00eca150f7a0fbc40e40098d121362001c003003a00245598003003a2a2c00f81551e6e3c4c4748ae511d600cc56840098012206200fc003003a3dfc4b08341148d007600e865d0b4e3dfc00f8129137d007e00e8f7f067e0d14494401d8cba02c432d863d001204cc2d381551e6e00744f5883b106e277c269803313ad007632e85a7044a3dfc00e833f037500760998f371efe0cfc0588a4b1482151c27d8e268013196c00e801f1efe3cdc32e85a700fe013c5398d23026602c485385930c76047c02886270c420e0c16d81750ed2036c79085c9001201540624009949629040048a4480ab089404b822f00aa0c7c68c4055833e07241b18a6080a319742d38225017e03c409f8145063a06ea00fc65d003a02c48538f7f0b4e0f1400f83410425007e11281bb1252140c70d401d803a000c79b90a701620f141a08961003e3c4c2308eec803f13ec7898ad0803b000c7bf8a46800701940018051003a182c00f865b0c7a151c2a6834112aa25442b380e10a65014600f8e970f9a1e143b2801d0bc6182c32e859300b601ac1e280df177d007603290a70006007c02a8f7f016224a428180c7078a28ec67281c302b5000e001801f1efe3c4c058817f1481000e00f85e30cb63cdc31e806500da1974027800302ae09dc02883610ce21f3c34885930f9602c40cb87171efe18b413e860b0c7618fc005837d0316348c78981c5003a085c1469111129a022a028d13507060b6c0d3817b0a6a030a001c06d0486007c032800305e63dfc3f6804f14e63c4c0aa85e30c163cdc25983811bc2063c02880cf1712181c6f280691b5a068c63940039efe000c08fc37d0e79000e7bf80650cba01b40278a731a463c4c00f85930cb618ec79b838305b609a40ba8769000609c4061c0db012d000e12185e30c160a0411786b30006172c506808b06c6382c62a8e731d22233c57e408b8d62297a03fc15700fe308c023cf930705007e08f8f37003e011c8428f370c16047c03290a7003e011c02d865b0c7a120c1e284fb1dca127421d83410a66254c7764047808e053427d801f1e6e2b52028d0a70cba3dfc39e8de107063774347827500a2016c18e80c2808f007c03290a7023e182c32e8f7f008e022c39e8de107063774347827500a2016c18e81448117011c00f811f00ca0e8432e85931e6e077c045833f0162278c241825d0532158a045c1eb0cba3cdc7bf804f14e6054c04586b304e209d48098c331425022e1be87f080a304fc02d404f825a23e2023c11f00ca015432e804700fe1a240bd827719860c8464140478cba01940ab801f214e182c79b8f7f029e0e0c7fc8f93094a308c13b805b008e120c56a40479dca3bf42c48e60803f007c03290a7023e015479b8f7f1e26014402788a5026200940238d51063e0c8475b82151ca5014667280478682022a00fc0650cb618f479b801f00a23c4c53d829702620094440401f9e26196c31e865d0c1601942d690a7023e3cdc7bf8a7b024a0a5c355826d008e15a4098801f0d120594359827512ca058c2818a0282cb07bc30582810cfe123c53c8b0500b6138c1a081fa823f3cdc7bf8a4a80cb3cdc7bf80651496182c02d806500aa196c7bf865f0c7a134c51a84f51daa04262ed89fa80cb)) (q (ReplayFast.packedGroup 6 0x22455440a38582028a071c2491469037e1f780b081b70f8c05840d5863e13aa04fc0db01aa001455a809f1e962aca06ac005156a43e406a409f800a027c55a40db80fe275a06ac01f128d027e04f866514b1027e44585930c922ab404f822b1411032e2fe88f681932b4c0328ac6818f01fc4f440af944e1d42037c37d0fb9010e11a8d62806b031c02180af013e192403780c90b4e000c24e84f1003e077c06580d508fa036c42a8187030605f41d6884b000e164c189801d04e21f5411380350721036e49886650d3a258206ac09f0c9201bc00184f1003e077c06a88ad126225143328e9881ab027c0018855030e060c1d6884b132e049c54c40cb9536027c1e280cb08fe2b42065c59312aa215420a8aac815f001400f8963015e010a064c64903ea001c00584370b1502be0f881f30b5217cc36e80c9142e3e5a021c88b019602bc0b88042815f026c0f881eb000e002c1bf85ff0cf9010e063888b013607cc00380cb000a0354794804305121c9410280d1094622047a0834e80873ca40218bf5093a0f4405740d58516060424e87bb19e60c4c71240c7800a031c06a800d06e60b241bf8225220627a206ac0c70b5d032660e837f10e1031e7a785f3162e03247a7800b0bfe07c404640c58c4201d205fc46b017d030e13f8382815f027c1a78f3b07c100160618007015e027c00281bf02d607cc280800b111e03141048ea30f5a0d0c13589fa818b06bc38440c3800e027c06182e70792398c2cd8655037e1ec417d86910412120c062861e8187001c04f824f000e398c05786f7000e030c002888f08e218c410480c586860422061c007015e1bdc32a87b30efe0014237856303be002c4478471037e0e0c1ba8725068606bc0848a46815f164c32885a90b5e05ac05780070476154400282fb001602041b08343147619543d4871510a2263205fc82f084902be17d81f3226a12dc33a899a80eb19e430a8586800b132405780bf0cf61a141bb8061000a0894018869f0ca6374c0d3816b00ea07c429a90db031102fe05780c50cfa194431d863d0d9a001405f81b71e5206540638d870185031e0188225034e040c52d838304f609e45fa834e818b02bc31d86750b9602bc31e86cd08f20012061c3b5016214742d4849d07c102fe81884790a9102be264870b025e1bdc12384708137007c04d408d803e01fc488408b86ea17ec33e405580aa3eea043c127079e0c5203fc07f010d00d6332830706da28dc01a8a3080ff01fc79b84f1067e0d1400389290112287451a8307131a168c1b6407f867e001c52580b100fe022c044833f068a001c43180331469022e19f8345011901fe19f8345000e022c03f892700060cfc1a280070a3624a2045c33f068a001c0458927000e0cfc1a28003124214544928243122e087407383c50492089409a8cb68117000c19f80070112146c55689f9043a0cfc003800309e2286c1b6898a80db01b485d40898a32000a03fc33f048601fc00181bf02cd01fe03f800709e2021c28c851b067e29040588007146a001c29e81ab0ec61d5c1248d92810f0d1c003833f1491020e1648e17070501fe19f8007147500ce02a803280bb076c3ee405b834a3d3a02bc01f12a1006e5518ac715c637043b78d76801b015c00687dd010e016c003801b0a7a03da02dc08313b9015e3ee805d010e016c003801b01ee0034005807f0cfa227402b80890d1e0c0416c8d7f044a02ba044c38303be022202bc9dd12fa015c2b740899122001c041833f13fa263c2ed826f033a3734254811d1fc205ca00dc7dd00ba006c00381f30706002c347867d034a15aa043c05d0fba006c0068693010e07cc2ca8347000e0d0c4d58a190bb616f4238408780ba1a4c00680070dc20d1c27e85950caa1eb41a189bb040626aa02ec1bf0fba006c003800b00ba020604082db0bd101760038e170fba27a43ee800d0036001c04380f7010614f4003805d044a29241188dee810f07cc30483828107001c071408185fe2a5a03fc00714420cfc4e3405b83fa279a006c07f0b5a016c00681eb026e07c403f83bf1ee616ba03fc05b00fe003444581f1036e14740418a750101020e00386b9073608e45394081891606fc02e8e2880ff003402d885500fe156c25a80070cfa227429a8b89000e122c0df8225028e05b44e0407f83e2362c0ae867903c616c202dc7dd003500360db801f000e003400d80b11222000c44586491ee60e0c19f851f116a2274311825b124e24ac06a87d8801b02040db8007070619f4006888b0a3a01fa006c083000e002c1c18081036e356c12d8e3d0c4632e405d805b1bc2021c28e8657011206245c481530a7200940098113001a170c8854089800e1ba411c8393100e001c0424087800e12f486d8189021e348c042c01d0faa06ea041c383010206dc07980830a3a252c44540838706001c03fcfa100fd02060038383096a06dc33e853501ce096c5c4807f010203cc19186c681030624268813b017638f41a7407f8a6a2e240c7902f031501ae57381b715a5015600380550686219a032c53d1e1212c41e284fb2011015602a88f10006145428d8065003e1fca032c00309e2146c032801f0fb5019603286d10eb2049c7824065810a020c343405580ca015403588cd01123c2402a806500d61dc438f8e33110501ae042806b00fe) (ReplayFast.packedGroup 6 0x54016823d007e01fc058860b078a017c27d84f5135e2ab424a81e50155017e70d8ecb1ca63a6c63081d1014500b627881870a3601fc00e838306c227ac16389de8023000c32c863d01ea232c28d803f0162061c7c5801d00fe00442338625093e0e0c22390d708061b34019806513bd004603f80030cb218ec31e800701ea01ec00a823d0662232c28c802d0022146c0aa803f0d7202c403e8187030a007402f84910c5608cc87481bd00fe0f1462c89bf064230e465f8e311b7e37a415580d880bf03d403d8013002a00fc4658187030a3e2c05b849f20d6079414e8ff908c6174429981a71346024a00ec0070039009e18782ba803b006c324801d00063bfc28c808c803b006c32481070036192400580270172017c00e808b00ea17cc05f862300c602041bb858702361104052807191c20eca031c01b0c923bfc046405f89220312013c01b0c92196400e801b0c9220d477f805f00de000c04e8677004e18840468225007e0eb4058818500c634c403f81e50452384202fc07100360eb4058806f0c923bfc05a83e90cb23b0c3e4805f070618b40ee90db1ed2074a038c01b0c923bfc17f86591c7a0dec7b9401d8036192432d801b003a3d3a02fc22501090076064801b00be03040638649003a12d41c78538803b006c324865900360274324805f0182031c28f8f4b044a02d42fd80c9020e002c06983ad0f9202c4057862100e200740dd87d521b62e2429d4071816a01c40cd85328193006c02f80c1018e017429b40c78c9220bc0b740c18782006c0638499018219240f181ce818f02bc02f801b0c923554063862f0c62169c05a822503c602ec06480a503360372064c0c70c5e006c3248d5503c602ec3188003067a169c11280b50bf602bc02f809d0b76091406480dd871e14d2064c0bb096a436c0cd851f00e21cd2063cd550036192408380b90c4601d205cc88b003502be02f801b0c92260a02fc05f003502ae07b8e92813b008c00d4099841e02c2002c0050699006e002801a810f12d40194005800e0012036c775006501ae299803280af361c0194029874a02c200dc0290066269c02b8a6500360834573402980da01ac00d808700522842043ca11134e01b455a812700d62994183801b15ce001c03f809b149227a40f982fb016244d427a80dd1f260db43aa8f6f0e2a2a8c46083ad0156444404e82a5189101b604d8057134e299400d8ae700da0834019406d934e284403586cb08de145c00d8ae70cbe2bb435683a108760a3c551405780d6026c0f9805680d7006c5698a6515ce01ac01989a702160832035c06b00362b4c5328ae7085a09cc0b3406b95a6059c532801b15ce0d8c1a9827300da1f2c215828d0e2e193c100406789ea02c202bc85f1ede10b200dc9a714ca19ac00d806b006606641838a1100ae2ad409380b109ea037404387550ebe1c5436b817707a9015e00d8ad3006b43bc04d401b803629943328a11006a2b8c03381ff0ede370401984b50d9a361c56f81930dbd006e00389a714ca006c4d38a65156a049c01a88b30cca026402b8a1081332ad40db8a751da9015e551809d15c600cc0cc81b90da602c43a281e68037292401a801b15a643bc02b4035813217cc0638f7b016202bc31d85c9080602e401a8a648173125408880c8806b026405789a70382031c17d863b0a920a342f98f7b0b92100c2378a49060a2844551842d006a027421a87430e2a41041ab40af87d2026606388f305f6026c0408adf142210ac53288d30ae60c1c330836121ce1c6438d878f0f1a12ac25885bf156a02bc019402995c62ad4573865f04d61d6401480dd0161006e5718aa300360264057c4030d5902663328d770e8e1d3c508401b8cca006a033c9a714222b8c55a8553024e299411b875d139500a64d3811d0242049c4b180991569008e324867b00461a62013c46d0209008e0118f370a2a146c09a40239e6e146c2a981171e9e119c324867b004603d432940238c923d3c33d802308ce03ec32940239e6e146c28a8f4f0c92159465c8023011a02c40db8007003e02bc1408a8f006203cc0d889048047192479b85651336145401186491e6e3d3c233867b0a2a0eb41d984970022161a011cf4f08ce00a40118027002e0eb405c806681ef38341588c5681e7192410840f183d202c2073cfcd097101867e39058800b05ac03090ef048e02c41a18004805703442094005800a292c52085470056291c1a380f7137d018627b834301e6039c00280b113f6292c51a80e3068e26fc07882fb00c21bdc38288b080c31064030853703b60b6a078c65101e2176c0a440f785f6001452580f706c220a41c140f78f8e300c2c98ef881e70014058803301e603dc8948e631f5e0d0c4c68a3501fa287207bc0e703e603cc05884f71ede03da079c0e7016203cc341850101ef00141a189fb1496291c2ed80f081e700140198343131a292c50e8a41041a193438240f19cba0d0c2d08a4681cf02c42808343000a27ec5198a4b0bba197c2cd847080f3165c05840578682258a019c00721362b1c00180330a36015a019c0790162015c55f80e702aa230c562807f0066276c7a58ac880f301e4058817f157d01e6564805701121924057888b01622afc30580e7000613c403c87dd21f60ddc51d899d118e16b45618305086e0db410c80e881cf))) (q (q (ReplayFast.packedGroup 6 0xe8406a84408053006c023802d00ae0024011801d000613c433186650f92027c0978127015602040148b0115e2295c6ee813b015d015e00d80471116164c02b802d1322199402785db1301015e00e89a4809f006c32482bc808f006c0118009155a222c2c98649000613c40038047024e29042558081098e1d6c3aa87870ec213b419082070ced011e00d80231341010e896836c807f12740048831074633741898e108073006c09982fb006e169c45b4019805a0062017c1330119008600d813300e5002600d80210012343c025906f01da0e0c00180bb017a14641e384cd000e023439283790cae144403082808043006c0018009099a14640348021211a001c00f808d0086127407083ab005e043403086a30cae013a017c01b0006146400f800900d20084046908d000e010c4988ddd02a2127421380e10f4e01fc79680b508de134401f8039005e016434a86970e5a3fdc02b83131c8a02846178c07008e30b202bc01b00060024268802108de146484680b51e5a01a404680070086038424e84271bba054400f89310f4e00fc01c885700fe00043cc81a300ae00ec6444057855611ca01cc01b0006146400f8307223a001c00484d10742130427880a50e6e1c5c02b8b2500022c7c58c8b27007224a422a831f06b242ec35387c280af0c4c59a8101161500fe01f8b5106262c7201fc0071bba054424e842700fe015c0008ca91956035c3cc89290716115434a872d12c200fc2044057862636dc68484e71b75011e03d832a806f006c7b380428043006c0018519011a001c00f801b006e006c0018519008e258400d80030a32241400d80030a32002485384d100d225540168020809f006c498888b016d011e00d80090006146403481f70d8a011c00d80690006146432b80090d8a07dc2668061070214b4140404787021c92021c01b0b4e1c2201bc5a70df100860408ce318be06d46eb40098036000c28c80430012021c0368021017604ec02b4009803e006c03480030a32013c0638663008600242788089000e169c13b88bb12c2018c02381df0d1a00dc44f40478036002403480030a32031c02188bb008e169c0488f51078e030c7c984490f8202fa027c01b00061464331800900d2195c2c9801d011d010e00d80090006195c2c9851900d2010c03686630192169c02787a71bba039c0038b3100c601dc00d80690006146406380478036000c28c80690b4e1e9c04b8457008e129204bc01b0006146403485a70f4e195c105838304ea025c494404f8036002406485a7008601b433180030cae164c28c8069009e007c047c06300ef258434080d280c7006c001851910ad013e00d804300da000c28c8069011e032a021c01b00061464046801b00c6010c0018519029601a400386af01b2013c02fc0770035013e00d8003003e00240318657008614640a5804f000e1abc06c90e9096622942678511003a03941e88069089220c406f805f208e03cc06d405f8036007c17c867f0ca6017402f40638036010c00180090a32133c32b8429000e023435785110501010e00d80030012146407283d100d2010c06485a70f4e032c0ac80568087006c0018519011a001c00d80030a32002435785a701ca0f44267814b0cae01a445280d904ea0be417984b301ee1d042248f85003e20c406f805f0276033c05186070086139c06e405f80be022c0318d9a81ef006c001851902961abc1bd80d881e7022c06e8d4e81bf0a442a28c5a81bb20ac72840db88862c540078b8b16da0aac48d40d984420e0a004c01b000614645ca80c90cb2222c31e800901b20e0c26c8f930d5e052c46a40d98036032432c863d1116000c28c806905f20bec06c86fb01223d4c3e080ff00da007c05fc49d1062031c05f83131c45036600d80c90cb218f45ca80030a3213640a586af05a9002600d80c911162e54001851900d23d2421883d3001241dc1bf912305f6377402b80cb0036222c891805716f6007c09580c7012d002600d80030a3201a40fb80c90cb218f45ca80090e49035681c849c8197032c05140d392aa00b46b8405f97162df459f805f1699028e0698bad178a028c5dc40d381a6037c06d8ecc81a73b640458ee68197007c06340c98112006a063c54d0a7a257204dc1a10206062203cc09b011900360038283001900fe03c803e818b035433940ab9eb2206c04080790155018e75a8e5100c639f2060c07d0c8d02e66778cf70a523262033c0671da9026e04d8073803e01cc011800710ae02e205fcce719be028c67840b992c2259449485b9126102de48f895f12ca0ebc49440738b4e01ca01ac01b006a04cc00f8904806b006c01a81330ff100d60348034816b006c2c980b7016a0c5c04488df211a1c22044c089011902de07080b500f211bc2c9800301121964266864915ca01ac07884b10a9a045c0fc8223126102d605a8593025502d62c9902a816301d403540af80ea00ca055c3fd0161029620080b081470f5c058409d890a02c2049c4770161022e1ee80b0810b0f6c0584081878a02c203ec527097d01ee29381a8806714dc0194075883200ca032c0d10195018e03f86fe80bf01fc819405980fe357a002c07f0009010604f8ab6807f175c02c402d890602c2008c46f1f1600443138f271196010401684db08de3e2c00383310022189c37288cb1e4e) (ReplayFast.packedGroup 5 0x13c4004819f06da2762008c01b001a002403f808d12d625cc4b6897f02660d8c09e89a08017006c002800f08de003400184f10012004407a8115201a008428f82fb0b4e3d9c00580390c560e0c65c8491088e1bf41b082e500ea405c00989a1053626a2009c9a3161e02141cf8cb0800b006c007800922822204002801105f6169c7b38fb51c8218aa002c009001e0eb421d8495228222048498d231e5a3d3400680370026001c03f801f011a08f40c4862d02a60e0c00280330c4a03344d0897f0a8221ca009c01b0012000c04d851e801f006c007813300f1003e00d800d001212746ee800f087e10ec00387e10706115c01d80d1005600cc009905d02aa002484991411a46054c44082410012001407880b9028e038a002c1b3181a1c84188831d0dd61c4c002401380360024001865711c2424c8a0807d004d003e24e800f01ea12940688a2c801f003c6ee800d0e8202f407d81d8801f006c6ee849d001a0024001880d01aa034401d8033000e2a3c7ca802b1ff200540098017070609041878849050e15f432b80c0801b006c00e86490046015c003800f001a12746ee802500523a7c252810501ea03bc223802d00f635d403a838e805b268c587808b0c7100a600d864904161f72012c01b0012001c0058023003a00346ee805b0c9200a403f89e7228201c4440875114f9003600d800f0c9200a400e807f13ce0024003804700ae0034849914100e222043a8804b008a0a04214803d00ba069a006c01b001e1924014801d00fe279c003801f12c20034806802505f210a40538189002627fa012c01b201a00a400e807f13ce001c3248025014e0054024875105010096806800f0052007403f89e7000e03ac35481890c5a009401880d8801b112400d800f0c92011c02b806f005a00f402e800d034e046421b838e805b006c0378029003a01fc4f3800701523c54056848d002a0362006c01b00de003c3248029003a01fc4f380070016007c011805d034e0034012803106ea1d44074803e801f006c3248029003a01fc4f38009000e002c00f80470046000c09a839302f2060c0c2880707a2013c02680d921d21d4402f82f909661124016858b0036033c823813b012a003c217808b05221372027c009002a009409c4047808e024c04e801b005200740048057008e222c2c9809f000e199c531801b0cca049c003800309e20db42558b4b0eb61d543ae87870e2a1d8450788e9148e087c10d9087010213b42ba814306420c7c0a080550b220b2c85d402d8052007455040298036011c445802d00ae164c0048023003a000c2788029009e2534506886f013e01942c080ab00ea)) (q (ReplayFast.packedGroup 4 0xc27889eb00271d8478885470189004600d807f0266277a005c01b00fe04cc116801b00fe003400184f10012001c4dc89c312d6151c0408f711d05001601a8009155a049c4d0400180360034001800501f21594005824300221e9c2528155030e05f40c1844b08ca119c00a801319f22cb46738c85000e022c3f08cdf19ae3d340e682d10001005600d800501f2000c2b2800b00221294233849d03be11bc00684f100a229a45068015024e312c4d040158036002400184f118962ab2009c0810025000602980008027006c00280f9000615940058011094a119c23287a7030605f424e800d18fa33ac00387e119a60144336831f038d004600d80090006147c0c380368017006c001800500fe00242b281df08de13c4008800b0a8e15843bc875713ae003e74189788017297c4bb83070029001603f801b001e0014313838306c2002c01b846f005e006c00184f1001200441638aad14be44b45668976802300344bf89c9060e004a002c01b001e002c01b8225000a11bc00184f1172a196431e8011010605b44da801d002e2aac21e801500d616044e2401d8036154c0998116802f006c32c863d172a003400184f1136a004c00a8099058e297479e876b088e100c29580b10e0a0d8c4e240158036000c278800900862ab2009c01b0006) (q (ReplayFast.packedGroup 2 0x2600780050016002400680b316961d7450981ed03fd003e0028009001e00240008ab2801f0104005c01b000613c400c4005801a002c0108009155a001400780018036002c2d380010df1004625580130ea9003e49e8ad50cbe019a005c08d00fe00244eb801100fe003c00d875509560044005807f001a) (ReplayFast.packedGroup 0 0x1001a0014007800915ca006c003800309e2269452380111d05)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30338 : (runProg 6 (evenMask 217) (s30338,get4 s30338 0) p30338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h50 h51 h64 h94 h96 h100 h107 h111 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u51 (R u43 Z3032 43) 51) 57)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s30338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4027 u50 50) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5252 u50 50) u86 86) u100 100) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1844,Z6911,Z1844,Z1844⟩,⟨(R Z2872 u115 115),Z7517,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z194,(R Z4414 u93 93),Z194,Z194⟩,⟨(R Z1017 u92 92),(R Z5686 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2044,Z7048,Z2044,Z2044⟩,⟨Z3317,Z7671,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u78 78) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1231 u86 86),Z6635,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u43 Z2250 43),Z7180,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3547,(R Z7849 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z583,(R (R (R (R Z4931 u50 50) u78 78) u86 86) u114 114),Z583,Z583⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z6815 u111 111),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u51 Z2619 51),(R Z7317 u111 111),(R u51 Z2619 51),(R u51 Z2619 51)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u50 50),(R Z5429 u93 93),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1921,Z6939,Z1921,Z1921⟩,⟨Z2910,Z7557,Z2910,Z2910⟩⟩,⟨⟨Z269,Z4528,Z269,Z269⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5740 u50 50) u114 114),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2079 u100 100),Z7070,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨(R u26 Z452 26),(R Z4801 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 Z1349 28),Z6737,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u100 100) u107 107),Z7223,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3606⟩,⟨⟨Z621,(R (R (R Z5036 u50 50) u78 78) u114 114),Z621,Z621⟩,⟨Z1712,Z6852,Z1712,Z1712⟩,⟨Z2683,Z7384,Z2683,Z2683⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4182,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u115 115),(R (R Z5488 u50 50) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6975,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7602 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4624,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5820,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z7101,Z2136,Z2136⟩,⟨Z3427,Z7785,Z3427,Z3427⟩⟩,⟨⟨(R u43 Z509 43),Z4852,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z6760,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2404,Z7266,Z2404,Z2404⟩,Z3670⟩,⟨⟨(R u7 Z710 7),Z5100,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u43 Z1770 43),(R Z6871 u111 111),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2745,Z7417,Z2745,Z2745⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4342,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z985 28),(R (R (R Z5573 u50 50) u93 93) u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1998,Z7018,Z1998,Z1998⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7623,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4670,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R (R Z5859 u50 50) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2196 43),Z7152,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3473,Z7818,Z3473,Z3473⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4891 u50 50) u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z6793,Z1553,Z1553⟩,⟨(R Z2479 u64 64),Z7285,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3716⟩,⟨⟨Z771,Z5176,Z771,Z771⟩,⟨Z1824,Z6892,Z1824,Z1824⟩,⟨(R u51 Z2826 51),Z7478,(R u51 Z2826 51),(R u51 Z2826 51)⟩,(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4042,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5271 u50 50) u86 86) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6919,Z1894,Z1894⟩,⟨(R Z2877 u115 115),Z7533,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4472 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),(R (R (R Z5694 u50 50) u100 100) u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2053,Z7054,Z2053,Z2053⟩,⟨Z3322,Z7676,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),Z4753,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z6716,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z7188,Z2256,Z2256⟩,Z3570⟩,⟨⟨(R Z593 u92 92),(R Z4956 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1666 1),Z6823,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u51 Z2632 51),Z7334,(R u51 Z2632 51),(R u51 Z2632 51)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4108 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5447 u100 100),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1925,Z6947,Z1925,Z1925⟩,⟨(R (R Z2925 u118 118) u128 128),Z7562,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4532 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1080,(R (R Z5762 u50 50) u114 114),Z1080,Z1080⟩,⟨Z2083,Z7075,Z2083,Z2083⟩,⟨Z3378,(R Z7724 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4807 u50 50) u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1379,Z6743,Z1379,Z1379⟩,⟨Z2310,Z7229,Z2310,Z2310⟩,Z3611⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5046 u50 50) u78 78) u114 114),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1743,Z6858,Z1743,Z1743⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z7389 u111 111),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R (R Z5497 u50 50) u114 114),Z973,Z973⟩,⟨(R (R Z1976 u110 110) u118 118),Z6984,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z3045 121),Z7606,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4636,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5827 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7112,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,Z7798,Z3445,Z3445⟩⟩,⟨⟨Z525,Z4865,Z525,Z525⟩,⟨(R u28 (R u26 Z1410 26) 28),Z6764,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u43 Z2408 43),Z7270,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3682⟩,⟨⟨(R u7 Z719 7),(R Z5114 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u51 Z1777 51),Z6877,(R u51 Z1777 51),(R u51 Z1777 51)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7437,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨Z163,(R (R Z4348 u50 50) u114 114),Z163,Z163⟩,⟨Z989,(R Z5583 u93 93),Z989,Z989⟩,⟨(R u71 Z2016 71),Z7023,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7631 u111 111),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4681 u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1195,Z6007,Z1195,Z1195⟩,⟨(R (R u43 Z2210 43) u59 59),Z7156,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3501,Z7825,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4904 u78 78) u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1577 u32 32),Z6799,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z7290 u111 111),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3733⟩,⟨⟨(R Z783 u32 32),(R (R Z5181 u50 50) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1828,Z6896,Z1828,Z1828⟩,⟨Z2833,Z7494,Z2833,Z2833⟩,(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4062 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5301 u50 50) u86 86) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6925,Z1899,Z1899⟩,⟨Z2884,Z7541,Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4487 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,(R Z5702 u100 100),Z1028,Z1028⟩,⟨Z2059,Z7061,Z2059,Z2059⟩,⟨Z3335,Z7704,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4762 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6723,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2260,(R Z7199 u111 111),Z2260,Z2260⟩,Z3583⟩,⟨⟨(R Z598 u92 92),(R (R (R (R Z4973 u50 50) u78 78) u93 93) u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1692 65),Z6833,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u51 Z2638 51) u59 59),(R Z7367 u111 111),(R (R u51 Z2638 51) u59 59),(R (R u51 Z2638 51) u59 59)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u51 Z926 51),Z5454,(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1937,Z6954,Z1937,Z1937⟩,⟨(R (R Z2930 u118 118) u128 128),Z7571,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4560,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R (R Z5775 u50 50) u114 114),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7080,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3386,Z7772,Z3386,Z3386⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4820 u50 50) u93 93) u114 114),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1386,Z6748,Z1386,Z1386⟩,⟨Z2339,(R Z7245 u111 111),Z2339,Z2339⟩,Z3632⟩,⟨⟨Z654,(R (R (R Z5067 u50 50) u86 86) u114 114),Z654,Z654⟩,⟨(R (R Z1761 u100 100) u114 114),Z6862,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2717 u100 100) u115 115),Z7398,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z5507,Z977,Z977⟩,⟨(R u7 Z1986 7),Z6990,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7613,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4646,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5840 u50 50) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z7124,Z2177,Z2177⟩,⟨Z3454,Z7802,Z3454,Z3454⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4877 u50 50) u114 114),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1459,Z6779,Z1459,Z1459⟩,⟨Z2425,Z7274,Z2425,Z2425⟩,Z3694⟩,⟨⟨(R u7 Z725 7),(R Z5136 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z6882 u111 111),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R Z2771 u125 125),Z7461,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3885⟩⟩,⟨⟨⟨Z178,Z4366,Z178,Z178⟩,⟨Z1000,(R Z5660 u100 100),Z1000,Z1000⟩,⟨Z2031,(R Z7028 u111 111),Z2031,Z2031⟩,⟨(R (R Z3233 u59 59) u64 64),Z7654,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4687 u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u32 32),Z6143,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,(R Z7164 u111 111),Z2242,Z2242⟩,⟨Z3517,Z7829,Z3517,Z3517⟩⟩,⟨⟨(R u28 Z565 28),(R Z4910 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1585 96),(R Z6803 u111 111),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2507,Z7298,Z2507,Z2507⟩,Z3741⟩,⟨⟨(R u96 Z801 96),Z5192,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1832,Z6900,Z1832,Z1832⟩,⟨Z2849,Z7499,Z2849,Z2849⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4076 u78 78) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5423 u93 93),Z864,Z864⟩,⟨Z1905,Z6932,Z1905,Z1905⟩,⟨Z2897,Z7547,Z2897,Z2897⟩⟩,⟨⟨Z264,(R Z4502 u100 100),Z264,Z264⟩,⟨Z1047,(R (R Z5711 u50 50) u114 114),Z1047,Z1047⟩,⟨Z2072,Z7066,Z2072,Z2072⟩,⟨Z3353,Z7712,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4772 u86 86) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1343 28),Z6731,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2284,(R Z7212 u111 111),Z2284,Z2284⟩,Z3593⟩,⟨⟨Z609,(R (R (R Z5015 u50 50) u78 78) u114 114),Z609,Z609⟩,⟨(R u65 Z1700 65),Z6848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u51 Z2673 51),Z7377,(R u51 Z2673 51),(R u51 Z2673 51)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4166 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z5471,Z964,Z964⟩,⟨(R Z1950 u46 46),Z6964,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u59 59),(R Z7585 u111 111),(R (R (R u57 Z2948 57) u58 58) u59 59),(R (R (R u57 Z2948 57) u58 58) u59 59)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4567 u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u30 30),Z5783,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),Z7089,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,(R Z7779 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4843 u50 50) u100 100) u114 114),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1390 u92 92),Z6756,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7262 u111 111),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3656⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5092,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,(R Z6866 u111 111),Z1765,Z1765⟩,⟨Z2738,Z7405,Z2738,Z2738⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),(R (R (R Z5545 u50 50) u93 93) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),Z7010,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7619,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4652 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5850,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7145,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3469,(R Z7809 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z548,Z4886,Z548,Z548⟩,⟨(R Z1470 u30 30),Z6786,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,Z7278,Z2463,Z2463⟩,Z3710⟩,⟨⟨(R u71 Z742 71),Z5156,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6887,Z1820,Z1820⟩,⟨(R u62 Z2786 62),Z7470,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4391 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1008,(R Z5670 u100 100),Z1008,Z1008⟩,⟨Z2036,Z7038,Z2036,Z2036⟩,⟨(R (R Z3259 u125 125) u128 128),Z7663,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4722,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1225 96),Z6427,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u43 Z2246 43),(R Z7171 u111 111),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3524,(R Z7834 u111 111),Z3524,Z3524⟩⟩,⟨⟨Z576,(R (R (R Z4915 u50 50) u78 78) u114 114),Z576,Z576⟩,⟨(R Z1605 u93 93),Z6811,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2550 121),Z7302,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩,⟨⟨Z811,(R Z5215 u86 86),Z811,Z811⟩,⟨Z1836,Z6905,Z1836,Z1836⟩,⟨Z2859,Z7508,Z2859,Z2859⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4028 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R Z5257 u86 86) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z6912,Z1871,Z1871⟩,⟨(R Z2873 u115 115),Z7518,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1018 u92 92),(R (R (R Z5687 u50 50) u100 100) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2047,Z7049,Z2047,Z2047⟩,⟨Z3318,Z7673,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4741 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z6695,Z1235,Z1235⟩,⟨(R u43 Z2251 43),Z7182,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3550,(R Z7850 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z585,(R (R Z4952 u78 78) u93 93),Z585,Z585⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6816,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u51 Z2620 51),Z7320,(R u51 Z2620 51),(R u51 Z2620 51)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4096 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5443 u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1922,Z6940,Z1922,Z1922⟩,⟨Z2911,(R Z7558 u111 111),Z2911,Z2911⟩⟩,⟨⟨Z270,(R (R Z4529 u50 50) u114 114),Z270,Z270⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5741 u50 50) u114 114),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2080,Z7071,Z2080,Z2080⟩,⟨Z3373,(R Z7720 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z453,Z4802,Z453,Z453⟩,⟨Z1358,Z6740,Z1358,Z1358⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7224 u111 111),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3608⟩,⟨⟨Z623,(R (R (R Z5043 u50 50) u78 78) u114 114),Z623,Z623⟩,⟨Z1717,(R Z6853 u111 111),Z1717,Z1717⟩,⟨Z2685,(R Z7385 u111 111),Z2685,Z2685⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4199 u86 86) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5492,Z970,Z970⟩,⟨(R Z1973 u118 118),Z6976,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2962 121),Z7603,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4625 u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5824 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z7103,Z2151,Z2151⟩,⟨Z3428,Z7786,Z3428,Z3428⟩⟩,⟨⟨(R u43 Z512 43),(R (R Z4853 u50 50) u114 114),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z6761 u111 111),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2405,Z7267,Z2405,Z2405⟩,Z3671⟩,⟨⟨(R u7 Z713 7),Z5101,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u51 Z1771 51),Z6874,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2757,(R Z7420 u111 111),Z2757,Z2757⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4345 u50 50) u114 114),Z141,Z141⟩,⟨Z986,(R (R (R Z5574 u50 50) u93 93) u114 114),Z986,Z986⟩,⟨(R u71 Z2007 71),Z7020,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7624 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4671,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5860 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2198 43),Z7153,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3491,Z7819,Z3491,Z3491⟩⟩,⟨⟨Z555,(R (R Z4892 u50 50) u114 114),Z555,Z555⟩,⟨Z1566,Z6794,Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),Z7286,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3718⟩,⟨⟨Z773,Z5177,Z773,Z773⟩,⟨Z1825,Z6893,Z1825,Z1825⟩,⟨(R u51 Z2830 51),(R Z7480 u111 111),(R u51 Z2830 51),(R u51 Z2830 51)⟩,(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5292 u50 50) u86 86) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6920,Z1895,Z1895⟩,⟨Z2878,Z7538,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1022 u92 92),(R (R (R Z5695 u50 50) u100 100) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2054,Z7055,Z2054,Z2054⟩,⟨Z3323,Z7677,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4756 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2257,Z7190,Z2257,Z2257⟩,Z3572⟩,⟨⟨(R Z595 u92 92),(R Z4959 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1672 1),Z6824,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u51 Z2634 51) u59 59),Z7337,(R (R u51 Z2634 51) u59 59),(R (R u51 Z2634 51) u59 59)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4114 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z5448 u50 50) u100 100) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1927,Z6951,Z1927,Z1927⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7565 u111 111),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4540,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1082,Z5764,Z1082,Z1082⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7076,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3382,(R Z7731 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z462,Z4810,Z462,Z462⟩,⟨Z1381,Z6744,Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z7232,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3613⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5058 u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1756,Z6859,Z1756,Z1756⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z7392 u111 111),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4228 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R (R Z5498 u50 50) u114 114),Z974,Z974⟩,⟨Z1977,Z6986,Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z7607,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4642,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5836,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7114,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3446,Z7799,Z3446,Z3446⟩⟩,⟨⟨Z540,Z4866,Z540,Z540⟩,⟨(R u28 Z1414 28),Z6773,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u43 Z2412 43),Z7271,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3689⟩,⟨⟨(R u7 Z720 7),(R Z5127 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u51 (R u43 Z1782 43) 51),(R Z6878 u111 111),(R u51 (R u43 Z1782 43) 51),(R u51 (R u43 Z1782 43) 51)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7438,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3882⟩⟩,⟨⟨⟨Z164,Z4358,Z164,Z164⟩,⟨(R u28 Z990 28),(R Z5586 u93 93),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2019 71),(R Z7024 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,Z7637,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4683 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u32 32),Z6031,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u43 Z2212 43) u59 59),Z7157,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3503,Z7826,Z3503,Z3503⟩⟩,⟨⟨(R u28 Z560 28),(R Z4906 u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1578 u32 32),Z6800,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z7291 u111 111),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3735⟩,⟨⟨(R u96 Z790 96),(R (R Z5182 u50 50) u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1829,Z6897,Z1829,Z1829⟩,⟨(R u51 Z2836 51),Z7495,(R u51 Z2836 51),(R u51 Z2836 51)⟩,(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4067 u78 78) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5302 u50 50) u86 86) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,Z6926,Z1900,Z1900⟩,⟨Z2885,Z7542,Z2885,Z2885⟩⟩,⟨⟨Z247,(R Z4488 u100 100),Z247,Z247⟩,⟨Z1032,(R Z5704 u100 100),Z1032,Z1032⟩,⟨Z2064,Z7062,Z2064,Z2064⟩,⟨Z3337,Z7705,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4766,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6725,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2262,Z7203,Z2262,Z2262⟩,Z3585⟩,⟨⟨Z599,(R (R Z4992 u78 78) u100 100),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6836 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7371,Z2666,Z2666⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4142 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5458 u50 50) u114 114),Z938,Z938⟩,⟨(R Z1945 u46 46),Z6955,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2943 57),Z7572,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4562,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1089,(R (R Z5776 u50 50) u114 114),Z1089,Z1089⟩,⟨(R u57 Z2100 57),Z7083,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,Z7776,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u78 78),(R Z4838 u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1387,Z6749,Z1387,Z1387⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7258,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3633⟩,⟨⟨Z657,(R Z5071 u86 86),Z657,Z657⟩,⟨(R (R Z1762 u100 100) u114 114),Z6863,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2719,Z7399,Z2719,Z2719⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4252 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z5525 u93 93) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1987 7),Z7003,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u28 Z3091 28),Z7614,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z333 71),Z4648,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5841 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7138,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3455,Z7803,Z3455,Z3455⟩⟩,⟨⟨(R Z545 u107 107),Z4882,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,Z6780,Z1461,Z1461⟩,⟨Z2454,(R Z7275 u111 111),Z2454,Z2454⟩,Z3696⟩,⟨⟨(R u71 Z733 71),(R (R Z5142 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6884,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u62 Z2774 62),Z7462,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3886⟩⟩,⟨⟨⟨Z181,(R (R Z4374 u93 93) u100 100),Z181,Z181⟩,⟨Z1002,(R Z5661 u100 100),Z1002,Z1002⟩,⟨Z2032,Z7033,Z2032,Z2032⟩,⟨(R (R Z3234 u59 59) u64 64),Z7659,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4688 u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1213 96),Z6155,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 Z2243 43),Z7165,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3519,(R Z7830 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u28 Z566 28),(R Z4911 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1586 96),Z6804,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 (R u51 Z2518 51) 57),Z7299,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,Z3754⟩,⟨⟨(R u96 Z803 96),(R (R Z5210 u86 86) u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1833,Z6901,Z1833,Z1833⟩,⟨Z2853,Z7504,Z2853,Z2853⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4082 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z869 26),(R Z5424 u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1911,Z6933,Z1911,Z1911⟩,⟨(R Z2899 u64 64),Z7548,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z266,(R Z4506 u100 100),Z266,Z266⟩,⟨Z1049,(R (R Z5732 u50 50) u114 114),Z1049,Z1049⟩,⟨Z2076,Z7067,Z2076,Z2076⟩,⟨Z3355,Z7714,Z3355,Z3355⟩⟩,⟨⟨Z436,(R Z4773 u86 86),Z436,Z436⟩,⟨(R u28 Z1344 28),Z6732,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2287,Z7220,Z2287,Z2287⟩,Z3594⟩,⟨⟨Z611,(R Z5020 u78 78),Z611,Z611⟩,⟨(R u65 Z1701 65),Z6849,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u51 Z2674 51),Z7378,(R u51 Z2674 51),(R u51 Z2674 51)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4167 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u115 115),(R (R Z5482 u50 50) u114 114),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1951,Z6965,Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z7586,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1101 u30 30),Z5785,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z7091,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,Z7782,Z3422,Z3422⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4846 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1391 u92 92),Z6757,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7263,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3658⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5094,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1766,Z6867,Z1766,Z1766⟩,⟨Z2740,(R Z7408 u111 111),Z2740,Z2740⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R (R Z5560 u50 50) u93 93) u114 114),Z982,Z982⟩,⟨(R u7 Z1995 7),Z7011,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7620 u111 111),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4659,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5851,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7146,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3470,Z7810,Z3470,Z3470⟩⟩,⟨⟨(R u28 Z549 28),Z4887,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1471 u30 30),Z6787,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2472,Z7279,Z2472,Z2472⟩,Z3712⟩,⟨⟨(R u71 Z745 71),(R (R Z5166 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,Z6888,Z1821,Z1821⟩,⟨(R u62 Z2787 62),Z7474,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4399 u50 50) u93 93) u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1009,(R Z5671 u100 100),Z1009,Z1009⟩,⟨Z2038,Z7040,Z2038,Z2038⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7667,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4727,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1226 96),Z6471,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u43 Z2247 43),Z7173,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3531,Z7844,Z3531,Z3531⟩⟩,⟨⟨Z577,(R Z4917 u78 78),Z577,Z577⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6812,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 Z2551 121),(R Z7304 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5216 u50 50) u86 86) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,Z6906,Z1837,Z1837⟩,⟨Z2860,Z7510,Z2860,Z2860⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4035,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5261 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z6914 u111 111),Z1879,Z1879⟩,⟨(R Z2874 u115 115),(R Z7519 u111 111),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4418 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1019,(R Z5691 u100 100),Z1019,Z1019⟩,⟨Z2048,(R Z7050 u111 111),Z2048,Z2048⟩,⟨Z3319,Z7674,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6713,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u43 Z2252 43),Z7183,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3551,(R Z7852 u111 111),Z3551,Z3551⟩⟩,⟨⟨Z587,(R (R Z4954 u78 78) u100 100),Z587,Z587⟩,⟨Z1659,Z6818,Z1659,Z1659⟩,⟨(R u51 Z2623 51),Z7326,(R u51 Z2623 51),(R u51 Z2623 51)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4099 u50 50) u78 78) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z5444 u100 100),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1923,Z6941,Z1923,Z1923⟩,⟨Z2914,Z7559,Z2914,Z2914⟩⟩,⟨⟨Z286,(R (R Z4530 u50 50) u114 114),Z286,Z286⟩,⟨Z1077,(R (R Z5742 u50 50) u114 114),Z1077,Z1077⟩,⟨(R Z2081 u100 100),Z7073,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3375,Z7721,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z456 26),Z4803,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1367 u59 59),Z6741,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R Z2294 u100 100),Z7225,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3609⟩,⟨⟨Z625,(R (R (R Z5044 u50 50) u78 78) u114 114),Z625,Z625⟩,⟨Z1723,Z6856,Z1723,Z1723⟩,⟨(R Z2692 u50 50),Z7386,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4212 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5495 u50 50) u114 114),Z971,Z971⟩,⟨(R (R Z1974 u110 110) u118 118),Z6978,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7604,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4626 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5825 u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7106,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3441,Z7787,Z3441,Z3441⟩⟩,⟨⟨Z514,Z4856,Z514,Z514⟩,⟨(R u28 (R u26 Z1408 26) 28),Z6762,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u43 Z2406 43),Z7268,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3675⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5109 u50 50) u93 93) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u51 (R u43 Z1773 43) 51),(R Z6875 u111 111),(R u51 (R u43 Z1773 43) 51),(R u51 (R u43 Z1773 43) 51)⟩,⟨Z2758,Z7428,Z2758,Z2758⟩,Z3879⟩⟩,⟨⟨⟨Z156,(R (R Z4346 u50 50) u114 114),Z156,Z156⟩,⟨(R u28 Z987 28),(R (R (R Z5575 u50 50) u93 93) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2010 71),Z7021,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7627 u111 111),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4672,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R (R Z5861 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2200 43),Z7154,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3498,Z7823,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4893 u50 50) u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1569,Z6795,Z1569,Z1569⟩,⟨Z2498,(R Z7287 u111 111),Z2498,Z2498⟩,Z3719⟩,⟨⟨(R Z779 u32 32),(R (R Z5179 u50 50) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1826,Z6894,Z1826,Z1826⟩,⟨(R u51 Z2831 51),Z7485,(R u51 Z2831 51),(R u51 Z2831 51)⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5299 u50 50) u86 86) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6923,Z1897,Z1897⟩,⟨Z2879,Z7539,Z2879,Z2879⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4485 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R (R Z5696 u50 50) u100 100) u114 114),Z1023,Z1023⟩,⟨Z2055,Z7059,Z2055,Z2055⟩,⟨Z3325,(R Z7679 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),Z4758,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6719,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z7195,Z2258,Z2258⟩,Z3581⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4960 u50 50) u78 78) u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1680,(R Z6826 u111 111),Z1680,Z1680⟩,⟨(R (R u51 Z2635 51) u59 59),Z7347,(R (R u51 Z2635 51) u59 59),(R (R u51 Z2635 51) u59 59)⟩,Z3806⟩⟩,⟨⟨⟨Z35,(R Z4118 u78 78),Z35,Z35⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z5451 u100 100),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1928,Z6952,Z1928,Z1928⟩,⟨(R Z2927 u118 118),Z7566,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4541,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1083,(R (R Z5768 u50 50) u114 114),Z1083,Z1083⟩,⟨(R u57 Z2089 57),Z7077,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z7769,Z3384,Z3384⟩⟩,⟨⟨Z470,Z4811,Z470,Z470⟩,⟨Z1384,(R Z6745 u111 111),Z1384,Z1384⟩,⟨(R Z2318 u46 46),(R Z7235 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3620⟩,⟨⟨(R Z651 u93 93),(R (R Z5061 u86 86) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6860 u111 111),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z7394,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4231 u50 50) u86 86) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),Z5505,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1981 7),Z6987,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),Z7608,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4643,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z7117,Z2164,Z2164⟩,⟨Z3447,(R Z7800 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R Z541 u107 107),Z4867,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R u28 Z1419 28) u32 32),Z6774,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u43 Z2413 43),Z7272,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R Z5131 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6880,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7455,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3883⟩⟩,⟨⟨⟨Z165,Z4359,Z165,Z165⟩,⟨Z997,(R Z5656 u100 100),Z997,Z997⟩,⟨(R u71 Z2022 71),Z7025,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z7639,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4684 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1204 u32 32),Z6079,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R u43 Z2213 43) u59 59),Z7158,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3505,(R Z7827 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4907 u78 78) u93 93),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1579,Z6801,Z1579,Z1579⟩,⟨(R (R Z2505 u111 111) u128 128),Z7293,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3737⟩,⟨⟨Z791,Z5188,Z791,Z791⟩,⟨Z1830,(R Z6898 u111 111),Z1830,Z1830⟩,⟨(R u51 Z2842 51),Z7496,(R u51 Z2842 51),(R u51 Z2842 51)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4074 u78 78) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5419 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6927,Z1902,Z1902⟩,⟨Z2888,Z7544,Z2888,Z2888⟩⟩,⟨⟨Z261,(R (R (R Z4490 u50 50) u100 100) u114 114),Z261,Z261⟩,⟨Z1044,(R Z5705 u100 100),Z1044,Z1044⟩,⟨Z2070,Z7063,Z2070,Z2070⟩,⟨Z3351,Z7706,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),Z4767,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z6726,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2280,Z7204,Z2280,Z2280⟩,Z3589⟩,⟨⟨Z602,(R (R (R (R Z4996 u50 50) u78 78) u100 100) u114 114),Z602,Z602⟩,⟨(R u65 Z1695 65),Z6837,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u51 Z2671 51),Z7372,(R u51 Z2671 51),(R u51 Z2671 51)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4162,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,(R (R Z5467 u50 50) u114 114),Z945,Z945⟩,⟨(R Z1948 u46 46),Z6957,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2945 57),(R Z7575 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4564,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1092,(R (R Z5777 u50 50) u114 114),Z1092,Z1092⟩,⟨(R u121 Z2115 121),Z7084,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7777,Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4839 u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1388 u92 92),Z6750,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7259,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3635⟩,⟨⟨Z663,(R Z5088 u93 93),Z663,Z663⟩,⟨(R Z1763 u114 114),Z6864,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2729,Z7400,Z2729,Z2729⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4314 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),(R (R (R (R Z5526 u50 50) u93 93) u100 100) u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1990 7),Z7008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7615 u111 111),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4650 u50 50) u114 114),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5842 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7139,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3456,Z7804,Z3456,Z3456⟩⟩,⟨⟨Z546,(R (R Z4883 u50 50) u114 114),Z546,Z546⟩,⟨Z1464,Z6782,Z1464,Z1464⟩,⟨Z2459,Z7276,Z2459,Z2459⟩,Z3707⟩,⟨⟨(R u71 Z736 71),Z5146,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6885,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u62 Z2780 62),Z7468,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨Z184,(R (R Z4375 u93 93) u100 100),Z184,Z184⟩,⟨Z1003,(R Z5665 u100 100),Z1003,Z1003⟩,⟨Z2033,Z7036,Z2033,Z2033⟩,⟨Z3255,Z7660,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4692 u50 50) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,Z6271,Z1215,Z1215⟩,⟨(R u43 Z2244 43),Z7168,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3521,(R Z7831 u111 111),Z3521,Z3521⟩⟩,⟨⟨Z573,(R Z4913 u78 78),Z573,Z573⟩,⟨(R u96 Z1588 96),Z6807,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u51 Z2521 51) 57),Z7300,(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩,Z3756⟩,⟨⟨(R u96 Z804 96),(R Z5211 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1834,Z6902,Z1834,Z1834⟩,⟨Z2854,Z7506,Z2854,Z2854⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z875 26),(R (R (R Z5425 u50 50) u93 93) u114 114),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1919,Z6937,Z1919,Z1919⟩,⟨(R Z2900 u64 64),Z7550,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z267,(R Z4510 u100 100),Z267,Z267⟩,⟨(R (R Z1070 u86 86) u93 93),Z5736,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),Z7068,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3357,(R Z7715 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z440,(R Z4777 u86 86),Z440,Z440⟩,⟨(R u28 Z1346 28),Z6733,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7221,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3595⟩,⟨⟨Z615,(R (R (R Z5030 u50 50) u78 78) u114 114),Z615,Z615⟩,⟨(R u65 Z1703 65),Z6850,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u51 Z2675 51),(R Z7380 u111 111),(R u51 Z2675 51),(R u51 Z2675 51)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4168 u50 50) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u115 115),Z5485,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1954,(R Z6968 u111 111),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7599,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4586,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5787,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7092 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,Z7783,Z3424,Z3424⟩⟩,⟨⟨Z493,(R Z4847 u100 100),Z493,Z493⟩,⟨(R Z1392 u92 92),Z6758,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u43 Z2402 43),Z7264,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3661⟩,⟨⟨Z705,Z5095,Z705,Z705⟩,⟨(R u43 Z1767 43),Z6868,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2741,Z7412,Z2741,Z2741⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4338,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R Z5564 u93 93),Z983,Z983⟩,⟨(R u7 Z1996 7),Z7016,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7621,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4663,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5857 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2193 43),Z7147,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3471,Z7813,Z3471,Z3471⟩⟩,⟨⟨Z551,Z4888,Z551,Z551⟩,⟨(R Z1472 u30 30),Z6788,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7283,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u71 Z748 71),Z5170,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,Z6889,Z1822,Z1822⟩,⟨(R u62 Z2792 62),Z7475,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R Z4400 u50 50) u93 93) u114 114),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1012,(R Z5680 u100 100),Z1012,Z1012⟩,⟨Z2041,Z7046,Z2041,Z2041⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7668,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z386,Z4730,Z386,Z386⟩,⟨Z1227,Z6511,Z1227,Z1227⟩,⟨(R u43 Z2248 43),Z7176,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3545,Z7845,Z3545,Z3545⟩⟩,⟨⟨Z579,(R Z4919 u78 78),Z579,Z579⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6813,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7305,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3761⟩,⟨⟨(R u1 Z817 1),(R Z5220 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1839,Z6909,Z1839,Z1839⟩,⟨Z2865,Z7514,Z2865,Z2865⟩,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4038,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5262 u50 50) u86 86) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6918,Z1893,Z1893⟩,⟨(R Z2876 u115 115),Z7520,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5692 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2052,Z7053,Z2052,Z2052⟩,⟨Z3321,(R Z7675 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),(R Z4750 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6715,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2253,(R Z7185 u111 111),Z2253,Z2253⟩,Z3564⟩,⟨⟨Z590,(R Z4955 u78 78),Z590,Z590⟩,⟨(R u1 Z1663 1),Z6822,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u51 Z2629 51),(R Z7329 u111 111),(R u51 Z2629 51),(R u51 Z2629 51)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4100 u50 50) u78 78) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u86 86) u114 114),(R Z5446 u100 100),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1924,Z6944,Z1924,Z1924⟩,⟨Z2923,(R Z7561 u111 111),Z2923,Z2923⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4531 u50 50) u114 114),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1079,Z5750,Z1079,Z1079⟩,⟨(R Z2082 u100 100),Z7074,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3376,Z7722,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z459 26),Z4806,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1378,Z6742,Z1378,Z1378⟩,⟨Z2295,Z7227,Z2295,Z2295⟩,Z3610⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5045 u50 50) u78 78) u114 114),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1735 u50 50),Z6857,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2710,Z7387,Z2710,Z2710⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4216 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),(R (R Z5496 u50 50) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6980,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7605,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4628 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5826 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7107,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,(R Z7791 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z522,(R (R Z4862 u50 50) u114 114),Z522,Z522⟩,⟨(R u28 (R u26 Z1409 26) 28),Z6763,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u43 Z2407 43),(R Z7269 u111 111),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3677⟩,⟨⟨(R u7 Z716 7),(R Z5113 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 Z1776 43),Z6876,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2761,(R Z7431 u111 111),Z2761,Z2761⟩,Z3880⟩⟩,⟨⟨⟨Z162,(R (R Z4347 u50 50) u114 114),Z162,Z162⟩,⟨(R u28 Z988 28),(R (R (R Z5576 u50 50) u93 93) u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2013 71),Z7022,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3181 62),(R Z7630 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4680 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5862 u50 50) u114 114),Z1182,Z1182⟩,⟨(R u43 Z2207 43),(R Z7155 u111 111),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3500,(R Z7824 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z557,Z4900,Z557,Z557⟩,⟨(R Z1574 u32 32),Z6798,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7289,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3722⟩,⟨⟨Z780,(R (R Z5180 u50 50) u114 114),Z780,Z780⟩,⟨Z1827,Z6895,Z1827,Z1827⟩,⟨(R u51 Z2832 51),Z7490,(R u51 Z2832 51),(R u51 Z2832 51)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4056 u78 78) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5300 u50 50) u86 86) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z6924,Z1898,Z1898⟩,⟨Z2881,Z7540,Z2881,Z2881⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,(R (R (R Z5697 u50 50) u100 100) u114 114),Z1025,Z1025⟩,⟨Z2058,Z7060,Z2058,Z2058⟩,⟨Z3326,Z7699,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4761,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6720,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2259,Z7196,Z2259,Z2259⟩,Z3582⟩,⟨⟨(R Z597 u92 92),(R Z4964 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1689 65),Z6832,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u51 Z2637 51) u59 59),Z7364,(R (R u51 Z2637 51) u59 59),(R (R u51 Z2637 51) u59 59)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4120 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5453 u100 100),Z917,Z917⟩,⟨Z1931,Z6953,Z1931,Z1931⟩,⟨(R (R Z2928 u118 118) u128 128),Z7569,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4559,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1086,Z5772,Z1086,Z1086⟩,⟨(R u57 Z2091 57),(R Z7079 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩,⟨⟨Z481,(R Z4819 u93 93),Z481,Z481⟩,⟨Z1385,Z6746,Z1385,Z1385⟩,⟨(R Z2320 u46 46),Z7242,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3627⟩,⟨⟨Z653,(R Z5063 u86 86),Z653,Z653⟩,⟨(R Z1760 u100 100),Z6861,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z7396 u111 111),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4232 u50 50) u86 86) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5506,Z976,Z976⟩,⟨(R u7 Z1984 7),Z6988,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u107 107) u115 115),Z7612,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z331 71),Z4645,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5839 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z7122,Z2166,Z2166⟩,⟨Z3452,Z7801,Z3452,Z3452⟩⟩,⟨⟨(R Z543 u107 107),Z4876,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1458,(R Z6776 u111 111),Z1458,Z1458⟩,⟨Z2415,Z7273,Z2415,Z2415⟩,Z3691⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5132 u50 50) u100 100) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6881 u111 111),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7458 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3884⟩⟩,⟨⟨⟨Z166,Z4362,Z166,Z166⟩,⟨Z999,(R (R (R Z5657 u50 50) u100 100) u114 114),Z999,Z999⟩,⟨Z2030,Z7026,Z2030,Z2030⟩,⟨(R (R Z3232 u59 59) u64 64),Z7641,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4685 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1205,Z6095,Z1205,Z1205⟩,⟨(R (R u43 Z2215 43) u59 59),Z7161,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨Z3506,Z7828,Z3506,Z3506⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4909 u78 78) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 Z1584 96),Z6802,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7294,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3739⟩,⟨⟨(R u96 Z794 96),Z5190,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1831,Z6899,Z1831,Z1831⟩,⟨(R u51 Z2843 51),(R Z7498 u111 111),(R u51 Z2843 51),(R u51 Z2843 51)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4075 u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5421 u93 93),Z859,Z859⟩,⟨Z1903,Z6930,Z1903,Z1903⟩,⟨Z2890,Z7546,Z2890,Z2890⟩⟩,⟨⟨Z263,(R (R (R Z4492 u50 50) u100 100) u114 114),Z263,Z263⟩,⟨Z1046,(R Z5706 u100 100),Z1046,Z1046⟩,⟨Z2071,(R Z7065 u111 111),Z2071,Z2071⟩,⟨Z3352,Z7708,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4769 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z6728 u111 111),Z1341,Z1341⟩,⟨Z2281,Z7209,Z2281,Z2281⟩,Z3591⟩,⟨⟨Z605,(R (R (R Z5006 u50 50) u78 78) u114 114),Z605,Z605⟩,⟨(R u65 Z1698 65),Z6838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u51 Z2672 51),(R Z7374 u111 111),(R u51 Z2672 51),(R u51 Z2672 51)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4165 u50 50) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,Z5470,Z948,Z948⟩,⟨(R Z1949 u46 46),Z6959,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2947 57),Z7582,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4566 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1095,(R (R Z5778 u50 50) u114 114),Z1095,Z1095⟩,⟨(R u121 Z2117 121),Z7088,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,Z7778,Z3413,Z3413⟩⟩,⟨⟨(R Z490 u90 90),(R Z4842 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1389 u92 92),Z6751,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7261,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3653⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5090 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6865,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2735,Z7404,Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R (R (R Z5536 u50 50) u93 93) u114 114),Z980,Z980⟩,⟨(R u7 Z1992 7),Z7009,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3105,Z7618,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4651 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5849,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),(R Z7142 u111 111),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3458,Z7808,Z3458,Z3458⟩⟩,⟨⟨Z547,Z4885,Z547,Z547⟩,⟨(R Z1469 u30 30),Z6785,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,Z7277,Z2461,Z2461⟩,Z3708⟩,⟨⟨(R u71 Z739 71),(R (R Z5151 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z6886,Z1819,Z1819⟩,⟨(R u62 Z2781 62),Z7469,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3942⟩⟩,⟨⟨⟨Z188,(R Z4383 u93 93),Z188,Z188⟩,⟨Z1006,(R (R (R Z5666 u50 50) u100 100) u114 114),Z1006,Z1006⟩,⟨Z2035,Z7037,Z2035,Z2035⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7662,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4720,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1217 96),Z6327,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u43 Z2245 43),(R Z7170 u111 111),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3522,Z7833,Z3522,Z3522⟩⟩,⟨⟨Z574,(R Z4914 u78 78),Z574,Z574⟩,⟨(R u96 Z1589 96),Z6810,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u51 Z2522 51) 57),Z7301,(R u57 (R u51 Z2522 51) 57),(R u57 (R u51 Z2522 51) 57)⟩,Z3758⟩,⟨⟨(R Z806 u78 78),(R Z5212 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1835,Z6903,Z1835,Z1835⟩,⟨Z2855,Z7507,Z2855,Z2855⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4091 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z881 26),(R Z5428 u93 93),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1920,Z6938,Z1920,Z1920⟩,⟨(R Z2904 u64 64),Z7552,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z268,Z4524,Z268,Z268⟩,⟨(R Z1072 u86 86),(R (R Z5739 u50 50) u114 114),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2078 u100 100),Z7069,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4778 u50 50) u86 86) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u28 Z1347 28),Z6734,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7222,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3596⟩,⟨⟨Z620,(R Z5032 u78 78),Z620,Z620⟩,⟨(R u65 Z1704 65),Z6851,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u51 Z2676 51),Z7383,(R u51 Z2676 51),(R u51 Z2676 51)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4181,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u115 115),Z5486,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1963,Z6969,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7601,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4623,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5817 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),Z7100,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3425,(R Z7784 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u43 Z503 43),(R Z4848 u100 100),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z6759,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2403,Z7265,Z2403,Z2403⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R (R Z5096 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u51 Z1768 51),Z6869,(R u51 Z1768 51),(R u51 Z1768 51)⟩,⟨Z2744,Z7416,Z2744,Z2744⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4340,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R (R Z5566 u50 50) u93 93) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),Z7017,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7622,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5858 u50 50) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2194 43),(R Z7149 u111 111),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3472,Z7814,Z3472,Z3472⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4890 u50 50) u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1473,(R Z6790 u111 111),Z1473,Z1473⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7284 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3715⟩,⟨⟨Z758,(R (R Z5172 u50 50) u114 114),Z758,Z758⟩,⟨Z1823,Z6890,Z1823,Z1823⟩,⟨Z2825,(R Z7476 u111 111),Z2825,Z2825⟩,Z3978⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4411 u93 93),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1015,(R (R (R Z5681 u50 50) u100 100) u114 114),Z1015,Z1015⟩,⟨Z2042,Z7047,Z2042,Z2042⟩,⟨(R (R Z3263 u111 111) u125 125),Z7669,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z387,(R Z4736 u78 78),Z387,Z387⟩,⟨(R u96 Z1228 96),Z6579,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u43 Z2249 43),Z7179,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3546,(R Z7847 u111 111),Z3546,Z3546⟩⟩,⟨⟨Z581,(R Z4920 u78 78),Z581,Z581⟩,⟨(R u96 Z1640 96),Z6814,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u51 Z2616 51),Z7314,(R u51 Z2616 51),(R u51 Z2616 51)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5229 u50 50) u86 86) u93 93) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1842,Z6910,Z1842,Z1842⟩,⟨Z2866,Z7516,Z2866,Z2866⟩,(R (R Z4026 u50 50) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30338 ok30338)
