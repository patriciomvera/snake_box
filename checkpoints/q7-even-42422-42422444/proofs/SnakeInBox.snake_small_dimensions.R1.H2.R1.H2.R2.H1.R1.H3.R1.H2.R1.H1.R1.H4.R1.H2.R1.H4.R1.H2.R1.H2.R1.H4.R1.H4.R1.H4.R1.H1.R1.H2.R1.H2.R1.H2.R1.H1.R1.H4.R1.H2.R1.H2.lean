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
private def s41121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 8560226081394077073430) (lf 90117)) (node (lf 15100813457) (lf 83565836730392) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 1117015860944044076) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 7231979435594699227144) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 756688309946753158) (lf 83565836697611) (lf 7674728328156437577760) (lf 756688309946753158)) (node (lf 97318121824393) (lf 8855355973274968883224) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 1008922871206674490) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992432) (lf 7453178237092054122508) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 1116985075625295912) (lf 8560145025396877279270) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 136347495497756) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544182333624451366932) (lf 9371999948313946046548) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 7453160227091591118868) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 112159514787912) (lf 7453376422963449479230) (lf 119307280507017)) (node (lf 11732696719070832476190) (lf 8265096200508301541416) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510338139) (lf 6051198663690790535176) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 7674755343157132083220) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3342703) (lf 6272631660065350516762) (lf 1335435)) (node (lf 1351717) (lf 7527028270378879615000) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1144014369366425654) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 891787499318853640) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 1008889888475185176) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 58827831877675) (lf 9371954879332323426328) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523156041) (lf 1008918473160097864) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023651) (lf 7453223273088327909388) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 123154631229484) (lf 8781559997477323096102) (lf 7748434236364146507923)) (node (lf 100067571941522) (lf 1080987063388209180) (lf 100067571941522) (lf 100067571941522)) (node (lf 6376022087) (lf 9372063010803357253738) (lf 6376022087) (lf 6376022087)) (node (lf 3326223) (lf 8781343814799604269076) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 981896878281670732) (lf 7674755369545411149892) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 9150666016837537234984) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 7231799291609604079624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 6272613643467817746454) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 8560172040397571784730) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1080947480969183256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 8634031089679745056822) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 5682263784414951669772) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 3892543499) (lf 7305793448880598712356) (lf 1433745)) (node (lf 26941055082509) (lf 1116985074618007580) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 1053965465221333064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712122600) (lf 7969786150348663422988) (lf 16712122600) (lf 16712122600))) (node (node (lf 116558434312324) (lf 981884783385329718) (lf 7674737340853250474026) (lf 116558434312324)) (node (lf 100617327796375) (lf 1116985074618040360) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 891802894427799588) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 8781587036667273412678) (lf 1302559)) (node (lf 46734412128323) (lf 119852807700524) (lf 46734412128323) (lf 46734412128323)) (node (lf 7315431461) (lf 7305631303900850290696) (lf 7315431461) (lf 7315431461)) (node (lf 3490125) (lf 7674593214670058078230) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 3408255) (lf 7305649331493499338784) (lf 1368199)) (node (lf 2751782921) (lf 981868287690752024) (lf 2751782921) (lf 2751782921)) (node (lf 12249124497688531386436) (lf 9150666024534118629430) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203907735727) (lf 5903633720499123699724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957261) (lf 136348770959388) (lf 8560262117887677497380) (lf 5435957261)) (node (lf 7449600047) (lf 1053942375476805660) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 9371954907919625748556) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271870) (lf 8560199054298754662412) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214797335) (lf 116557561364538) (lf 7969885249331675054128) (lf 2214797335)) (node (lf 991257) (lf 1080956277062320168) (lf 991257) (lf 991257)) (node (lf 123159866671256) (lf 1044953869060997208) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260715) (lf 7305766418486741418004) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 1117015861950873696) (lf 1044953867785846872) (lf 12819095703)) (node (lf 43435608825923) (lf 1053954470104891436) (lf 43435608825923) (lf 43435608825923)) (node (lf 925801) (lf 7305658325498614562824) (lf 925801) (lf 925801)) (node (lf 3473751) (lf 7305793441184017317910) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 1044917583902130198) (lf 286731)) (node (lf 2885984291) (lf 918817891967795224) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 1144042956669141036) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108036264) (lf 7969849198544423469064) (lf 16108036264) (lf 16108036264))) (node (node (lf 352267) (lf 83571943882776) (lf 891800693458386976) (lf 352267)) (node (lf 128104984289445) (lf 8265096191712208519192) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989319) (lf 1144030862041055290) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074417) (lf 6051252709085342334988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 3892674571) (lf 7674728331454972461094) (lf 1812111379)) (node (lf 16174686383) (lf 1117004865827602460) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 8855446081551400173658) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 8559964871516177481748) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394313) (lf 123151745351687) (lf 7969903271426765963326) (lf 119307817394313)) (node (lf 12819292319) (lf 9371900844932887904296) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 7453151213295266594824) (lf 6510338127) (lf 6510338127)) (node (lf 3227961) (lf 972858889681436692) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597603) (lf 3457393) (lf 8560027925209495666714) (lf 1597603)) (node (lf 335909) (lf 8633832914803465977880) (lf 335909) (lf 335909)) (node (lf 99135754527523827993837576) (lf 1008906378532159542) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130857655943338) (lf 909801897828368392) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112709673787525) (lf 1053925885017407512) (lf 8560036937906308562980) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 9372026936926361485336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434569) (lf 1144026463994478664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 6272640659568023879692) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 136347495268363) (lf 1044926379995152422) (lf 46731190542357)) (node (lf 303125) (lf 1117024657037197340) (lf 303125) (lf 303125)) (node (lf 1540282755513466902) (lf 936823497538797576) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3211543) (lf 6493974571253223391252) (lf 3211543) (lf 3211543))) (node (node (lf 86871821664394) (lf 1080976070084001868) (lf 936856480941473860) (lf 86871821664394)) (node (lf 11880072519325024026691) (lf 100060390408236) (lf 11880072519325024026691) (lf 11880072519325024026691)) (node (lf 12986944728738332016672) (lf 7969669054559328321544) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178821) (lf 720658410059857942) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 8560181047596826542106) (lf 13221601413)) (node (lf 783718705347707014) (lf 819738699897421848) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 129207314800843) (lf 8265123229802647207990) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523751535) (lf 6272559594774731063308) (lf 8523751535) (lf 8523751535))) (node (node (lf 1695883) (lf 116557292929052) (lf 882795693226885156) (lf 1695883)) (node (lf 11068532857727317475340) (lf 4832198684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132506252353741) (lf 1080992560946430024) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007723) (lf 7453367388276404027404) (lf 1007723) (lf 1007723))) (node (node (lf 100615582834835) (lf 1053942377423388726) (lf 909820589526040618) (lf 100615582834835)) (node (lf 135801968320663) (lf 7527091329569755938856) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 909820591472197674) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 738671709057744916) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 1053962168901124186) (lf 1044943972181196870) (lf 6375612447)) (node (lf 4899512325) (lf 136347495383084) (lf 4899512325) (lf 4899512325)) (node (lf 195720318058532) (lf 8560009900915381501960) (lf 195720318058532) (lf 195720318058532)) (node (lf 3244369) (lf 8781397859094644441110) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 6494001599448057430048) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 1116976278525132824) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 116553870278714) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374702) (lf 7231799293808627335180) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3288604689) (lf 819747500218302504) (lf 7010528451209908797478) (lf 3288604689)) (node (lf 16040468655) (lf 4832313372) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 9372062994310682837068) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 972854491634925580) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 123154631229498) (lf 909823888060923952) (lf 18143619751945)) (node (lf 34638576050203) (lf 954855485617012776) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554264) (lf 5682227753418909384712) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325))) (node (node (lf 53328528777233) (lf 1144037459110920203) (lf 53328528777233) (lf 53328528777233)) (node (lf 5302198343) (lf 981901273039798316) (lf 5302198343) (lf 5302198343)) (node (lf 8121098345) (lf 747672311242735624) (lf 8121098345) (lf 8121098345)) (node (lf 3440987) (lf 8560172038198548529174) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 6272613645666841002010) (lf 1138821)) (node (lf 12013838499) (lf 1053925882802176024) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 100060390441014) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 83572212432920) (lf 909815091967901728) (lf 1400971)) (node (lf 1044931881915957412) (lf 9371900836136794882072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027448523) (lf 1117015860944044090) (lf 14027448523) (lf 14027448523)) (node (lf 132507124957360) (lf 7231844329804901122060) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10403094675) (lf 9328721964) (lf 7453376409769309945894) (lf 10403094675)) (node (lf 16174686353) (lf 1080980466318344220) (lf 16174686353) (lf 16174686353)) (node (lf 972894631594852500) (lf 9372026973210245202010) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244301) (lf 6272586620770541846548) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134344) (lf 128652189450312) (lf 7969930293024530235454) (lf 972865490711134344)) (node (lf 140200551833775) (lf 9371927866530652176424) (lf 140200551833775) (lf 140200551833775)) (node (lf 8523604059) (lf 8559955857719852957704) (lf 8523604059) (lf 8523604059)) (node (lf 3440955) (lf 5903651740395191353366) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 7010528444612839030810) (lf 1409359877)) (node (lf 11275640994) (lf 819738698689380376) (lf 11275640994) (lf 11275640994)) (node (lf 50032947060803) (lf 1144014369366540342) (lf 50032947060803) (lf 50032947060803)) (node (lf 893035) (lf 8781587002582412951560) (lf 893035) (lf 893035))) (node (node (lf 112159649513604) (lf 1143997877296545816) (lf 765702102915039268) (lf 112159649513604)) (node (lf 128654538793098) (lf 92362869375004) (lf 128654538793098) (lf 128654538793098)) (node (lf 62128917192781) (lf 1080980466318344264) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 747674510265991180) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 100064886734902) (lf 7969786166841337839658) (lf 83418980732527781374738436)) (node (lf 3691405335) (lf 92362869407784) (lf 3691405335) (lf 3691405335)) (node (lf 6510288981) (lf 936825696562053132) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 7453205263087864905748) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 981901276059746388) (lf 1044942872669569092) (lf 18143888236565)) (node (lf 15235326147) (lf 1008906378532012076) (lf 15235326147) (lf 15235326147)) (node (lf 15101264032) (lf 5903651732698609958920) (lf 15101264032) (lf 15101264032)) (node (lf 3457353) (lf 6493992586751244533782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 8560199061995336056858) (lf 7231862348606289805445)) (node (lf 1384489) (lf 8264961083723387158552) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 9371927874227233570870) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523735147) (lf 7305577262904345001996) (lf 8523735147) (lf 8523735147))) (node (node (lf 1433759) (lf 119856096296988) (lf 7969885242734605287460) (lf 1433759)) (node (lf 3288719399) (lf 131948911886364) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 1144046255204073544) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 25502367852) (lf 7453376395475658784780) (lf 25502367852) (lf 25502367852))) (node (node (lf 819738705199775878) (lf 1116992772206690358) (lf 972870984309342250) (lf 819738705199775878)) (node (lf 1107986125593821334) (lf 8855256902879259574312) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287234073) (lf 936856482887630916) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 7969741118750436147220) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 936859779476357194) (lf 4228112407)) (node (lf 117111747289221) (lf 119852807815212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047012391) (lf 7231862342004387381256) (lf 7047012391) (lf 7047012391)) (node (lf 3391829) (lf 7453250300183650320406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869320014209030) (lf 123154362793995) (lf 7453250305681208459296) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 981868287690866712) (lf 57727112224777) (lf 57727112224777)) (node (lf 936861435992506508) (lf 131948912115770) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 675616916227932172) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 92363808899083) (lf 765703202426667046) (lf 10805715085)) (node (lf 12819226791) (lf 136347495383068) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9150566961834990714964) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 5903633724897170210836) (lf 3252619) (lf 3252619))) (node (node (lf 2214797321) (lf 131950724382778) (lf 972874282844225584) (lf 2214797321)) (node (lf 11585104749883086422042) (lf 1116985074618269736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002650) (lf 6493884492663606050824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244337) (lf 882786897133862932) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884619280) (lf 1144042957541720170) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 581699) (lf 1117009263874179116) (lf 581699) (lf 581699)) (node (lf 7047028777) (lf 7453250292487068925960) (lf 7047028777) (lf 7047028777)) (node (lf 3277151) (lf 7969885235038023893014) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 7453205266386399789082) (lf 1204359)) (node (lf 15235080355) (lf 756688303235072024) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1008906378532044854) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355992209000642732074) (lf 8781532959386884407304) (lf 13355992209000642732074) (lf 13355992209000642732074))) (node (node (lf 42333143965709) (lf 954846693215076376) (lf 1071944679627145248) (lf 42333143965709)) (node (lf 1044931881915941000) (lf 9371927857734559154200) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714443) (lf 1117024657037197370) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 8560009903114404757516) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 116553870049291) (lf 7674755353052736733222) (lf 12013723795)) (node (lf 483379) (lf 1053962166686400540) (lf 483379) (lf 483379)) (node (lf 5973368855) (lf 9150666047623862812768) (lf 5973368855) (lf 5973368855)) (node (lf 3211535) (lf 7453178241490100633620) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 136348770959432) (lf 7969885260326791331908) (lf 32437539397651)) (node (lf 1564833) (lf 9371954888128416448552) (lf 1564833) (lf 1564833)) (node (lf 105785658228184424664121374) (lf 6051207670890045292552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162431) (lf 7453178242589612261398) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3539315) (lf 7453340374375221149722) (lf 2483134469)) (node (lf 11275640964) (lf 954846689523761176) (lf 11275640964) (lf 11275640964)) (node (lf 99740291179273090748661770) (lf 9150503894947532996662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 1044909887320735752) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723245044590002182) (lf 2953019403) (lf 792723700679311396) (lf 81605370723245044590002182)) (node (lf 59926672416811) (lf 981877083783626780) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192721) (lf 1053962166686400584) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121032793) (lf 7969759128750899150860) (lf 8121032793) (lf 8121032793))) (node (node (lf 954846693886673028) (lf 918834388870463542) (lf 7674728333653995716650) (lf 954846693886673028)) (node (lf 34638307581975) (lf 981877083783659560) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 936831194120192022) (lf 6510288969) (lf 6510288969)) (node (lf 3293467) (lf 8560009907512451268628) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635348) (lf 1008922874092453972) (lf 8560199086184591867974) (lf 1279039888305635348)) (node (lf 14161633475) (lf 1144014369366392876) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 6051252706886319079432) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 7453223278585886048278) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 3506557) (lf 1071941381092261914) (lf 319495)) (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 9371954895824997842998) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735787) (lf 666609716973174796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 128652189450268) (lf 936838888755429412) (lf 1187857)) (node (lf 4228243499) (lf 100060390408220) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 9150539935839179931724) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884832075838) (lf 8781541968785162420236) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18143619768341) (lf 9060286522) (lf 7453367408067613327408) (lf 18143619768341)) (node (lf 991287) (lf 954855485616898088) (lf 991287) (lf 991287)) (node (lf 123709622493337) (lf 1044943973456347206) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326247) (lf 7305703368091958116372) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 1053965465221333003) (lf 8560262142076933308496) (lf 10805829783)) (node (lf 116561454579844) (lf 136347495497772) (lf 116561454579844) (lf 116561454579844)) (node (lf 196819561267238) (lf 738665111987978248) (lf 196819561267238) (lf 196819561267238)) (node (lf 3539285) (lf 7969849206241004863510) (lf 3539285) (lf 3539285)))) (node (node (node (lf 6198790635083801870468) (lf 83572212072472) (lf 7453340377673756033056) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 1116976278525247512) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 1080976068271767610) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 6493947545257412608012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 954855489308098600) (lf 8560081975002093977638) (lf 11879456905)) (node (lf 62125695672361) (lf 119852807815196) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 9150593983432754987092) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 6493929535256949604372) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 139647037456442) (lf 7305793463174249873470) (lf 84122774184073)) (node (lf 69823216705591) (lf 8855355982071061905448) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698561690) (lf 7674476113383164837896) (lf 14698561690) (lf 14698561690)) (node (lf 3391797) (lf 7969885233938512265236) (lf 3391797) (lf 3391797))) (node (node (lf 15100813471) (lf 1144046256076603504) (lf 15100813471) (lf 15100813471)) (node (lf 13356253318) (lf 1080983764853276716) (lf 13356253318) (lf 13356253318)) (node (lf 8121032777) (lf 7453277314084833198088) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 7674755344256643710998) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 8781587010278994346006) (lf 155653)) (node (lf 1008894837821472912) (lf 819738698689249304) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259987013) (lf 1144037459110920236) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 7305766411889671651336) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 83572212203544) (lf 7453376406470775062560) (lf 1138699)) (node (lf 128104984289447) (lf 9150503878454858579992) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302214727) (lf 1053958868151468090) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510795824) (lf 7674539165976971395084) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252833928) (lf 1116985075893731368) (lf 8781505954281794551846) (lf 7674638256168252833928)) (node (lf 11216124826914660876304) (lf 139646433034268) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1531270608053633044) (lf 9150666041026793046100) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 7674521155976508391444) (lf 3211529) (lf 3211529))) (node (node (lf 88520954912905) (lf 116557292929096) (lf 7674737351848366751806) (lf 88520954912905)) (node (lf 11732696719070564040734) (lf 8634031081983163662376) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034767) (lf 7010429355525432049672) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 8560199058696801173524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3375473) (lf 6493992588950267789338) (lf 1597579)) (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 918834384642572342) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411765419) (lf 8560181037701221892104) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 1008889885857349643) (lf 7453232293481722200100) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 9150638986443679940632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 1053954470104891464) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 7969732107153134878732) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 128652189450284) (lf 7969930279830390702118) (lf 1220629)) (node (lf 417829) (lf 1117015860944044060) (lf 417829) (lf 417829)) (node (lf 6376022039) (lf 9372063014101892137072) (lf 6376022039) (lf 6376022039)) (node (lf 3195157) (lf 6051252713483388846100) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 1008918476045942860) (lf 7969903274725300846660) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 9372026945722454507560) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 7305586267904576503816) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 7305631311597431685142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 100616656707747) (lf 1116976278525018136) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410282221763) (lf 8855392018564662329398) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 9328607260) (lf 7453367401470543560740) (lf 1695889)) (node (lf 59926672416781) (lf 1144006672784883740) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573325) (lf 1080987063388209224) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712122584) (lf 8560081960708442816524) (lf 16712122584) (lf 16712122584))) (node (node (lf 1237015) (lf 981884783653765174) (lf 7969885246033140170794) (lf 1237015)) (node (lf 105015642742935) (lf 1144006672784916520) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 936838890701586468) (lf 8120901657) (lf 8120901657)) (node (lf 3522845) (lf 7305649324896429572116) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 1144030862645379156) (lf 972886377472131142) (lf 2214846491)) (node (lf 46734412161093) (lf 123151745237036) (lf 46734412161093) (lf 46734412161093)) (node (lf 195720318353476) (lf 7453205256490795139080) (lf 195720318353476) (lf 195720318353476)) (node (lf 3408207) (lf 7969741119849947774998) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1630343) (lf 3441023) (lf 7453223284083444187168) (lf 1630343)) (node (lf 7046766631) (lf 1008889885857628184) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 9372026953419035902006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773485263) (lf 6051207673089068548108) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214731785) (lf 139647037456412) (lf 1044925280483524644) (lf 2214731785)) (node (lf 11879702699) (lf 1080963973643681820) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 8855491109851092566092) (lf 5704933443) (lf 5704933443)) (node (lf 17114775742) (lf 8781559983183671934988) (lf 17114775742) (lf 17114775742))) (node (node (lf 1677910025) (lf 119852807700491) (lf 891809489551409200) (lf 1677910025)) (node (lf 1405189058061467672) (lf 1116985074618155048) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1117015867454554264) (lf 127551604064350) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309867) (lf 7453340371076686266388) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 1117015860944044043) (lf 1071975465952723032) (lf 1318945)) (node (lf 4899528771) (lf 1080976068271767596) (lf 4899528771) (lf 4899528771)) (node (lf 991337) (lf 7453232278088559411208) (lf 991337) (lf 991337)) (node (lf 3490135) (lf 7453367393773962166294) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 1071939182069006358) (lf 286739)) (node (lf 2886000675) (lf 954846689523630104) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1117024657037197356) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907176) (lf 855758702299824136) (lf 16644907176) (lf 16644907176))) (node (node (lf 614411) (lf 83566776221707) (lf 8560181050895361425440) (lf 614411)) (node (lf 128104447385737) (lf 8634031073187070640152) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 1117012562409111610) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 6125039685380314759180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 9328607276) (lf 7969876236634862157862) (lf 1812127763)) (node (lf 11879653521) (lf 981901273039798300) (lf 11879653521) (lf 11879653521)) (node (lf 119311307415701) (lf 9150593986731289870426) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 8781325800401094754324) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 123154362794056) (lf 909831584642318398) (lf 720660063086346376)) (node (lf 17114325175) (lf 8634058103580927934504) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 7674512142180183867400) (lf 8523620447) (lf 8523620447)) (node (lf 3277113) (lf 8560262109091584475156) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 6272640667264605274138) (lf 7158066364012550996100)) (node (lf 368677) (lf 8855193843688383250456) (lf 368677) (lf 368677)) (node (lf 99135754527527676485877768) (lf 1053942375476953142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 129207784521898) (lf 7969930263337716285448) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 79174300680324) (lf 1080947482513244184) (lf 7231889378995314442276) (lf 79174300680324)) (node (lf 129204361715875) (lf 9372062965723380514840) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192783) (lf 981901273039798344) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691))) (node (node (lf 5704458261) (lf 136348770959404) (lf 1071947978162028582) (lf 5704458261)) (node (lf 169328146415636) (lf 1144046255204073500) (lf 169328146415636) (lf 169328146415636)) (node (lf 1540279456575832086) (lf 666609718919331852) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3227927) (lf 7010483405318030360596) (lf 3227927) (lf 3227927))) (node (node (lf 119857371897994) (lf 1117004865827602439) (lf 8560226106682844512324) (lf 119857371897994)) (node (lf 13356277955) (lf 918834384642424876) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 675614717204676616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293509) (lf 8560009908611962896406) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 7674755346455666966554) (lf 11074183301)) (node (lf 819747502366670982) (lf 7527091320773662916632) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8043708269824413548682) (lf 8634058111277509328950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 6493920523659648335884) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302663) (lf 116557561364508) (lf 8560172045895129923620) (lf 1302663)) (node (lf 11068532859376786243596) (lf 116553870049308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556881) (lf 1117021358502264904) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 7674728317161321299980) (lf 1007707) (lf 1007707))) (node (node (lf 100615985504407) (lf 1053942377691824182) (lf 8560199070791429079082) (lf 100615985504407)) (node (lf 855784546461073558) (lf 7822239234749645635624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972287513) (lf 909823890007081008) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277089) (lf 6272640663966070390804) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1080983766665396314) (lf 1071965570348073030) (lf 2080595991)) (node (lf 5704884293) (lf 139646432919596) (lf 5704884293) (lf 5704884293)) (node (lf 1603340847951675428) (lf 6125057697579801018376) (lf 1603340847951675428) (lf 1603340847951675428)) (node (lf 3293521) (lf 6494019608349008805910) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886702087) (lf 7305658338692754096160) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 1143997876692008984) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 119852807815226) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 7305586270103599759372) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436088337) (lf 92368305340456) (lf 7305676356389798494246) (lf 5436088337)) (node (lf 11745452199) (lf 116553870163996) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8265123246295321624660) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 1044912086343991308) (lf 3187075) (lf 3187075))) (node (node (lf 2214797333) (lf 128649974464523) (lf 8560199074089963962416) (lf 2214797333)) (node (lf 32439015923739) (lf 981877083783888936) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 5903588682303826657288) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 7453367392674450538516) (lf 3522861) (lf 3522861))) (node (node (lf 10625473221738958618640) (lf 1144037459983581280) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 598087) (lf 1008922871206674476) (lf 598087) (lf 598087)) (node (lf 7584161865) (lf 8560036922513145774088) (lf 7584161865) (lf 7584161865)) (node (lf 3490139) (lf 8781532967083465801750) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 7010483408616565243930) (lf 1204357)) (node (lf 15235063971) (lf 1080947480969052184) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 918834384642457654) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 7969876220142187741192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1663115) (lf 918817896196046872) (lf 8781559994178788212768) (lf 1663115)) (node (lf 8560081976655523119240) (lf 8265123213309972791320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448519) (lf 1144037459110920250) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 7305631306099873546252) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 112155286667271) (lf 7674737338654227218470) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1117009263874179100) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 117112082825364) (lf 9372063002007264231514) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260685) (lf 7010456383720266088468) (lf 3260685) (lf 3260685))) (node (node (lf 972865490711117960) (lf 131950455947336) (lf 972881979425620030) (lf 972865490711117960)) (node (lf 140200551833759) (lf 8634085125178692206632) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451407) (lf 8781316786604770230280) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 6272586621870053474326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 7453250302382673575962) (lf 2483101701)) (node (lf 92370051022980) (lf 83566776385560) (lf 92370051022980) (lf 92370051022980)) (node (lf 58829979623499) (lf 7822338321638029361206) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 972852292611670024) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 1143997877564981272) (lf 8560054952304818077732) (lf 139275)) (node (lf 128654337392778) (lf 92363808899100) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192777) (lf 1117009263874179144) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783927) (lf 8560036924712169029644) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235091) (lf 100060390408199) (lf 8560081977201117233194) (lf 117108257235091)) (node (lf 4228309031) (lf 92363808931880) (lf 4228309031) (lf 4228309031)) (node (lf 5973385289) (lf 1044912087619141644) (lf 5973385289) (lf 5973385289)) (node (lf 3195163) (lf 7674566191972782178324) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 8781695121958818873412) (lf 18143888236557)) (node (lf 13624729795) (lf 1053942375476805676) (lf 13624729795) (lf 13624729795)) (node (lf 15101198496) (lf 7453178234893030866952) (lf 15101198496) (lf 15101198496)) (node (lf 3490121) (lf 7010501420816051503126) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 3416479) (lf 8781559990880253329434) (lf 1105927)) (node (lf 26940786663461) (lf 8633895965198249279512) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 8634085132875273601078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523735119) (lf 7453151215494289850380) (lf 8523735119) (lf 8523735119))) (node (node (lf 1695903) (lf 123151744991239) (lf 891802892481642532) (lf 1695903)) (node (lf 4228259887) (lf 136347495268380) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1144050653250650184) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089087) (lf 7674737324360576057356) (lf 2089087) (lf 2089087))) (node (node (lf 819742003801809030) (lf 1116992772475125814) (lf 8781695107665167712298) (lf 819742003801809030)) (node (lf 1107989974220062870) (lf 9150404808059149271080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769369) (lf 972885279906660420) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 7453250299084138692628) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 1144034160575987719) (lf 8781587038866296668234) (lf 6375596055)) (node (lf 116561924366530) (lf 123151745351724) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449665575) (lf 7305649318299359805448) (lf 7449665575) (lf 7449665575)) (node (lf 3424597) (lf 7305703369191469744150) (lf 3424597) (lf 3424597)))) (node (node (node (lf 84122371432581) (lf 83564762955783) (lf 765699903891783712) (lf 84122371432581)) (node (lf 3288670217) (lf 1008889885857742872) (lf 3288670217) (lf 3288670217)) (node (lf 114362968260748) (lf 136347495497786) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856946257) (lf 6051225687487578062860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879456909) (lf 92368305455144) (lf 7453277330577507614758) (lf 11879456909)) (node (lf 16040452263) (lf 139646432919580) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9371927890719907987540) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 6051207677487115059220) (lf 3260675) (lf 3260675))) (node (node (lf 5972959257) (lf 136348502523962) (lf 1044931877553291312) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 1144006672785145896) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 7231754255613330292744) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309873) (lf 8560172037099036901396) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164750401552) (lf 1117024658043895920) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 647239) (lf 1144030862041055276) (lf 647239) (lf 647239)) (node (lf 8121098345) (lf 7674611221371986198536) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 891795195900248086) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 7674566195271317061658) (lf 1335431)) (node (lf 12013887651) (lf 6715371531134182948888) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1053942375476838454) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355992207901063725098) (lf 7453376393276635529224) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 42334217707533) (lf 981868290710913048) (lf 8781695102167609573408) (lf 42334217707533)) (node (lf 1400875) (lf 8634085116382599184408) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1144050653250650170) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 6272631652368769122316) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 116557561364524) (lf 7969903258232626429990) (lf 14161207443)) (node (lf 3959873587) (lf 1080983764853276700) (lf 3959873587) (lf 3959873587)) (node (lf 6376071239) (lf 9372026976508780085344) (lf 6376071239) (lf 6376071239)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 139647037456456) (lf 891820484667686980) (lf 50031738724379)) (node (lf 12819243169) (lf 8855491090059883266088) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 7674539171474529533974) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 855768597904474138) (lf 4630618117)) (node (lf 1368103) (lf 981868287690637336) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 9371864823832450269238) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 1071931485487611912) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187979) (lf 9328492572) (lf 8560081973902582349860) (lf 1187979)) (node (lf 24741897609229) (lf 1008898681950502940) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1080983764853276744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307046488) (lf 8560054939110678544396) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 116558434312338) (lf 954863185621057590) (lf 7969876238833885413418) (lf 116558434312338)) (node (lf 11437260579116744491030) (lf 1008898681950535720) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967257) (lf 909811795379175450) (lf 8120967257) (lf 8120967257)) (node (lf 3375389) (lf 6272631656766815633428) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 1080980467862077524) (lf 7969930297422576746566) (lf 1279039888305635340)) (node (lf 15235375299) (lf 4832313388) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 6125039683181291503624) (lf 15772442787) (lf 15772442787)) (node (lf 3391821) (lf 738672808569372694) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 3539325) (lf 6125057710773940551712) (lf 581639)) (node (lf 3288670247) (lf 83567716024344) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 8855491097756464660534) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 8559955859918876213260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140957193) (lf 131950724382748) (lf 8560226089090658467876) (lf 1140957193)) (node (lf 7449468971) (lf 918834384642424860) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 9371900864724097204300) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884831944766) (lf 7674755338759085572108) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 13745439023113) (lf 4832313355) (lf 7674728336952530599984) (lf 13745439023113)) (node (lf 8120623145) (lf 981877083783774248) (lf 8120623145) (lf 8120623145)) (node (lf 136903762026649) (lf 972891876976427088) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162411) (lf 7453277320681902964756) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 1053965467436007520) (lf 8781623070961850581072) (lf 12819112095)) (node (lf 954875284410613892) (lf 139646433034284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1612349146718060582) (lf 8560027915313891016712) (lf 1612349146718060582) (lf 1612349146718060582)) (node (lf 3359063) (lf 855766398881218582) (lf 3359063) (lf 3359063)))) (node (node (node (lf 684626317392527492) (lf 756688309341978648) (lf 855771896439357472) (lf 684626317392527492)) (node (lf 97318121824421) (lf 1143997876692123672) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465227) (lf 1117004865827602490) (lf 5436465227) (lf 5436465227)) (node (lf 62129722695761) (lf 7010456379322219577356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940553) (lf 981877087072370728) (lf 7453340380972290916390) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 123151745351708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 9371954912317672259668) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 139646432919563) (lf 7453367415764194721854) (lf 119307280507029)) (node (lf 69823216705583) (lf 9150503887250951602216) (lf 69823216705583) (lf 69823216705583)) (node (lf 14698496154) (lf 5534689829625983565832) (lf 14698496154) (lf 14698496154)) (node (lf 3424565) (lf 891794096388620308) (lf 3424565) (lf 3424565))) (node (node (lf 10805780625) (lf 1144050653854679160) (lf 10805780625) (lf 10805780625)) (node (lf 13826056326) (lf 1117012562409111596) (lf 13826056326) (lf 13826056326)) (node (lf 7047028777) (lf 792708307516522504) (lf 7047028777) (lf 7047028777)) (node (lf 3473761) (lf 7969903249436533407766) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 972859989193064470) (lf 286725)) (node (lf 1335331) (lf 83566776254488) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1080992560946429996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964585) (lf 7453340364479616499720) (lf 16644964585) (lf 16644964585))) (node (node (lf 106507) (lf 819738704125280280) (lf 7674737335355692335136) (lf 106507)) (node (lf 128104447402121) (lf 9371864807339775852568) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989323) (lf 1080980466318344250) (lf 6375989323) (lf 6375989323)) (node (lf 13577312604388730732592) (lf 693631314737446924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 100059182366727) (lf 7305793449980110340134) (lf 1204243)) (node (lf 11879702697) (lf 981896874993221660) (lf 11879702697) (lf 11879702697)) (node (lf 1531272257522401300) (lf 9372026969911710318676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227913) (lf 7969669061156398088212) (lf 3227913) (lf 3227913))) (node (node (lf 119307817394325) (lf 116557561364552) (lf 7969885257028256448574) (lf 119307817394325)) (node (lf 96114251522628260181950494) (lf 8855392010868080934952) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 7231790284410349322248) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178809) (lf 936830092662407188) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3408241) (lf 7453223280784909303834) (lf 1335443)) (node (lf 3020234789) (lf 8043537104443686584344) (lf 3020234789) (lf 3020234789)) (node (lf 99135754527527676485877828) (lf 954863182198407222) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857656139978) (lf 8781541966586139164680) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 1008889888743620632) (lf 7674593222366639472676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 9371999915328597213208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434573) (lf 1080976068271767624) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 738667311011233804) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509587) (lf 131950724382764) (lf 936839988267057190) (lf 46731190509587)) (node (lf 417813) (lf 1144037459110920220) (lf 417813) (lf 417813)) (node (lf 6375923735) (lf 666607519896076296) (lf 6375923735) (lf 6375923735)) (node (lf 3227925) (lf 6125039689778361270292) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 1053954472319729740) (lf 8560199085085080240196) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 9372062974519473537064) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 7453160220494521352200) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 7453205264187376533526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 7674737332057157451802) (lf 10000375941)) (node (lf 100617059377319) (lf 1143997876691894296) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206375243971) (lf 9150539923744552026166) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584211051) (lf 6051198665889813790732) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302667) (lf 9060286492) (lf 7674728330355460833316) (lf 1302667)) (node (lf 11068532859376786292772) (lf 100059182366748) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178595533) (lf 1117015860944044104) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712007896) (lf 7453340366678639755276) (lf 16712007896) (lf 16712007896))) (node (node (lf 3691192343) (lf 1008906381149601846) (lf 7674755355251759988778) (lf 3691192343)) (node (lf 135802505322663) (lf 819747495050919976) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 1044925281758674980) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 7453223277486374420500) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 8560262136579375169606) (lf 2214846487)) (node (lf 5167980613) (lf 128649974464556) (lf 5167980613) (lf 5167980613)) (node (lf 195720318353444) (lf 7674566185375712411656) (lf 195720318353444) (lf 195720318353444)) (node (lf 3178833) (lf 747680007824130070) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 3473791) (lf 738678306127511584) (lf 1122313)) (node (lf 57727112241161) (lf 1053925882802421784) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531337228) (lf 9372062982216054931510) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203773485231) (lf 6272568601973985820684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 139647305891868) (lf 1071946878650400804) (lf 3288473609)) (node (lf 11879702695) (lf 1116992771199516700) (lf 11879702695) (lf 11879702695)) (node (lf 745555) (lf 9150639015030982262860) (lf 745555) (lf 745555)) (node (lf 17114710206) (lf 936825694615896076) (lf 17114710206) (lf 17114710206))) (node (node (lf 48929945346057) (lf 119856096297018) (lf 7674755358550294872112) (lf 48929945346057)) (node (lf 34638576115755) (lf 1144006672785031208) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354006204568) (lf 1071984262918291560) (lf 136354006204568) (lf 136354006204568)) (node (lf 3375405) (lf 855765299369590804) (lf 3375405) (lf 3375405))) (node (node (lf 53328528793629) (lf 1117015862219309152) (lf 1071984262045827166) (lf 53328528793629)) (node (lf 4899528771) (lf 1117004865827602476) (lf 4899528771) (lf 4899528771)) (node (lf 860233) (lf 7674593206973476683784) (lf 860233) (lf 860233)) (node (lf 3359067) (lf 7674728322658879438870) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 6051252716781923729434) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 981868287690506264) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 1144046255204073516) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355549880488) (lf 7305793433487435923464) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1155211) (lf 83572212318232) (lf 7674755349754201849888) (lf 1155211)) (node (lf 128104984289417) (lf 8855392002071987912728) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449862223) (lf 1144034160575987770) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 6272613637970259607564) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570256915) (lf 4832198663) (lf 882796792738512934) (lf 5570256915)) (node (lf 16174686377) (lf 1008922871206674460) (lf 16174686377) (lf 16174686377)) (node (lf 118761551708356) (lf 9150639022727563657306) (lf 118761551708356) (lf 118761551708356)) (node (lf 3178765) (lf 6051225691885624573972) (lf 3178765) (lf 3178765))) (node (node (lf 972865490711134356) (lf 123151745351691) (lf 8560199081786545356862) (lf 972865490711134356)) (node (lf 17114325167) (lf 8855419032465845207080) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 7969660047360073564168) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 1044916484390502420) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3506545) (lf 7453232287984164061210) (lf 1089541)) (node (lf 303109) (lf 9150341748868272947224) (lf 303109) (lf 303109)) (node (lf 99135754527527676485861384) (lf 1080963973643829302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1071985919098699946) (lf 936823495592640520) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 918813498284261508) (lf 1116976279532273688) (lf 7453250307880231714852) (lf 918813498284261508)) (node (lf 95668988559498) (lf 92361929850908) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750395977) (lf 1008922871206674504) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 7453232280287582666764) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46731190509573) (lf 139647305891884) (lf 8781695105466144456742) (lf 46731190509573)) (node (lf 1499191) (lf 1144050653250650140) (lf 1499191) (lf 1499191)) (node (lf 1540282755110715414) (lf 738667312957390860) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 3277079) (lf 7231844334202947633172) (lf 3277079) (lf 3277079))) (node (node (lf 119857170497674) (lf 1117004867103031372) (lf 8560262135479863541828) (lf 119857170497674)) (node (lf 13624713411) (lf 954863182198259756) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 8559964864919107715080) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375433) (lf 6125057705276382412822) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 7969903251635556663322) (lf 13221666949)) (node (lf 819750800968704134) (lf 7822239225953552613400) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634004080183119200394) (lf 8855419040162426601526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 7010429357724455305228) (lf 7584210991) (lf 7584210991))) (node (node (lf 1433735) (lf 119852807454727) (lf 7453376408669798318116) (lf 1433735)) (node (lf 1433647) (lf 123151745122332) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1144042956669141064) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007675) (lf 7969876222341210996748) (lf 1007675) (lf 1007675))) (node (node (lf 6715326495144419672198) (lf 1080963975187660854) (lf 8781559999676346351658) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 8043600163634562908200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 909831586588475454) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293473) (lf 7305658332095684329492) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 1117012563415990362) (lf 8781695123058330501190) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 112155286896684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944135) (lf 6272631650169745866760) (lf 7449944135) (lf 7449944135)) (node (lf 3342673) (lf 7010528442413815775254) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605864921497911300) (lf 9060286475) (lf 7453232291282698944544) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 918817891968155672) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 123151745351738) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788145326) (lf 7453160222693544607756) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5436219409) (lf 92363808899079) (lf 7453250308979743342630) (lf 5436219409)) (node (lf 12819226795) (lf 123151745237020) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8634058127770183745620) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 8781695091172493295628) (lf 3195139) (lf 3195139))) (node (node (lf 1677893641) (lf 128652189450298) (lf 8781560002974881234992) (lf 1677893641)) (node (lf 11585104751532957909034) (lf 1008898681950765096) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 7674728321559367811092) (lf 3178801) (lf 3178801))) (node (node (lf 87046200935750735069642768) (lf 1080992562758418538) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5302181955) (lf 1053958868151468076) (lf 5302181955) (lf 5302181955)) (node (lf 7584161833) (lf 6494019600652427411464) (lf 7584161833) (lf 7584161833)) (node (lf 3539291) (lf 7453376400973216923670) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 7231844337501482516506) (lf 1335429)) (node (lf 11476983971) (lf 1116976278524887064) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 954863182198292534) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 882780300064096264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 954846692946640920) (lf 936836689732173856) (lf 1155085)) (node (lf 1044928033423917192) (lf 8855419023669752184856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040730831) (lf 1117021358502264890) (lf 16040730831) (lf 16040730831)) (node (lf 132507124760752) (lf 7453205258689818394636) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 112155286667275) (lf 7969885243834116915238) (lf 14161191059)) (node (lf 1466419) (lf 1144030862041055260) (lf 1466419) (lf 1466419)) (node (lf 118761551593620) (lf 9150639026026098540640) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293453) (lf 7231817312605183361044) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 131950724382792) (lf 8781695118660283990078) (lf 1269787)) (node (lf 1144019320927797406) (lf 8855446054063609479208) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523604047) (lf 5682272789415183171592) (lf 8523604047) (lf 8523604047)) (node (lf 3506491) (lf 7010456384819777716246) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3473779) (lf 765696605356900378) (lf 4630585349)) (node (lf 92370051022980) (lf 83567715909656) (lf 92370051022980) (lf 92370051022980)) (node (lf 58829979639883) (lf 8265060179407863906358) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 8560262102494514708488) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 92368305192988) (lf 7453277329477995986980) (lf 385041)) (node (lf 26941055131685) (lf 918826688060915740) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1144030862041055304) (lf 53331750363153) (lf 53331750363153)) (node (lf 139654621749430) (lf 7305676342096147333132) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 117108257235077) (lf 100064618414134) (lf 7453340383171314171946) (lf 117108257235077)) (node (lf 4228309015) (lf 918826688060948520) (lf 4228309015) (lf 4228309015)) (node (lf 8120901717) (lf 738671711003901972) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 981901276328181844) (lf 7674755370644922777670) (lf 15944730714125)) (node (lf 14161600707) (lf 1080963973643681836) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 7674539163777948139528) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162443) (lf 7231862349700968775702) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 3441021) (lf 936833391197290522) (lf 73735)) (node (lf 2751782949) (lf 8855256894083166552088) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 7674512144379207122956) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695919) (lf 123151744991243) (lf 8560181053094384680996) (lf 1695919)) (node (lf 7449485359) (lf 139646432804892) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 8265096220299510841420) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826438225983) (lf 7969885229540465754124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003734659206) (lf 1144014369970962486) (lf 7453340386469849055280) (lf 819742003734659206)) (node (lf 450601) (lf 9371765736944066543656) (lf 450601) (lf 450601)) (node (lf 66526426767385) (lf 936857582399258694) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 7969759133148945661972) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 1144034161180262490) (lf 8781695125257353756746) (lf 6375858207)) (node (lf 954875284410613892) (lf 128649974579244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 196819964198982) (lf 7453223270889304653832) (lf 196819964198982) (lf 196819964198982)) (node (lf 3473749) (lf 7453277321781414592534) (lf 3473749) (lf 3473749)))) (node (node (node (lf 92919001325701) (lf 83571943637016) (lf 7305703374689027883040) (lf 92919001325701)) (node (lf 7046832169) (lf 1053925882802536472) (lf 7046832169) (lf 7046832169)) (node (lf 112713499443340) (lf 139646433034298) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856913489) (lf 6125012663782550487052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940557) (lf 918826692289069096) (lf 7674638259462424887334) (lf 14026940557)) (node (lf 16040583343) (lf 112155286896668) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 8634085149367948017748) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293443) (lf 6124994653782087483412) (lf 3293443) (lf 3293443))) (node (node (lf 5972893705) (lf 136347495383051) (lf 1071953475720167472) (lf 5972893705)) (node (lf 1564735) (lf 7822338313941447966760) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326257) (lf 7453376399873705295892) (lf 3326257) (lf 3326257))) (node (node (lf 10805829785) (lf 1117024658312331376) (lf 10805829785) (lf 10805829785)) (node (lf 113263053914246) (lf 1008926169741606956) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584161865) (lf 765686709752250376) (lf 7584161865) (lf 7584161865)) (node (lf 3375457) (lf 8560181045397803286550) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 720660609083113498) (lf 1597575)) (node (lf 15235113123) (lf 756688304174596120) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1080963973643714614) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355992209000575352874) (lf 7674737322161552801800) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 24740957888517) (lf 981868287690473483) (lf 6494001601647080685604) (lf 24740957888517)) (node (lf 32438747504683) (lf 8855446045267516456984) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071971074416656582) (lf 954875276826345544) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 679987) (lf 7231862344203410636812) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 119856096297004) (lf 909818390502785062) (lf 12013756563)) (node (lf 12282388643) (lf 1117012562409111580) (lf 12282388643) (lf 12282388643)) (node (lf 6376071191) (lf 9372063005305799114848) (lf 6376071191) (lf 6376071191)) (node (lf 3260687) (lf 693635712783958036) (lf 3260687) (lf 3260687))) (node (node (lf 32437673615379) (lf 139647305891912) (lf 8560181070686570725444) (lf 32437673615379)) (node (lf 1450145) (lf 9150638995239772962856) (lf 1450145) (lf 1450145)) (node (lf 53332690018385) (lf 6272568599774962565128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 693636812295585814) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 7453367395972985421850) (lf 9463472261)) (node (lf 3691323431) (lf 1008889885857513496) (lf 3691323431) (lf 3691323431)) (node (lf 99740291233317385788735498) (lf 8043735279319965663286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 893005) (lf 8781695088973470040072) (lf 893005) (lf 893005))) (node (node (lf 1187975) (lf 100064618266652) (lf 7453340379872779288612) (lf 1187975)) (node (lf 59926403964965) (lf 1053934678895296540) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901283135817486237712) (lf 1117012562409111624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905775456473) (lf 7453277316283856453644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954846693886673028) (lf 954863182198259723) (lf 8560172049193664806954) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1053934678895329320) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 909815093914058784) (lf 6510288921) (lf 6510288921)) (node (lf 3391773) (lf 6493992585651732906004) (lf 3391773) (lf 3391773))) (node (node (lf 1279038238836817932) (lf 1117009263874179079) (lf 936857580453101638) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 112155286781996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128658095751330) (lf 6493974564656153624584) (lf 128658095751330) (lf 128658095751330)) (node (lf 3440973) (lf 7305658333195195957270) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122439) (lf 3359103) (lf 6272631663363885400096) (lf 1122439)) (node (lf 26940786663433) (lf 918817891968040984) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 9150639002936354357302) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 8781316788803793485836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731789) (lf 136347495137287) (lf 8781587017975575740452) (lf 2214731789)) (node (lf 4228243495) (lf 954863182198259740) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 9150566957436944203852) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 7969903243938975268876) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910037) (lf 9328721978) (lf 7969876242132420296752) (lf 1677910037)) (node (lf 335897) (lf 1008898681950650408) (lf 335897) (lf 335897)) (node (lf 136904298930329) (lf 114357464449104) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195179) (lf 7969786154746709934100) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 1080987064931844192) (lf 1044949469739335760) (lf 10671579287)) (node (lf 116561924366468) (lf 954875276826345516) (lf 116561924366468) (lf 116561924366468)) (node (lf 196819963920422) (lf 6494001586253917896712) (lf 196819963920422) (lf 196819963920422)) (node (lf 3408215) (lf 8560145016600784257046) (lf 3408215) (lf 3408215)))) (node (node (node (lf 756683911430455428) (lf 756688309610414104) (lf 7305793446681575456800) (lf 756683911430455428)) (node (lf 92919941079177) (lf 7822338305145354944536) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 1144026463994478650) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 7231817308207136849932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1008898684568207400) (lf 7969849215037097885734) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 128649974579228) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1531272257522516036) (lf 8855491114249139077204) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 7231799298206673846292) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 139647305891898) (lf 7674728344649111994430) (lf 88520954929289)) (node (lf 69823216705567) (lf 9371864816135868874792) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410617757850) (lf 5682263782215928414216) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 8560181044298291658772) (lf 3473717) (lf 3473717))) (node (node (lf 123705863905425) (lf 1144050653250650123) (lf 123705863905425) (lf 123705863905425)) (node (lf 113263053914246) (lf 1144034160575987756) (lf 113263053914246) (lf 113263053914246)) (node (lf 66528037642313) (lf 8560081958509419560968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 7969930271034297679894) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 8781623039076013375510) (lf 155659)) (node (lf 2617548835) (lf 83567715778584) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1117021358502264876) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549880488) (lf 7674701293364533772296) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 221195) (lf 819738704393715736) (lf 7969885240535582031904) (lf 221195)) (node (lf 97318121808009) (lf 8043735262827291246616) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731147) (lf 1117009263874179130) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074449) (lf 8559982881516640485388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 100064886702124) (lf 7453367402570055188518) (lf 1543675923)) (node (lf 132503030849705) (lf 1008918473160097820) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307530437) (lf 9372062998708729348180) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 675621314274443284) (lf 3260681) (lf 3260681))) (node (node (lf 119307280490633) (lf 119856096297032) (lf 7674755366246876266558) (lf 119307280490633)) (node (lf 12819292335) (lf 9150539916047970631720) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034719) (lf 7305577260705321746440) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211577) (lf 8560226080294565445652) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3441009) (lf 738675007592628250) (lf 1597587)) (node (lf 3020234789) (lf 8264898033328603856920) (lf 3020234789) (lf 3020234789)) (node (lf 99135164195684672269221896) (lf 981884780365283382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130857656139946) (lf 7674755336560062316552) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 1053925882802143243) (lf 747687704405524516) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 9150666008041444212760) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412361) (lf 1117004865827602504) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 8560027917512914272268) (lf 1859795) (lf 1859795))) (node (node (lf 1946361877) (lf 136347495268359) (lf 972868785286086694) (lf 1946361877)) (node (lf 3422855189) (lf 1117021358502264860) (lf 3422855189) (lf 3422855189)) (node (lf 1540282755513466950) (lf 909801899774525448) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3162391) (lf 6272613642368306118676) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1080976068271767559) (lf 7969930296323065118788) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 100059450884140) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 7674521149379438624776) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457347) (lf 7674566193072293806102) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 891797394923503642) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 819738698957897752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314784459) (lf 9371900852629469298742) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 6124985642184786214924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433739) (lf 9328721948) (lf 7969876235535350530084) (lf 1433739)) (node (lf 11068532859376786292748) (lf 3892674588) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132506252353743) (lf 1144037459110920264) (lf 132506252353743) (lf 132506252353743)) (node (lf 1040507) (lf 7305793435686459179020) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 1008906381418037302) (lf 7969903260431649685546) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 819747495990444072) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 909818392448942118) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 7969732111551181389844) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 1008926172627337306) (lf 8781623065464292442182) (lf 4228128799)) (node (lf 5704851525) (lf 131948912001068) (lf 5704851525) (lf 5704851525)) (node (lf 195720049623076) (lf 720650713478463496) (lf 195720049623076) (lf 195720049623076)) (node (lf 3211601) (lf 8560036930209727168534) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 8560027928508030550048) (lf 40133852209157)) (node (lf 3288670245) (lf 1080947480969297944) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 112155286896698) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374734) (lf 6493929530858903093260) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5435957257) (lf 92368305225768) (lf 8781695104366632828964) (lf 5435957257)) (node (lf 12819243183) (lf 1144014369366392860) (lf 12819243183) (lf 12819243183)) (node (lf 679955) (lf 9150666036628746534988) (lf 679955) (lf 679955)) (node (lf 140204243271870) (lf 8560226075896518934540) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972893719) (lf 123154362794042) (lf 7969903263730184568880) (lf 5972893719)) (node (lf 34638576115739) (lf 918826688061177896) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354476007576) (lf 5460866824533992112136) (lf 136354476007576) (lf 136354476007576)) (node (lf 3440941) (lf 8560145015501272629268) (lf 3440941) (lf 3440941))) (node (node (lf 53328528777241) (lf 1144037459715145824) (lf 53328528777241) (lf 53328528777241)) (node (lf 5302198343) (lf 1144026463994478636) (lf 5302198343) (lf 5302198343)) (node (lf 860201) (lf 7969741112153366380552) (lf 860201) (lf 860201)) (node (lf 3391835) (lf 7969876227838769135638) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 6125039693076896153626) (lf 1106053)) (node (lf 11476967587) (lf 1008889885857382424) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1144050653250650156) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880488) (lf 7453367386077380771848) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1269899) (lf 83571943997464) (lf 7969903254934091546656) (lf 1269899)) (node (lf 792726454291169416) (lf 9150539907251877609496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929465414) (lf 1080987063388209210) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124957392) (lf 7010483400919983849484) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10134659219) (lf 9060286508) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 132503030800529) (lf 1053958868151468060) (lf 132503030800529) (lf 132503030800529)) (node (lf 118761551708308) (lf 9150666044325327929434) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 972861642219094152) (lf 123154631229512) (lf 8781560010671462629438) (lf 972861642219094152)) (node (lf 17114325151) (lf 9150566937645734903848) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 666607517949919240) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 1071938082557378580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3359091) (lf 747682206847385626) (lf 872488965)) (node (lf 92370051022980) (lf 9371702677753190219800) (lf 92370051022980) (lf 92370051022980)) (node (lf 1663051) (lf 1116992771199664182) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 8560226073697495678984) (lf 7584194667) (lf 7584194667))) (node (node (lf 112159850864778) (lf 1116976279800709144) (lf 7969759141945038684196) (lf 112159850864778)) (node (lf 1053937981793255562) (lf 819747494782369820) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843418185) (lf 1053958868151468104) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114800375) (lf 7674593209172499939340) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 100064618299446) (lf 7453277332776530870314) (lf 5704491029)) (node (lf 3691405351) (lf 819747494782402600) (lf 3691405351) (lf 3691405351)) (node (lf 1777753) (lf 909804098797781004) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7305631310497920057364) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 1144026464867303500) (lf 8781623064364780814404) (lf 981871590588432522)) (node (lf 14161584323) (lf 981884780365135916) (lf 14161584323) (lf 14161584323)) (node (lf 15101264080) (lf 8781325793804024987656) (lf 15101264080) (lf 15101264080)) (node (lf 3408201) (lf 6272631657866327261206) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 909811793433018394) (lf 13221798021)) (node (lf 819750800901554310) (lf 8043600154838469885976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 9150566945342316298294) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574799) (lf 7231790286609372577804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695879) (lf 119852807454731) (lf 7674737337554715590692) (lf 1695879)) (node (lf 3288719403) (lf 128649974349852) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 1117024657037197384) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007725) (lf 8560172032700990390284) (lf 1007725) (lf 1007725))) (node (node (lf 711652314142883974) (lf 1080963973643681803) (lf 936842187290312746) (lf 711652314142883974)) (node (lf 1107989974220161174) (lf 8264961092519480180776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769417) (lf 891820486613844036) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 7453232284685629177876) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1117012562409111563) (lf 7969930299621600002122) (lf 6375596059)) (node (lf 117111747289283) (lf 116553870278700) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449944103) (lf 6493992579054663139336) (lf 7449944103) (lf 7449944103)) (node (lf 3375445) (lf 7305676347593705472022) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869319544422404) (lf 119856096296967) (lf 747685505382268960) (lf 79791760605869319544422404)) (node (lf 7046766629) (lf 954846689523990552) (lf 7046766629) (lf 7046766629)) (node (lf 114362968260804) (lf 128649974579258) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144045712696787118) (lf 7674521151578461880332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9731940489) (lf 92368037019688) (lf 7674611237864660615206) (lf 9731940489)) (node (lf 16040452267) (lf 131948912001052) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8855419056655101018196) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 131948912001035) (lf 936845485825196080) (lf 5972893717)) (node (lf 11585104751532957909018) (lf 1053934678895558696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002698) (lf 6272523563778688778248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211569) (lf 7969876226739257507860) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652048) (lf 1117021359777448042) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5302181955) (lf 1080980466318344236) (lf 5302181955) (lf 5302181955)) (node (lf 8121032777) (lf 7305676339897124077576) (lf 8121032777) (lf 8121032777)) (node (lf 3162463) (lf 7674737329858134196246) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 7305631313796454940698) (lf 1597573)) (node (lf 12013854883) (lf 1143997876691763224) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 981884780365168694) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000642732106) (lf 8560172030501967134728) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 24740957921293) (lf 954846689523597323) (lf 972865486751203360) (lf 24740957921293)) (node (lf 1044931881915957384) (lf 9150566928849641881624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893198023) (lf 1144042956669141050) (lf 13893198023) (lf 13893198023)) (node (lf 132506722107568) (lf 7674566187574735667212) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10403111059) (lf 116557292929068) (lf 891803991993270310) (lf 10403111059)) (node (lf 450611) (lf 1008926169741606940) (lf 450611) (lf 450611)) (node (lf 5973368903) (lf 9371999954911015813216) (lf 5973368903) (lf 5973368903)) (node (lf 3162383) (lf 7305604288900155785236) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 136348502523976) (lf 7674737355146901635140) (lf 32437673631771)) (node (lf 1564849) (lf 9150593959243499175976) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 5903633718300100444168) (lf 8523603999) (lf 8523603999)) (node (lf 3522875) (lf 7231817313704694988822) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 7453277323980437848090) (lf 1409392645)) (node (lf 11074289796) (lf 918817891967926296) (lf 11074289796) (lf 11074289796)) (node (lf 99739700883462732043010058) (lf 8633995060882726027318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925805) (lf 8781623031379431981064) (lf 925805) (lf 925805))) (node (node (lf 385055) (lf 2953019399) (lf 7969786163542802956324) (lf 385055)) (node (lf 26941055131661) (lf 954855485616750620) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843385361) (lf 1008926169741606984) (lf 62127843385361) (lf 62127843385361)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 83572884127876) (lf 100060390408203) (lf 7305793452179133595690) (lf 83572884127876)) (node (lf 3691307031) (lf 954855485616783400) (lf 3691307031) (lf 3691307031)) (node (lf 5973385241) (lf 720658412006014998) (lf 5973385241) (lf 5973385241)) (node (lf 3277083) (lf 720657310548230164) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1008922873824018516) (lf 7969903275824812474438) (lf 18143888187405)) (node (lf 15235342531) (lf 1116992771199516716) (lf 15235342531) (lf 15235342531)) (node (lf 123709555343520) (lf 693629115714191368) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195211) (lf 7305649325995941199894) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 3473789) (lf 972862188216320026) (lf 188423)) (node (lf 22542605918217) (lf 9150404799263056248856) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 9150593966940080570422) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 7969660049559096819724) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7600842271574581133446) (lf 123154631229468) (lf 7674755351953225105444) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 100059450884124) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 8855392030659290234956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1720444884832075870) (lf 8560181039900245147660) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1253401) (lf 1144014370239397942) (lf 7305793455477668479024) (lf 1253401)) (node (lf 450585) (lf 92363809046568) (lf 450585) (lf 450585)) (node (lf 136904298930389) (lf 972886379418288198) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 765693306822017044) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 1144034161448697946) (lf 972891875030270032) (lf 10805829787)) (node (lf 112163408068740) (lf 131948912115756) (lf 112163408068740) (lf 112163408068740)) (node (lf 196819964198950) (lf 7674584199774221926408) (lf 196819964198950) (lf 196819964198950)) (node (lf 3490133) (lf 7453340372176197894166) (lf 3490133) (lf 3490133)))) (node (node (node (lf 92919001391241) (lf 83564762955787) (lf 7453277327278972731424) (lf 92919001391241)) (node (lf 57727649128457) (lf 1080947480969412632) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362968211596) (lf 954875276826345530) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856913457) (lf 6272586616372495335436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715081) (lf 954855489039663144) (lf 792724800190939174) (lf 10805715081)) (node (lf 1450033) (lf 116553870278684) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 6272568606372032331796) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929301) (lf 136348770959418) (lf 8781695110963702595632) (lf 88520954929301)) (node (lf 34638576148527) (lf 8265060171711282511912) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698561738) (lf 7453115184498247565320) (lf 14698561738) (lf 14698561738)) (node (lf 3375413) (lf 7674737328758622568468) (lf 3375413) (lf 3375413))) (node (node (lf 123705863954585) (lf 1144046255204073483) (lf 123705863954585) (lf 123705863954585)) (node (lf 113263053914246) (lf 1053962166686400556) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584161833) (lf 7305703361494888349704) (lf 7584161833) (lf 7584161833)) (node (lf 3408225) (lf 8781541974282720559126) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 8560009910810986151962) (lf 1204363)) (node (lf 8338730055520019054755) (lf 756688305114120216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1116992771199549494) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 7969885227341442498568) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217674757) (lf 981868290979348504) (lf 7010510435711887654948) (lf 42334217674757)) (node (lf 32438613270563) (lf 9150593950447406153752) (lf 32438613270563) (lf 32438613270563)) (node (lf 1712209) (lf 981896874993221704) (lf 1712209) (lf 1712209)) (node (lf 203417839091762) (lf 7305649320498383061004) (lf 203417839091762) (lf 203417839091762))) (node (node (lf 14161240211) (lf 123151745122315) (lf 8560199068592405823526) (lf 14161240211)) (node (lf 12282388627) (lf 1053965465221333020) (lf 12282388627) (lf 12282388627)) (node (lf 5973270551) (lf 9150666053121420951658) (lf 5973270551) (lf 5973270551)) (node (lf 3293455) (lf 8559982885914686996500) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 954875280248963148) (lf 8781541999571487998020) (lf 50031738740763)) (node (lf 12752126112) (lf 9371999924124690235432) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018337) (lf 7010438362724686807048) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 6051252714582900473878) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 7674728324857902694426) (lf 10000343173)) (node (lf 3691372583) (lf 1053925882802307096) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 8265096208204882935862) (lf 120410416455883) (lf 120410416455883)) (node (lf 892973) (lf 5534689831825006821388) (lf 892973) (lf 892973))) (node (node (lf 1302673) (lf 100064886702108) (lf 855774095462613028) (lf 1302673)) (node (lf 59926403964941) (lf 1080956277062172700) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901350691461298487312) (lf 1144034160575987784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708339416) (lf 7674638245168773726220) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 116558232961156) (lf 954863185889493046) (lf 7453376411968333201450) (lf 116558232961156)) (node (lf 105015642841239) (lf 1080956277062205480) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 936836691678330912) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 7010501419716539875348) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305586188) (lf 1117009264881107028) (lf 8560226107782356140102) (lf 1279039888305586188)) (node (lf 1613893) (lf 116553870164012) (lf 1613893) (lf 1613893)) (node (lf 7046996005) (lf 7231844327605877866504) (lf 7046996005) (lf 7046996005)) (node (lf 3457357) (lf 7453232285785140805654) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 3383707) (lf 6493992592248802672672) (lf 1237127)) (node (lf 57727649128487) (lf 954846689523875864) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 9371999931821271629878) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735759) (lf 5682272791614206427148) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473613) (lf 136348502523932) (lf 972867685774458916) (lf 3288473613)) (node (lf 7449468967) (lf 1008906378532012060) (lf 7449468967) (lf 7449468967)) (node (lf 696403) (lf 9150593979034708475980) (lf 696403) (lf 696403)) (node (lf 17114775790) (lf 909804096851623948) (lf 17114775790) (lf 17114775790))) (node (node (lf 18143619768329) (lf 116553870163979) (lf 7453376415266868084784) (lf 18143619768329)) (node (lf 991273) (lf 1053934678895444008) (lf 991273) (lf 991273)) (node (lf 136354476007636) (lf 1044949471014486096) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 792714904586289172) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1080987063388209163) (lf 1071971067906211920) (lf 12819095707)) (node (lf 1630279) (lf 1008918473160097836) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 8781505945485701529622) (lf 3424599) (lf 3424599)))) (node (node (node (lf 756688309476966532) (lf 83571943768088) (lf 7453367399271520305184) (lf 756688309476966532)) (node (lf 128104447402149) (lf 8265060162915189489688) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 981901273039798330) (lf 6376005711) (lf 6376005711)) (node (lf 13577312605488510992464) (lf 7305604284502109274124) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 1008898684836642856) (lf 855775194974240806) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 131948912115740) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522515988) (lf 9150639019429028773972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 7305586274501646270484) (lf 3514795) (lf 3514795))) (node (node (lf 119307817394327) (lf 112159246352456) (lf 7969876249829001691198) (lf 119307817394327)) (node (lf 11732412989545260630046) (lf 8043735271623384268840) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 5903624711100845686792) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506485) (lf 8781541973183208931348) (lf 3506485) (lf 3506485))) (node (node (lf 15100813465) (lf 756688302966538264) (lf 15100813465) (lf 15100813465)) (node (lf 44535120453701) (lf 1080987063388209196) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 8781442887394336833544) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 936831192174034966) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p41121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490602a9240a72f01841fd53958a1604e29c9d34103e14dc61d39370a7230b5c94b538d82024e329c7c3eb197d1ede42687b6a71b024417180d6889f024c227538b81fa080a9c4c19b10f14e1e079938488a7024c229538580c20b9406b538380e24c240f8538186664a5a9bfc33925554df6154800b03414dee3228ccca6f300bc0535377a60e1d7a920c25d0602490494b5373a6e602e29bac7c509794a6e94d80b8a6e71c6c983806c8e431c8405c53718c2a10f290fc5a1243d4dbe15a82faa6db1c5c05c536b81721c5c4259304a6d3058c9555359a6b202e2418c85310621a7a9b3c05504ae00cc034536586d20dfa9b1d3070ee14d860af80e304ba0b44955535f80aa00d420d806aa6bb168426052ab80aa4b743f987570482002c00292aaa5bb0154384872f25b94d6e36a8382a6b31c743cfc81f0f3d4d5e3468312a6ab16849a9c0b925634ac40f853518216072c0448369067206849a392d30e694aee00680b925761bb29a7c7f30ec54ba697480b88e331c6405c521f8172130490f8716a69b4c240f5534b841a08ba9a4d3070e214d1e085814685470da4151534589ca16042b8528980c24a229a1c08905451e3e429878ea6834b4c3a4533f903e1d8299ec05d007e03e403e533b854a4ce605193378ec61fcc38a5335811a03cc977533383fe16da37dc6fb0f992c3e999812702562c3a999ca8b025e2842998c2e5048d4cbe368883f10a6214237fc6ff0fad4a261729288a65b21843f3c8530fcd4cae969875e9083210c42053298e3e02e2993c7e30ffe219a3e8c8530fa148fe3ad923f05f51b6e2c586daa64b077c1ca532386c2294a990c03d01de0174970531f86360de41b7531d81e24b4242ec85f10ba1dea98dc17d00fd4c662c88bfaa62f125406b5315807e01fa989c0ef25c94a3e05f80c5251d4c4602c871d0ca602e2987c0b925761d72986c84b0eb549160209244a61720ec3a953098e924c1e41d8704a5ff016412e92fea60b1db4180478d90be1e32981c0d307294c063ae876f05fd4bfe0188068a5fb213438752fba5260bfa901c69f0da2480c41752f98ef64bde368920310b94bd68fc8800a5e71714951c69f25462002978c0f525df011c05552ed909a1d72975c1c3036602e405292e98e2e212c38652e781be0b0417f52e5811a00f405546fb81721bec39052e38e3602e2970c15700f54b7e0b192caa47700fc91d46f182161dca375c05701ca09cc0b180b90e2e1c6c37586f10e021cac96ec0690006051a910c04124414b6e05182fb25b31c3c3b7c84d0edd4b5e04992d58922035a3b9c77301714b4e41d872a8ee71c7491c81468def1bdc3b952d1811a4a3a967c84b0e4d4b3602b803301c6057c965c069252302e49488700a593207c39b52c7a4820bea953d2a70e9d4b160e58146a587017403d52c190961d3a95fc05d00f14af64268732a577213438c52b981120b3c07492b4a5374a6c38f52b780b2096c12081eb0e9e212c3a252b583d64ace05c92b1a5221d120d5c08f03554abe087814ca55b1cb440f8754a557051c03492a98e4e4a9e4258700a54b1d1c391c84d0e454a8e42f882e8473024411c52a1807a4a7e0be807aa53b174492a529b84824a6637b87569033214c40c423985da0ac2118c231002a08e20d7c08f035d4a5e1058240835f045c0d7529585f64a4e05c876d2523212c38b528f808a02aa946c0bf251703041ca5289841a091a03fc05d00fd20a634086fd8dfa20a2943c6d923f747ec35d52858086483a941c49f08dd4a0604781aea4ff153c25985fd24a549f610b82190d591bfe37f8846a4f7079c2d352798bde1aea93bc19b03711de64298778a4eb0fac29352738d621b0a938c5a709be1fe43e984fe8f07217c3c1477b8d8e1b6a109c6d104261dea419c8330d3d49be2668694a4db1cfc3e9c8430fa549ae35786e08fcb217c3f252698ae21a7c3f488431065499e29392658f9e1f6e42f87daa4c74974356526190861dea92fc3110612035a92ec025004e16f292dc2ed0559496617582ae8f530f3400687a910961ba292bc44708dd495636386d70cfe217442f8822a4a71aec2d284db9082210c3fc44d189a2030c26d52518a66493e26f84fca49b004c01383d4a4973b34160915ca493083c156524780ba03e41438078a48b0174145807ea4330ecc90c5243821e04da920c74f247f212c3b6479990961e6291ec0c301a6080a91dc05d01ee060c03d5239903e1cb291bc0c9019e00aa91ac6372467172c918c6d1100a084e42188548423084410986ac87eb018c24b83f4a45f018c1fe522780ba03fc913522d88f612fa915c0f703b205f4101522981ee0174913c18900f51fbe42587eea44b1abc361522380ba03e4143807ca4430174145807ca43f212c3e2521d8d5e181290dc2e90cd9486604984970895482604983ad2411485e249921580c6484e1d583f6a423124c26c520f80ba03ec03e520d80ba481a905c05d01f601ea904c4670922112a903c49307e948162b786d10fca480e42f884ea4030bbc15851ff842a0ab2401c853100547f63658641058a1b443b4882b10ad47ee41e91f990be21728fbc55d0d8547d629d853519ed47ce27684ef005547c610a82eb049d47be365858109ca15ba8f6c539095a479a8f5c53b0a7e30a28f4c4af0966337a8f3c3eb0849) (ReplayFast.packedGroup 6 0xfb601e80ef258502e617a931680f70fb403d80b921f51c1607481c30416021c1688059021205a40d8803125fe1c0442586e90e621d6c0068705252d02e61cf9135041640e4043915505a24abc7b180b91d8a037c15b8037036a4cea05cd039255e3d8c89a820b010e4554168808d01e202e470280e526fa055c97f870110961d6c15282b525de42f2387c13109c6480a382c1a3054a13a41b582b9240502e6078805f254101ee1f6807b0e9e4f2416980b90e0a40b46d98e812066406412e8085056e082c152872b25c11c160e6870500b21c3c6f88eb720e2039412e802f036605c438bd34d00d11c3e04382d306d2082c154870f04ba4ac2387c2d31b864ce46bb4705810e0b4c8768de320da3ab41b480e5036600bc15b871e81734efc8198eb71be24abc7a9816d036a43b46f8825d01ca01640e6808700620b4c97f87010e061c14425884d10761c5c387877101720294180845508f219c425293bd22894efe1698089277e40b46d98e810416039412e82b7244d4efe04492af05a607341b493cb04160aa43af883b277d4f366c481b51aed4f2e0448ead1e9e0adc08481b5054e1cdc0d052af83b2017c0bb92ae8e9f01ec3a793c9a06e43cc3a9d12f010e0da416e820b0ea54a5e0438109036206823a7c07b07da4a5c6f8874f073d4e0e2d1841f27054f1e2dc802a8e9f43b412e80e500b20b4c04680f126fa055c0bb8f5306664bfc380884b0e9e090410392ef21591da64158768a52f4a5c1cf53c58a9e0d8a3a9c2a90ebe20ec3a952f1838e0974072820b00b20224169808d02d24bfc3808705109620ec38b875b0e921dc405c82a503e20c0415a84ab204a4bc482553c382d206c49c0c72d03d54a5e04482d300f60fb49c0820b26fa055c0bb93bf10761d7c15483691b663c649dd92a7252d4efe16987538ea64a5e02c833327664a5a9ddc0e525fd4e0607882d300f60fb46f1902d00aa03941b4937d02ae05dc7a78273006201a4380884b0eb6163a9bec1d926b3017c0a680f126b14d9607880aaa6b3004c055c08d01554d1e02f81d902fa05329a0c2dd0ebb021c105836905521d74426879b039a0ccc9b2407b87da01ec1cf533981be0adc0d98762a5cb041408787390fe71fcc0d981b11ca51fce74a81b51e611d8e044836905521d8c3f987150e72000c05152e185a648fa958c75f10761d4c02c82d3270148fe07482faa44f48fc152476f86664ed23abc2b7056a3a8239cc089039a0da49df81a08e6703dc972472d81121d2c3a3881f109a1d84399937c8e571dbc3ae407b80be07640be814d002601ea38fd339054d01ee02f817d01ee01ea1f6c72b07da43ec8aa9039226a3f5c16881cb04161c7c83c80e926263b140d9833702c24ada38fc20b0216072c04382d100b21c7c76282b7054a1d7c41d8753066e4ac238fc2d100b20cdc12d92970eaa207c396814702ba4c747b143ed87da40dc879912f1faa021c0e6836905ba082c19c93c287db0b4c9898739268e40cc7e88eb7010e0734085833901be0fb4856871f20e206cc0b08727839a4aac9a081ea8e3f010402e80f725c203dc19c92ab0e4e1cb4425881f0eda1e143aa922687db037c02c805d040e094c160803904821d5c3a787f310961c7c37a87150eda02e400680a705fe0e841f684a5227e481c8a2534785a602241059359268e3e629acc20b01120164169833927760ce4105808900b20b4c1b4935905514eee74082b7054a4d669ac875e8e730b4c876902d1f7e3ab404481cd06d2042c15b82a70ec61fcc39c81a1036606d483693afa4763d3a913c05905a6096c1b18241040a081c856939d01da45149139221228e1ae48a5539d860217a48a5828b045d4d6641d875325614d1e1b482a90ebe20ec3a9805905a64ec4958c25b252d4aae0e6805906724d1a395c72b277640e2909c029046d44760348035242645ea39ad39d0b424ac21fbc019004e0fda395d3af255643cc8768de3205a3efc9d8815a8b1f022404682a904124bbc851415b82160734072805506d20224169815b034e44742c8858f26b20e120adc0550e6a20ec395934702be056c83693c1a63a3d3a955d3af27620b749e08db3206e3e64072825d03a24d84955901902b64c7478c53c185ba021c0e693c106d2082c9e1c2a90eba21343cd9364a78344bc16e81cd1fa237c49b4c25d26d14efe39b82a8a67f19643724737a67e1cda9dec0ff09a94ebe9d793bb039a4ec49de90f321da378c7df82d304e603940b1936525ba1e863f987a0a77b073416e93b3277a37e47ea8ebd02c6036c95553bd85ba07349da8fd11be24da60729368a76b0b7402c81cd26ca4ed494b53b384b64eca9ddd0fb22aa38147eb82d101ca09740b193b983964ede19b92aaa76b1d4c41d879ca76709846fc53b186660cd47df53afa05a40e46d990371f320b7412e833901ca058c0e892aa8f731e8c3dc52478082491a03cc03f00f14eb64258730a757041c0ac8146a753009c00983d880fb017403e52238082488a9d3c1d901ad4e960a48120a61f4c3c1545201812248029d1c04324154e8616080df25294e7e07b92c2a73b03b423f80b88e3b1c7405c535180b24d429cdc1010926035a974d2e9014d4e66146807ca53f017c94f407982f201e238dc0550172015438b871b109620ec380872b00d2051c128832d048d)) (q (ReplayFast.packedGroup 6 0x824913459384e6378a1d7c3b1075e1ab2254c06925524ac21f0c15b223a428a0adc329278101ee03d832d02b601641f084a922aa40dc8978d4b1d7a0b641b481cd010e082c154876125da4b243cf8385267241dc0d980dd034a1d8c38c8593057e194c99dd2f70dad4ce68aa820b26223d6c16c8369065a0aa43af930b048209449d9933181ee060c01f92bea62306d41a944a989520e7a6a6c84f0f371ff42d2475385a2094c06f803905824b6a254c15b04b601ec0ad875320660f8475b834b01be44d40e6808705a2016419693111be200bc3cd875125324b0497e870926521db4036806908f20c0498f8175095202948a3914508aa3534978c0ff09a51e6e89a8eb7069637c40ec82d1065a0904005931f25e2037c0e6808705a201640b6879b25224eea98fc1d9036a4bc67a98177253b043c0a7479b805e037c16892db058607346a4879b0e021c0c38493ad0f324bf437b81a30706029418086530b264bc4252929c8f371e6c036531181ee05f4963d2c7215a4be602092c2a58f037c168820705824b1c12052f186020e0c25285930ffe123a3a9c15b05a20f8403d832d04161d4c74082b725e20a923a9c20b05a21d4c978c75f26164bae12d8240a3134c2c962475385520a941b482b71d890f860ad931307c245543a990368b1f057c95843e1a626056c03d832d0b1e40cc89a8df1039a097407283e120e220e49778fd11ea601148c4815702f6451c9749145251f03d40555189865a20e49478fd087c344d40e68087065a4c747a9810907c2081c856911d808e4d926a6c5ad229211fc8a2479b88f20fa41fd913e87c34c747a9803101ca0974168805904821d4494c8709265211e403686ed07420f84917913e8b1f056c168931300b201ec19680890b1e1e6c7028d4d207241e412e80e51072070c38292c51fae3d8c94c805f0e124ca423c928f02ae05ec038911d2312103c8c0479b84160b4419692eb04ba36cc1b492ff05524bb43cd52eb84160b4419692c50ea21d5494c92ed0e961e2c38482a906d236cc80c80e525e220e40e38f191f324a3c0ab817b00e207c49e2904ca51f043c947814e8b1f0cb49758e0504ba4b1494c8709263a163c7b152eb865a4ecc10582d1258a1d4494c92ed0e120aa41b48db3263a3c642c7c16d27750dfe97c82a886a7042439c434b86961a941a942a78d720d8a0adc07b065a40b487d90ed21e60da416c815b1d5a0adc15387610f3e4bfa0add02d21f6073487682d906d243cc03d832d011a4c4c6f180e502b63efc02f858f20da0dfc975879b1e9e4bb4022810f05520814104802b2426428a2c7d02d039a0da407882d90b1e4be63b0879f06fd1c6e030871a8e6b03b439a52eb83864f0a95bc0e9256d4ba602a9382a44f0b3c913476385b21d8a909c01724254b6e04292daa59b02149d05287810a4ba2920c2df2621217e06e92ea90b700fc961485985a2490242bc1c525991ce616c873885470224151485588fe4d72429c2d3060121460459370909b1b1c97c484b838a4eaa421c063273120ee031939a907307149b04833810a4de2415c6cd263d2086363928680db0154036406980aa01a2037c05500dd01ae02a806a80e30154038461d8d92187230dc6c90c35186636486188c2f1b2430b456f8d9615ba0d0c0870341090602c8240814f021405342a581120a920d1c0870345069e04381a6814702140514439811610e20d2c0870349051e02b8146886f022c21b443b811610ea052c08501490aa604482a8887b022c21e46d78d8e1b5a1b6c6cd06d915ce36585728ae31b2c2b843738d9a0dca1b8c6cd06e10dbe366836e8db31b1c36c42a781120a9a03cc05f00f1207e42188329023210c40847df90861f7a402c84310091ffe42988388f77214c3dd473d90a61cf2377c83b0ddd1e2641d87888e4b20ec39247b590964db2374c84b0dd11e9642587b48f2f1e943cb47818f4a1e023b5c7a50ed51d0e3d287428ffb1ffc3fe47eb8ffe1faa3f1c7ff0fc51f5e3ff87d68f831ffc3e047b38ffe1eca3a0c7ff0e810ea641583a8903b20ac40e48139056204a3dfc82b0f7d1ec641587b0900f20ac40346f990be1be240bc85f102d203642f880c8f471e8c41047cd8f461f323f8c81f0fe11e2e40f878a8e97207c3a546ed909a1bb2368c85b0da1213e42c86d0907321443684837909e1b4241ac8570da120be42a86d08d3f20e434f47c3906e1a7a3d3c8350d3d1be6417869e891f1f0c24743a98f4e0ea2006c6f900191bd637a800c8de71bcc00646ef8dde0032376c6ed00191ba6374800c8e2f038c02a8716a5ff0da40e682d906fd4bbe02a81c301ca05a412e803103621c5a962c05927214ac6085805725894a5e0e19296a543124c9cb525b80c24cc292cc6cb26891b6e36386daa493024492c52118122496a903c091249147fe0319206a3e303ec908444b8126112a058c08d0161091e0308246889b024c226445181261142127c061049d092e030824a84930184124424d80c20932156c09105590abe04882ae85630244158475b812247fa159c0910565053602f814c82a7017c0a9415580be0552040c05d010102b604680ac815f0234057415180be05420a7c05f029d06a604781a8835b023c0d643f980c60fe21fdc06307f50fd61d983f48e9f03ec9104731808648a238fc06123e1) (q (ReplayFast.packedGroup 6 0x4ba40348071209a00d4205903d266e410a37ac0e905a201649dd87010e0e1c243da874b0dee02ac0f8830101ea12ac825464b891e3a0480c833104b61ccc6d98e1b223a4092247c33100f61bd439a848f02ae05840b58e6d1a7a394a247c25b041603a49cd8d2f03864f047f68d770e0a394c0258ee3248605ec76e92e91db6123c01a8ec90c9601c4383874b03e2167c76f464b881e485c768448f81d2070c974820b0112489c15c82d100b201a438087030e0e1c2498687b50e961bdc15481f1060206642cf864b0dda1ffc1f7848e9fdb096c9e0820b01d24e6c0e181e300823b8c3f98f6b82f2490a771c25b041603a49cd82d100b24ae40f584790e9a1bdc18086710c963b8c17a870f0cd51cd637a833100f64c4c39a817104ba070c0748f6b008a4d8496880bf018603d48d092e925de01a4038803508163fb40878ffb234705ec0a74ffba34648548db4fed9fc63fb499b8ffaa3433fe48d091cf02f6490a8d0c25d01d247440348071006a103c8d092152369474607487070e9607c42cf91d0a6134c240f6536184ba4db2977c0e901120b4402c93609ed7097470d81c301d20224168805925de3d1402380ab01ea3e049b08f6a8e6b1cd40ab816102d6369469e8d888e6b03a412d83e11baa011c04481c305a2016405580f51c4e1cd471453e3866e4ac26a3c2bb1a8d4f8694b93df86320db29eec6710c114f6e76885d11dc10cc6816833121d9446e07a802d006a446c8ac53d9a4721bca9ebc78d106d3dae06c80c300e23dac20592151ee94f5601483d6a7a74efc38443f387e640629e8c47f22d14f3e06b82f522d94f2e2e785d122da4ef48af53c988fe45229bac7b526e94f163cb869ea7870bd433653bf8dee0c02387c62b0b7608da37ac33104b60fce198820b059e01ec1f980e50dea1c3c74a82b7005e0a943af930720fe01a29ccc069005e4a749e0508f874211e41f7922f1da11c3e1cc807a8deb0fcc03d86f50e1e41fe0b68f3102ae058c7d28d3d83c24a72387c6f507e60394198820b059e01ec70d90630e1e4db47d281e1021e34f407a908d20fe05ec847841f00e21c049608241272b0cb40aa507f81ea42340878047029a0cb496292990e1201a40388035083e41fc9ca908e9a7b386c831804701551cde0d0873705511c3e37a83f31c36418c0238d3d01ca0cc41058059059e02247988109277600c43808703261a1ba439182a505520ae41b593990e1d4e860128236a733065c05587b501ea4df6846847f21211bd61f9833100f61bd498e816d26f94e5e1088236a6fb03941f0911d1e894d66983806ca5b7126c90a46f58dea447470d81db04160b3c9b68fb902ee3d149dd87012582090419693650026055237ad11d0de93dae07293bb00d200d47b546f59c36076c10582cf263a1bd47a293bb0e024b04120832d26b1386e07282cf056a4b6a1f9c331041602241f98e1b26fa3a5415b80df244d4df60ab937d01b2037c6bb92f91d420ca491d8e52a6fb082c044939726fa35da9cbc15701ee4be49d0537d856e489a70dc3f302ae386c1f68dc2a6f346243af4e1b87e61d5c98e93788eaf03c438ac1570b250fce19883f301b2037c9be8e951aee1c54020929f27811c5606f820b059e1d5c75082a50ebe4c2c120832d27820ca49578e528deb4db47dc83291e010fce198820b059e01ec9be83f31d2a370c15b82a50ebe4d3c985871504820cb437a939726da3e940f0810f02991bd674a87f327323cc21f9c20b00b20b3c04493bf1aee0adc152875f269e4c2c38a8241065a4f0c9578da50396042c99483f308f2386c91783a107561bd401d8e0ea78735dc9e693991b114efe91d80f727420104961817d27820adc9df53c1a6da39b29dfc20b059e0a949a7871526da3c047368037036a028a9dec2f52757126c06b53a184164e6e04483e1244e0adc7505399806e028a9bec33126fa011498e8dc301de4b0c9cbc17927054df69be93131b854c06167930105494e4631b87fea7074db47d2537da6264de66c48329223a37529bbd2310b914db619b8d4ba58a4ab49584593807a4b0a198c33120da352c9b68592a6e31f8c3e1536d84a209d4133911f214601049b6815724894db607481c3059e3efc75681b303d61d1c97e92ed056e4d36051800505493efe077807c8b071f942c1856e9a970cc483680e91f7e378c6a5805501d2070c167808902e20f848518047268a3d3c9a68035220e02ac07a9119222201c49b0c7010e0e1c243da874b0dee07c42558300a6bb4c1c038534d80aa03a4167808900d21c0438387090f6a1d2c37b80ab03e20c0407a84ab22314d160e181b100621c5a99cc0f5223711b40565111883e102c88d9111266f142c1d583d8a5b7082401982a526ee01a27dfc33120da03a49898d4b9d5a06cc15b82cf01124b6c00292269a8f00e410480a3266e0a921f0c089056a352a198c2cf00f60f8475682b701be0cc42c9825101ee4cc47a781b5006e028c388870d25a64c3415282092146010498d92bf1f7e055c1aa92b086633ab406f82b7059e0cc47a781b5006e4b6a28cc36111050cc675680df056e351c167923b1bc600bc99c815702ee06140348fbf22361c0c38484a925fa1bdc19880a705fe146431c9202a673076c01780df056e0b3c17d8771260e01a40b1929d1f7d455695480689a97) (ReplayFast.packedGroup 6 0x41dc08091188943115423c84a12232040434684d4a1e701ec1cd8ebc9fab06cc1cd906c9d7b0cc46f1815b1d5a036c876902d21f60b641b48fd5206e3af483650b581aa134a83bc04b082e44448835037873a01ea7eac15b205a3ab403d81b3073a41b2206d2ff065a4abc9d842c38d1a13620adc3311bc6056c03d933504da428a0adc07b0662378c816815b20da10347ea803305853f560e1871683430da416c93ad261a068400582a8881b03cc0d892d11e9d06861b481cd0341056e03d933502b6428a198c07b21da0cc47ea8ead205a40dc206906ca09f0b641b48ebca06f3ab412890ed26623d3c81b903d873643ea81bd311040a08248518041045d3f56198825100f603e401e807c866340b4876833120da4c4c756807b081b103406e81b303863d6e01c82bb0e27028c389874b03d53b8e9d892fe9d7b070c9c04df981f24b0a198c07b07360cc23a9c65b01ad103691190a287e703e42c94331a1da40b403d90fb06d24c4c756833121460a1c020931b06964ec45a2433184124c449d742c3a66a428a03dc07b058640dc2068157066237e40b8816302da41dc7ea87531eb50cc60ab833101b20fcc83b816b10b63d6a1f9c0d902ae0fca198c157225e4c8475e833120ee05ac0b08f5b1a7a3f52198d0f305ae0cc40ab939e881b0b0c81b912f21e601ec2068df927664db47ea839920ee070c77184a51d793b8e07181c303c23b8c07a9165268a4ba47ad9167021e468a771c08d01c6070c04382d700b23b8c8b2911b017201a48b68701209e1ed2771c0e30386078404382d700b24d149e88f5b2652043c94c939525891d5e08781548173078402f80b8881b0b0c879912f05ae40dc3ab9077081a0944131825522d642d4020874f22ca01f403f80ef1d7a06cc9e880eb0386021c02c87b525c61d1496981ed27c6168c7ea818122cd1036161875720ee0174879912f206e01ec9b68fd503c2103406c80dd01d63af48b2808d007a4b0c0bc8f5b065242d43a793cb22d51036879903726da3f5483b81c3010e0b5c771817903023d6c8b381090362451475e8d47216a40f4198840ca07b06048b380c301f601dc8b28ab30826101c8ac921522bd10360bc8f5b0302459c8a28ebd006e078402e82d700fa0a2c8b59149227e457c20688c72079452602c87190f6a1c8c3a293cb026207b42a288c6a27f11e489f9147804648ba8a2c05d05ae016404680ef227e1ed43a281ed0b3e45a289fc1e108f2035c17a916d209f12348b4503d88f2122c9e74ee3a1e640dc9b68fd503c241dc16b83ed1d7a06cc1988d47216a4b0c061807f051645ac6a485d122bd35261fb814e8eaf0b0c87980f70eae094412a90b50f13010403e475781ee0b0c89790f3206e4db47ea817d07e748ec9618f5b00820ca485a4331807e01047ad90b5065f06d46a342c380f60cc41f982c302ae0cbc6f8817102c605b48388fd11ea61d4e0ed929c8e67142c37ac3af07b10cbe0ab832f20e205ac0b08f531a7a3f4227dc1e1029d0cbe3ab8eb701ee055c12d832f1fa24b1c07b8157065a4d1c247c01325850cbe0ae923b1ea50b0e19883f304b640cc03d848f20e2070c1618df1065e3adc252c02f03661c5a197c05905a2021c07481c3065e4514697928e865f452423f9354858741c481981c301d2096c16883750e664f8c7e881e10dea3b8c0d981eb0ea61d243a690ad0f121bdc16192b706c608149ce42c3a06641c407482d104b61ccc9f18fd1038606cc0f587490e4a1d1c97e92bd00b2021c3a287b50e9a1bdc18082fb05861294196832f1a9112960d9817903023d4c8a38109006e4f8405281310f26129427d87bf08c1352681990710366070c6a4814d020a06847fdd3d706d91bd6168873327c63f440f081c301d2021c02c8eb7011a03bc7fd903d02f23d4c0d881eb256e1d1410387b50dea42b281ec3ed1d6d3fee75b82d104b61ccc9f18fd1038603a41ba832f07da05e47a981b103d61d1c3a692bd0dee4a5c17d830106da18ec3c9876906520b22399c1c301d24b3c3a281eb0366192e9898eb6891f0cc41f9825b20660b4403d81db0e66036407680df01ca451475b8df1011a00f4325848f00ba4ac439792990482081c856874f2296173c2e8914d277a44fa399c07b06620fcc81987331ff63adc81e81cf229140f612d8df1005e01a4381872325fa1c049d682d127723f44043805906ea1ed481e817f02ee451c7a98109036a068c0d08131014a028c270832509f619041b687930f2a1efc3f5846108fe15ba81ec05905a2021c12d8df1005e01a438087b508f24ee47e881db029e009c917913f091245227fdc3f31c353fb61d487a69c374d94697c045008e386a399c3f3206603dc7718d2f0e653b8e01f80411c373d4c19490ac8e231c94388473387e61ccc75b8331206601ec1ba939f02fa060c7e88f53006e06d40848d49066e4ac43948723257a04c40d181a1064a13849e2836c9a5f072c24746f580ba11e49e480d7228a0bd43a7914d0b9e452a325c03d01ee0cdc247d29f1fa10fce198820b07e60adc06f808904b6489a1f9c331091e3a0412d864b02ae1bd41f9817107da36ca37ac15701e24c7478c816d0b2636ca325c331091e3a0432586f50e6b0724827470582f24b0a37ac0e904b60f84812804701124c4c6d986f51e324b4407a904b25de)))) (q (q (ReplayFast.packedGroup 6 0x69619982dd040e09043aa923925563f4407c8329034a3d4a0f5c10d1d6e056c03d903305d2453489a8333039a0b7407c808700b20c141f490ad00820ff483881b303d61d343a287a10f6a194c1c143fda6364cc41a58f53036a2aba1f4c33305ba081c120875524724aac7e8832900f23d4a0cbc1971be10ea691190ac832f44d407c9033032e0afe99a90ac832f00f419982dd040e09043aa923925563f4419487051ea504360ad807b021a065c1d483e91d0209840178d3b06ea0b5c10580690e024b0498692c505520a9418d836f057e4f5a1f4c26107520fa41cd873520310fa6079808d05ce0ff416b808900b24b043da92c508f20cdc1f78f9887530ea41cd81cf038642421e0d0930ba6420a1d4c26107520b5c044805907360f0405f810109460fa401780311d2a3b6c72992e91dba05ec9cc8edf0e0211fc3da43e984160b5c1f482a90112016403487010e0e1ed43a5937d094a07ac0cc908f0dd10f0617382d707821c0496092c5065a128c0f0805901121ed423c83ef0e33007c0aa421384260caa251c2d72782129425143c180d201c41e08035005e3b2438c8ee1051208c238cc41108423b4490b8eda87834d9c034802f1d410ea61cd826105ce023407982d700b202241e087010f6a11e41f792cf094613a49a283a889d303cc96844a3a7723e921f7c05f03c2035a1e0c26101e60f020cbc10d032e01ec0ad83ef20720984740802f00d21c04960907687fb1c049b3933520490fbe81c826101e60ccc96292990e120f06034802d0155065e086815b05ae022402c807b032e03cc07e81011d7a0f047629187005e098403487010f6a11fc8c543c19d7a0b5c1058369055209841f44197821a056c130819683db1c2c3e684c0833b3a849888f44832f04340ad82d70416022402c807b0e6e07b40e68ebd07de3b1401780690e021c0c960930d25fa1c8c96282a9054a0cb40cb819d05764abc05286e9217a3d8c22a83a1026213dc1e0917b009e0f6a1f7c1cd1d7a4c747b18329223a42f20f6c07b02b6043439b82d70416022402c83ef07d20aa4366836906d63b1401780690e021c0c38392c10f6a4bf4391874b258a11e419683fd1ec64abc83c81b3014a07b422a859b0946461c26b868b0d1a463c2e7918c87fb4eb427443e985ae022402c875f25da4c1c38c806900e211e401a802f07d23b2490a8ed087df01ec0ad810d0e6e1ce41f79079268a4b447b143ef80be0b5c105808900b24c747b18109006201a438087b50dd211e41d083ef07fa460239cc2d70416022402c836905521d7c9769335260e1c649b3806900e211e401a83e92186485486644e9821206d437481a3014a04c41f784e907823fb239bc2d704161ce47eb836905521d7c983936700d23ee401787368e730b5c9dc4737a66a39b2086c07b072e0432396c6630dbd1ca619b81468de70e6c80c458380ba0a1c45a80d7157a0c4c32d862889c7004403e43a9a7c63c02198c6590c51069601f870483430954831410d82b60b5c105808900b201ec08680f901e603f40808db31c0a370c6bb8ebd1c4e0da40d9872d0e6e0aa40d081ed00064bb4386871909460292086c15b05ae022402c807b021a40e46d981a52032071c9898e8106623e641d4833303d61d243a687450e964c2c3d087b5258a0e0c23c82630da6490482890530d12486a1d4c1b71e3200fc7b54331a6263a040d29019038e34ec16b820b0112016419c83311e3200dc0db884b020e1ca491c86f325fa1c8c976871d269a029409882bf0782138c1f783a910690cc619c93131d02069480c81c705ae022402c803f066240949238187209a160c13190510e9e210c82590430b4611f49a94583a58a1d543a5878b03e214ec1b1433185ae082c15d82a50ebe4c2c87d92c4834b0b5c10593131d020cc47cc817d248e409415d81a486630b5c105833903a20cc478c933104a20a1c96290250ea20aec97682a486630b5c105808900b200dc08381470e5248e4376871d074211e41f7922f2085069612a82a506664de2086c15b05ae082c044805900f60cc48838ebd2222413c6938e051b860da439c87630e5a0aa408682bf03da1d8497692c90e3220dc2c181a4a09f0b5c6a3904f244642f2827c2d71a8e082c98893512232446c0bc9247209e418a888c09505ae082c0d987f31b8641e401f836905521d7c96992ab1f4a4b940bc8136a20f0b5c105912f220e38141b4931122220aa2883c2d71a8e44fc85e828700824c6c883514585d21a24189513f85ae082c1b4873926224d4415481050ebe4c2c88f817d268e491c1968f45258a0944998512f812a0b5c10581b5224238149e6840d86d20aa42068760a2434d047b1803f2662060c128936d24863f5a88fcf01266209449d892c4a20f441c7eb511ba09e3cc288cd04f1f4944463b08d89081b1e7c2065107a6da43ee128807ca1e7082c16b82a50ebe4c2c128907786664b127eac05f274d0cc6198815a9d7b07340e190788e2f4c4c0558dc3008a06c46c4433180f60b5c105833109433b141bfc369039a0ccc1bf4331a66a4c4c6ea8e0504aa1dba0adc07b205a43b41988de302b63ab475e90f320da070c7ea82e701b600bc02a80870e2e07ac12887490e8e1d2c13c826d260e4bf495e911f214601ac05180a509421c7416d829d22424a5c3448f4f0626) (q (ReplayFast.packedGroup 6 0x20d440e861a9c0b13246f8c30d0d2d378e26485b69bab13fc6e1c7d7109d36ce22385769b4b1d044274d478fee169269ec3bf0a1934ee3a181bc9a5f12c431c84629a4f13ac2bb48b583be06a23f9c4cf0b651d8e33080d68ec30e642d9475d825e06f239cc3bf08dd1cde0ef807a8e6b207441a4727823a06a2391c78d0e751c5e366883706321e341b84715a65e1aea382c31906e11bce27085728ddf0bb499246e98116121c3da4653811a03c406b464b802608ba2c9c5d70b07204c3d3438586d20e12252c44f08a60eb423b440d894a072c20644a5894a3e540e9903a894b07440e681d51f39128e03d8f9c881b073c0e68fda87fb039c06d80e51d7d0fce967870c87d300d40728277083601b21d4c3a922c210648ab43a9880a103c8ae40ad807a02b21d0c2e90d161254335437f822e4d1a1a9c1dd022e06a2197c28926ad0afe19a8146832f03e40218196834704440cec1d7035101ee0d481ab023e15da03cc2b504124c02005c07b001601e40ce8df1073a05c4838419d82ae03e41ce907102d6216c7a94183810e016416e81cd253501e6005815700f601e40ce82bf01c6036c0c1901907fa058c0d18fa51a7a41e20c1c1831d024c740b68f188307060c98e81a307410afe0ce80d90016055c1a982bf1b66406406e85931d010afe1a9819d00f2002c0ab807b057e0cbc1f98dc2865f067406c800b02ae216a15fc15707d2491c06c8157258600f4252832f01ba0afa1a9c35306fe48ec6d9437f881a0d4e005815700f60dfc6d98f19248e0d4a1bfc19d01b201e4005807b07360b5c0ab837f248e020412883a8881b01e403d839b24760dfa0cec00b033a40dc20681712031103681b819d001610340058079033a40dc0b881a320f112862dd93c6881b05c483f43fd82da05c479843c18b7a1ab20d1c2610345060e1cd82d7030605b47b1419d80f2002c0ab819d078236cc6e183e907e70dfc0b08d3d1b490fa66e1816b1b110f0603d80f900f2002c0ab885b0781068e16b81a287830f0480c816b1e310f060ab924701f20b5c38a87f3065e351c7a2816b20c50cbe729816b1d29067603c82d70416002c03d832f078206746d9839b06fd06760ce8f1902ba05bc7cc904d0b5a48aa197c07b00f20b5c105832f078348ec1e08db286ff0b5c105837e87830e6c2068e04865f01ec03c820b00b2002c1e0832f1b6638a41cd81cf08fe02e4702432f80f6002c0ab9247065e0d4c78c432f80f6002c03c819d82ae491c1f4839b05ae0ea4251819d1d8a0cbc85e419d841609540ce43e981fa1c521e0c1571c4e3e04923832921ad01e600580791bc640dc0b8906c876f0edc1da86ac80f301ec005815701f2216c03c40b981120b641b4930e80f3002c7a7807902d641b203cc07b0016055c92390a31e9e40b410480791d5a4c4481e407982ae0fca005c00b00f202e46f880e301b641c470d8eb682b70ce495592ad048102e603c800b206e41c406e864a80f3002c03d807901c602e41ce90188173002c03c80db01c602d40ad807b01720f0474a43e584c24b121e0c18307430e6c762418384c2068a05cc00b01b24b44005807902b601ec0c1826105ce023407380e301b20e6c846938303c202e441d83c08307002c03c80e701c6056c10580b3016a016403d903720f23cc48468369021200c4154875f260e1bbc99a83a120c6095c03783e523fe420a03cc00b02b601ec03c8db3030640e49898e8101ba1bca0c1c3e926263a0406e901903064cc49239025057643ca1f4cf1924460d4e194902480f301ec1cb8078857f0ca483141a1903e1fa42b74197851a01f203cc00b02b6065c0d082bf0b0601e46bb80dd1b850afe0cb815b0416002c05a837f008a036403c90fb26da1c147eb4079841602d406c836905521d7c3b0930b0f3e41dc12880791dc5068615f819700f6056c105800b016a06841a9837f86fe38121a9c0b503064cc4923828d06a63b1485e918d01c2461c2df93a322f50d4e99882510246082c1b4935105521d7c985911f258a0cb495741a1824644840d042bf832e048c0ad820b001602d403d82bf2222128403d815b0016065c05a80d902461c5c15fd12f224235dc0d0c3e907fa0afa0cbc15b0416002c05a807b032e06843ae8f6324460d4a2c1cec501ba41e2252cf3101ba394a1d4c1a31ec60d4e19490bc8347082c0d141a19c0a0d4c6c44197832e0ea43f99335094606c40d044a384aa3d121d4c19704a2082c89783a907fa35dc762931b04aa01040ce43fd84a24cd41fe82551ba90ff601e931a8753082c1f493131d8a0ea473643e9841638146d283a986d24aac99582a8832f0ea410581a3032d0ea615f912f26261dbc76242bf841638140d1c36906664de415441979ec606c483c410d8cbe1b7a005c10d00f6056c0cb800b206609840d18eb7073641c40e1c1c30949068e0798d2f0155002e0cb810d2066056c03d82f7226a0b740e6826106664ee40f58fd1057e3adc01780690e021c0c9d692c125fa090400583a90146068c8fe80a4875306cc98f9070857f0b741308333057e07ae1039367254e09020cbc07b072e065a0d2c49b245d065e03d810d1be2056c0cb82550751065e086807b1be2056c0cb807b021a056c819913503d60694856924700820a1c75b833301f20ff483881b30e4e3f442c1814b155d) (ReplayFast.packedGroup 6 0xa76257867e83330234047809d134226042b68d951f36105c7cb409d813a39bc22b8e68813b116c22e8fe4810704b438c80c7018a0084047901101061abc1278395012e027c04d837921ae066c472409b9fb60cdc87f4097812e271c2c589d6812f16042c889ea810703240629011025a1c6405d80230022023c36186f30136156c91792c30406221c47a8145120e020c46b858111a1020e0e78093011a020c048819b0332247443789c70b12079c7d08e611f4a3e8c14e829f012e02741d392ba920f3e440b88d9491eb227c2c088a4910f023c04f84a32712227a251c1451f5205c46d5409b8de640440968719011e026c46589b9136a16040cd809f9f3a0cdc817409b8e3204b480884a30d821bcc361852f09be221c04d91cf013d026e2ef86cd0b02162c4c389d70dbe190c04d89cb0c7612cc741409b91ea024c0468023002219c41ec8471013523d606480bb117f1a1c26c488786361c6406380c501760234048808f10d6221c19b902f21e20cd415082b7057643fc86690f7214e0e5480982890625221e26f86cd26e214a2435ce71066e3ac2379c0c70042093a251c31b011e248445d891b123a066c27085810ae23e7419a91210fd90f8e2588d4c813f263c366863f13460f0c888409b804600441ea80910042026c4d489810c0626bc11988f50542128a04dc0c901760234041802300220244010808f245e134c1ea809b118e26540508603046623cc1e582271d39026e1e184ad207e3f9489c91971d96072c0858057053a0a7c1f183e7013e026c95d41bb8126023c351857e825b241c09689470376250c8bd893f0d9a18fc42787d70a62137c27f812f117d128e1e38227215506ee0dd88be886340ec2d341bb8336251c483863f0d9a4992096c12512a61c6406480c50126008c04788bf025a066c0dd85570d861abc91789570b22128c82b851f208d06ee49f88bf0336241c05d801f0022023c0dd86af0d8615744438139258604a46be81631ddd06ee4ab819b011a023c2c88e850142473c49c412d8126023c09641258e32024c04791d1225e0d6445f8947258e0494096c57b1285049649f863f10d61b3404680830122023c0cd86d1106e1d0c3f286f3239e24e405084311cee397c0de81bb053e04b409293d910954b1e31f86cd0da21e0418c8361110e15640ff818d02464ae6115832a935f269480989aea56f47e436c51cf812602340118011239d4abe32186e4a557397c19b8e74a54f0cd47fd529f8f864a6e3eb84fca3fb1f5c3e1512fa25e474436691fd06b218fc49f883722f61f944a1929783364962932c8370fca4962921c6a10c5549061eb8512a3fb47442a391fd0fae024c047812f09fe137427083590afa250a913c64306ea1b828fec6cd0c7e213a8e8c359120d473e1ec8474a36f201c3be516ba2d606c40da8e608dd31ba498251a3845639ca8d0cf230366391269dcd3b0da1463e0db8f90a31b024c04684c908e54046049808f0af53a3604890111d1a06cc0da8f269d1b404404680911c9206c4746518b85423c4273cc08d0122023c0cd80a1204239e415a8e76a19b433446c51878866185a8c0c4e109fd45ee049808f22c945b68b68127025e22628b6c8790256232a8b5ceef1c7e06cc778516989be14dc27f5135828a14dc094852924ca13fa876c2a1086644d47e8833921d9459e15084330c35408e3c087d8a0430234048808f1ce6408415b9022a2cb13ac2be515f805e01a28aec08d011e403c78781b71ce93a0e41a86fd0cfd135e4fa89e5019202ec046808f135a135c74151598d9a4f5c1b8514d8c6a0a841b88619229720743c94829905220d2741c4b101423a0a8a4c835227f201c2e15011811a02440478e77202206dc78850d793ae0de44a147358e6a1862866c19b1391404e049809106613fee3668ffa9e5718dc31889ec9d1f404c8668f2b036a3a3a809d0d7202544be1ac88bea2431e5c1b7511f8b0a15c288ec6ff09fd446e0db81b11d054466049808d08e544466e184fca20f196434a50fb8d7620fc879c8030b891c660628718a1af3c4c0db8e7aa19b06c40d98e4ca1870bac10a8248a17b4aa40a350ad85ca083413d8248a1472dd41e28b68a1271ffc43086d89ff718d41508ffa8437086c10e86aca12302241679328a11f083413f8248a11b022c24287b4a1070b740ea92e2a0ff076c06b50798af24822838c49b07f541b6346849309a9418e1719206a0a718dc2e2485d90ba20f24bfc3cb078e25fa828c45b08ae393a827c6fd108941369968570801b1ee4006504b89361b7a821c0ff01e239527fbcff51fee173c7de503d8c2a01e27f3c41f082e3f9a81dc7fd109d40e630a8656a06f024417680d6a067041c0858e40854b0b3c10482b5054940b606a80c3204b092400a807ca03319e41804fed83ba045c0aa4fd785ca0a041894fc383c6169a7dcc8070b893e6619a8fc29f2b137c29884fe9ed7175c7b1c80d10013d1626f8f449ea7162c36d85a71e9f1ff44334f458a621b6c27f87d310c53cc62ae85b0828304440d4413b8282004c09d4f1989d61432771c5571d893b862868edf8d461b0a1eec80510350f4e1e9801707b93b7623484d09db720d437e86849da308ac1644ec98b0a169a762c4eb0a1d3afe40185c29d7b13ac2894e958b161b5a740c30d0d2138a6186839e9c37))) (q (ReplayFast.packedGroup 6 0x3ac42978f0107d639ec030805f0136266c1bc89589e030dd41f5899b0f36262a758c06300c2017c7f98337222d222673d852f114222c46fe888511120dd43cd488980c2017c04d837911111e6e3bd879b10cd37f635886c09193094c6fe4875919221d273dceb11f9a1abc36080cf017a018c030805f0c0613647808fd122263fbc19b8e7b11093c0606780bd09b2032c1018f009fa30fac4474fcd9d0a3e9e7d3835706aa21ea7d3c88506ba23a2780c05f00ba3c046d381611b893c060b881631f4d3ac6357855b0d821b7c3718eb11d5e3c027e4c935128a3e4449d4fa587d623ba7d0c3c722093e760308f9d04e609b484e4f9d80c201746ee82671b9537fe007801b04691f866ff83eb1f3623dc26f83c724ea10943d887e09f37018c02e825b04c237da6ffc06300ba23bc12d82611bfe174c6fb4f0187163c027cbc63724053e4e9b892749f23137c93a85a50fb61fd2780c93507d624ec49a8063003a003c1ec83c7232d3ac6030805f0dbe3abc89283371ffd3abe06780bd117d3a16030805f1cf70e2c1a54e71851a0202737c015048d39a60b193b6843f1a9c355821e9cc306040a74e5f8a1a04f23e4d3590f913676021807e93af0eb422549cb838e4ad24e4c6b30dc126d613a8300935f15b40d349a980ae074c99449a583a2041c0ae82be93470eec35649a1802a04da4cac0bd01760eb4026802a92fb05dc0a74961809a0f5a498c2011261255e24c861f077611324a9c835103a185a3f5c7950fd615c2252c4a508e5250e40b87769263132c2d9487590ea04bc44a48c9824e04ac464491d80be053c00f80d692370184124802101ad242e51880a11405239675f883e91971b2c18d819b24d1231e1e385c291871acc1c586e29177076c81b48938c6e17d4441c3c71d7d21be27c85c88e33111c23a46f38bca18f42e1846109471f0440443d58c82028441a87bf08c906ee0b881750b5506660df926d0a0504b602480b0813f0bdc34040978ab61b0a041c6c70d9225f4809896c8017002c041897706b224c2041c00b121624c4064802300220084379809f0106025c360812d0c0608cc475895d245e089c11e83eb214104b6485812d12e225a406480bb011a02444ae84d909660cdc8778eaf056e0aec87a8289214904b64b8890b018e02ec008802111d60c4c11982f9044e08f484e4125866a427a04bc9310e32031c06286af03760e5404b83350135020e379800b12621c6406480c7018a049436186af13420e544be896d0cde194404141258016027c4b489310e32031405d8011024a45ec2ad8965111a080c96185810945049600588c312621bcc4858719003e00444b0813f011a0244092812f1dea38fc77b8333056e3bec1cd8ef8824b0234047916b10dd027e49887190126007c008808f1186027c2ab855d12c204e444684df0252051489a8eef1e0215b42bd8964813f1bcc49887190192031c062801f00221b1436186a30d5e2684337839512fa25b43288083028a22340ff818d073e06440cb850d027d020e7ef83331f91002e38c812d01060494379800b03321b0c4d0809f1245066645d8093003e004404785570aba04e448d888309be04a40a291351dde3c042b6857b1239027e30887190192031c06286af0cde0e54496865106f23f7c19b910280171bcc38c80c7018a0244005809f11b20a840cc86c30d5e0e54472837907a9066605d801f002202442ab855d027221e496181451dee05b46ce409f8176008c00f801113421b0c2ab855d119604e443c88c725860f640a283c71dfa05b46d0400b8de61c6406380c5011e250c2b5819b00161b0c35789a1072a027c0cc82a10b2227c20ccc091011e40ac19990308017023c04692ab0142007c00880910aae157409c886f0b5a027c0059119134a224c15081451f25002e05d80112586024c0118091011e18448e7800b07b2224c0a281989287254c4a182a112ae26843618557239e26524d0c0930122490a4cac719011a007c008855d027240444da89a1113e028409481451c7d255e049808f0af627224a9d01106ea435c4a3c6af0dc5250e379831b0e32031c062809106da1e443e983d5072a1abc80886c30aae15744da889f09af04a48b443d5a1d20cdc7e64125810604b4092892b11c20f5426b89d1127f45ec8e744d791c2066c8c6892b0022008404789990c0a179411b822b20510f5638c80c7011a008404789ad014240444e8819b049e4aaa041c12d0636049438c80930122020c49583d522f6274449f89ad09ae27bc1508433254e3f4226bc125010604b418d83d5127e45ec4e8892b11c226b438c80c7018a023404780a10336397c26b833520260e5473d493fa2f6274449580c90176024c04680110122008449f89ef0c5211cc26c868b11c208dc0cd822b204124fe4958635054245ec4e8915903362382483c63b24050f56092808307aa27944e0892b1332151448387d5100e18fc1e385e50b8524e615086350c31241e4838093011a13f41df8474920f024c04784dd09c215f44e848f586360de47fd43d5824a020c495812d0e320f52468c8050f210f564d689c113ca032406380bb011a008c0088091004226641ea84d3095a0f0c46891391d96091c15b82bb22b609ec86248d1895a0f0c443d109066e3f92437c08f011a4aac8ae8337231e3bba14fc63322cd) (q (ReplayFast.packedGroup 6 0x19aa998c20704aa0902997c04b027d338e31b86310c7a338a996cbed0c7633f2995ca0b140e152450a416f82de35ea990c40b22b14c7e324937a8bdb17a42f68b70a62304bc7a2530f87960f1c5b340ef840e0b7412040ad81de02b2984c289041e08ca982c4eb0af147ee8fd86d6a5df29641ac8aaa886f0e9422b84369eb702dc05a81b31eb5492610a9248a5d3047c2ba9280a5cb03dc04052d182e2038c03452c78506093295dc5b9088a189295ac22904562ab2955c03101ca01a21ddc09300be0d241a0927d0d5a0eec0154669841a093a333c66701aa19a27b5d0530c923daa953c6a10d4e0a0c93e927185ca0922932c049015536366c681631e09490e29b853d0a8633e28efc0432585474637b82fa9ce303e4738518f802e48ba8b5c63d0b85459e29a853b136d028e0db80a2a2bb0ffc716515b89c213f281dd03b0b5542469a1934f21211c4e0db80dd0e25028e16080a2a2b3456420b841b237d45668cb8421233944d63538626a25f06dc06e80a4a25700dc0da8130a24b032c00c81a88e2300dc06e87109b8b36fc6e283ff1b8144861ff8da6a1af102486b510d8032003c09f8559026d1bee0af930900d1029e16080a6897f1bec25f5103840e090287fc6490ba943d637f86baa05f40bc2124e27830a389a211d0f52332108c8ce50f58832106c8e24fc9880a104420791ac83d7095c0f546bf8d5e1afa713c50b1f91267e713845d1af125fe4bf83c5133d43c683e840b210143be84a840b2111435e2018e10a19b18c42e248c9919237aa817c7b3108d217e043885ea02f0b749bf5009805e4b2a7ffc01d001e0f62388c1b70e213a4e7ff9017036a3a4a7ffc1b7036239fa6d8c4470c4935ae1d384369ad335a46bf8d67036635f26b4cd691ad606d46d84d69836e06c46b44ffb845618fc2e54711814a1c4409849bb803a003c1ec806300c2017c4dd83c707d63f8419b91049f370ca42e34f018d5e1b02462c7fd1f2a169c09183db83c6062a161cfff1e020b0c031806100ba003c00d83db0ab6223c4628ffb10f63f4411a82292142245e1308dd2918b40ac16143db9ffe0b0c4628dfd0d821abc815902f126a3ac448b80e71f3619c4815849f00c20074007847d219a4024894827900e21c2c3e684bd08aa0f6a804cf9b00be17448048261066e1a5c18688e8a19b46c42e8910ca05f40ac4c189351f363ac4338847d122e039c01a806b0e161f341e584bc922f018402e902f1bd1243e1ba8f44918b23147808123219a177c29789171306264c30184df09fe23bc48787d50c7e089c7dc4917918a048c16190cd003a003c1ec806300ba006c86b89bb07d6180c47b8233122e089c86084171ba5435e780852f21ad43a626f9274a19b0b0c78088c5024614bc866898b136e435e1e384df0a021f3c3ed9274a19b048c35e84b313063e543ea88070dfa18dc33885df00c20174304905304420a3c17b86810c86192436f899a918b2314161801d001e43341ec909ea19b23147ff8f010a5e017c02e888f1316260c0c581e324e123167ff82c3219a435c46282c300c6018400e800f0816105c1ec9104a1af00c407386b700c6017c00e800f04c201a4383878b06c60cdc1ec88c50816105c7f04ffb8c063fec44750cda19a23164c1812f11894336866805d003a003c1ec8e14a19b0b0c031805d07fe38827ffc019001e055c7ff813d1f9b3f347ed509f80c6427c855c40b082e3da284fc06300ba40866c383ff1b093f6e02f805d1fb53ffe02f8f0100c23ffc1a583751d0a14bc16190211316266c36d88670ffa49ec4625021a052017c02e840b07fe36ac70a815d0a16363a7ffcf010586018c02f909f20423ffc205841702da058c77f850b1fc1408681090cd126940868108157058642ac25990cd129a180c7d350cd828a017c02e8daaa157018c02f805d128a05141f58da2a13f3c040ab8560a06318dc21850219bfa4082817c05d0ba238e2810d02f204140ae031805d205647242108e20a05f0b0c02e90292057102c2048e38a053018c02f805d1c42058c7f9502180c6018402f8935028a3f147f985d120113ffe1ab89349ff7228425988aa9e033c04161806300c2017c02e8e33200a449c8e18337081649cc49a4f019ff63c0447e853911dd3c0616186c3019e033435786c50c0619b43f08f01083e264c324899a9ff7018c030805f1ff6445c28f8fc49ff709843f0c06300be01747fd42c38fc2018c02f805d05863fee7198dab0a3e3882161c7e105861b0a780c06300be478c8e5851f20150b0e3f086b10d5e1b141618ffb0c063c027fdc8ef11d20fac75842c3819e02f4030826104e6449416190f69fb73bc47ed816b1fbf05846bd4fdb80be3bc402e8d979b2e05746bf4fc98032003c09c4ef182e205b40b18ef08fc31f840ab805f1f9a3f240b181711f513f3606580bd04053f2602f805d1b5605846e34fa5872a0e7a7cdc0cf019a018c030866d1cf7222489491170b9a44aa444c8892392173c8e548898ba2174c8f247e1911239ec031806100ba3c0430187e1224a37a488b868d21ee09cc7d247e1911239ec78086030bbe14bc7e48eaf0d1a3f347cd87e10ab621ea7e6c52f1fa2156c3f04fc980c6017471691bd04c23e92780c0cf019a02f4031806109b219b489291bd0ba6477a444c8890ab614bc6fe8fc91cf6) (ReplayFast.packedGroup 6 0xedc917553d8796456ca9dd4230b9552be1e594aeaa7314e429e8a6eaa6f14cc29b8a72aa6b034c269553387d64712a98c11b02a14a0e2179282a8df1fdc430946e8e7310bc39c552f8fca15c2a96c5610d8951be2c5946eaa57162ca05482d8ffa20b2a94c4b1095a32c2a93c6172a4b190ca395523901a208aa90c6c70d92348287ad0f524a1547e1e19250aa3b190c36f511f89c2447a996d32d0c5e18d45f74ced8d961b24676551b86b23092a8ccc570a8a30baa8bc359169d545661f85491851544e26f9110aa1f543ca85c5310a76542a921d50f0a6214ec9218a8eaa1f544c29a950eaa2733e429f8cacaa231334239550f8a663312a86c3591289542e29c8cb2aa13053c1a54d47a4b216046a35507893251caa82c375073d540e17b839eaa03159c28654ff8a8614fc53954fd8d961b24686542da85a11d2a7dc47529f303d426c54f792a20d5c45654f586b24c8aa79c3ad0899539e1ac94e6a9e3156c36254ef86c22912977c36125dd1bc602b86f0a77b4ef431a862f181553b63188c070c823392a75c52f0a2953a632485e90cfd08be1ac8c508423084411754e786c22942a18c4e52861528636594a09a5b028469654e5845648ca7dad0c10a4a3ed2a71c58b24f553861f590fea9bf08ac2e454dd83ce10c2a6dc3ad08a1536629394d78fbe1fa2602c6370c7e3012a6ac1e70371534e8db85c4a9a318fc56754cf860e0a3aa66c58118b1530e11594c2a99708ac1148b3aa99303cc34a530381aa4c0aa63c5f90a9e43eaa62c22b1671530e41794bfa4c2201419594bf0b9153061af8b2e92c313ac4b0547d899251f24b0c50d1d8a0eb44b054bf877e048c28954bd8a5e143aa5dc4eb2973013c0258512a96f0d545c154b58c060c3414854b397d64dec5c054b18c7e1ffaa57c5c325374a6c40454ad8bbe3c02a55c3cb078e328aa54c12b09fd51be36b946f0b49529e2a283c709f95296091832a864b213c90187d7064a13faa51c6510dad52862709110a93f0f2c75f549d81d6272aa4dc35f168552661ac8ba8a92f08aca1f54958a4a39629d8c12f28a64ec2a26d44d1011524e1148b42a4b7005492d54918d620d32a47c6a30dc51afe29786bea91b0c5c37c54038ca24fda3f1c7fd0fc61f5c26f858b2805522e122834aa9131a8c36054878256281aa42c35915bd505e93087d3282e0caaa41c7d7271152061868694a8ff13242d9547d812a11daa3dc6b128b951e626485aea8ef13243475475861e0c1c06b54738d5e1b7aa38c6031e0151be24f86430d1d51b624f86430d2951ae40293830b8951a602380b0a8cf07fc2d854658c863a02a31c4df09fd268e1dc89a2a8c30d645d5545f832a15e2a2ec6030d81516e24c80d697c318fc31e8be0a8b31a8c2bc5457893e118aa2ad1b70655514e404880b0f021f5ca27d44f065551462f186baa89f1a74281544d8fae14129fcc49127f1512e6e18504a89304bc6ea544789be3752a22c3cb249d510e2c58430a8831614218543f8d9218c4a1ed2310b89254e364863112a550ee34386de8e471c8c9d354398a7e1aeaa1bc49109b150d624885aea8670d641af8b50a86316442b7542f8d8e40eaa16c453092211da91ac1e72075136e2d384db0d75357e6af9234a85717946684d478fce351aa14c027002e04f2a13c6310c35509628194238fae2022a0fc49905de507aa10c6b30699507e157802908a550762f486baa83717f435d54198c9217a441041af83ba06baa0bc69d09fd505607f84d8a8271784a08c6372291503e259903aa81b209433f540b8c921b5aa04c52f24e5501e3248cfca80b04bc0958a16a80713f429383ff0b495006357810c91cb0f1c47253ff809e0f629fec0ed26e94fee26293f989321a529a1d34303214fde1f585d48c3b194430e53f5903e206c30d53f38b16169a9f8c12f1f294fbe1e392509993192466453ed8c8e20829f5c81d10ca1b629f4cb29025e340a9f3c81f10354f962d785b327c307fc2b253d98c921b629e8c2ef0d294f3e1ec8476a3f717448fd53cd8f2e0dc29e5c6c70e294f2641f86baa78f0d641b0835f14354f160f1839ea7830de47a24e1b8d9218c470d4d3b825e34ea9dec6371a3d1bee07186faa773013c1eb40b9839a02e27b5c5e11ed5028e07480a29cd3098473449b585a626d2379c3c50de54ede0769018a1070164841438585b20e120adc2dd02b54da61689368a64303ec42d485981ca2162895c49f2641435e084912a814f00e40534fc98822435a211cfc9084526be0e789aea76718c4463506d820241b2197c101065d0afe0e882bea68b05a49a242a385b20a8a42ac0eb10a9214e074885290a3120c428534d84fa4d32984c04f261110de23d8436a5cb062497252c785ca4b1a897c037225d25f60ec897ca76318c42e44fd781f23f5a829c5e120a53efe179824e9097015c425484381f2210a419c0db1065020e3668082807b00f47df475b85d61d6a9d7c44f089a13ac1d68512a74f021c0448704a73b1b1c41a539b8a6213f29ccc6cd10694e260959168a707177c3605381871627229bfc37513914df64128680a6f7179c11393798c7e17129b8c2e504994d86106824aa6b318dc2e15355869625429a8c6ab06a14d36020934aa51309ec944534382a61d5c0c9534181ea02ba970c2b525c14cde24c82ef0c46))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4a424c9b713c2018c02f88491fe214fc4c54849936e278442488a186c222827d0c019001e04fa424c05f00ba063c0918191136e2784a8689b713c24edc47e806100be01741a5838b06ea0e6c4f38967052e0a3c18c85df04420cac3bb878123f221243bd851b0d75389e02f806300c256ec7de49b79c4e3fd4161806300c20174292851d222a37840b188a10ab626dc4c5806300c2007400783d91f413fd616193b711fa018402f8e271fea2514358947b1bfa0d444ee85df062a262c4b386cd07d6148c3d388130baa43fc321947313cd3fd619b8e27ab764edc47e8e271142569c030805d052e018c02f8ff5061a262c2f589dcab4f4edc47e80cf017a018c02f805d003a003c30195bb131613647f78da3082e107c7f08ff10ab60f62713d3b711fa033c05e806300be0174ad3860313161364add8fef1b46105c0b6841f02e23f8477f8ff11c4e3e8aaddc3eb1315569e1ab8dfd12894ede9db835f13c20b0c128806300be0074007801b24e608d4114835d131622842ad89b707b2507e1e38fb4a23b447435d53b786aa25128b3d167137e14c44f040a3806e028a9b4c2d5276d0e160e68384a6470cdc9b451b98c62185a845c6310c314126311941e992f18c42e140a781be029a646c6c71919312e3638c9692fb043c4be4c378d6247da3b9c0570ee526d619980ee92970b4c99486f71369252620b803500d517be2f7960c8273493409c46ff8d5e1b7c17a89468bdf569c2f78c370996130c4a589492c06251a2fec4cf2c0517be2fe84552c22133c615960f0d0e0fec1f58f010dfe30ac2a08157264631742f791c52392422c2b28c4b2bd23fd40af81592b76216c7be4c4ba39241249828c4b089e15b48dc5611ac1e17f422a84d5018219aab07d4732b4f31741b086fe8bfb127c37f8495098e124436f94731856316c3518c5d0a8217f41f59279108a20f43d887db085615dc62584e502c614aaa0dc4e5033615c237fcc2b14a6583c62e960d0a7e58442ac8c412b4e131c2618c5b186e506c37f951eab4f4c8c60d86cd129625242f79613071e0e34b01957b099e30dcad38c5aac270e7c1d086e4ac234c8c2d8560f8d5e47dab06d3230b65582e07f9316a6474c8c1cc86e2ac130804b0156078ab2143a991c6af18ba07fc99147638cbe1d8ab02c43f0aed580e1c7838d01ad58062ac9466abff0c141cf485d90ba1aeaaecc5850ef5108e2118e132bb238d2afec2f30d21229615093de8aa722942a78553112122964528555131d57ee35486a1069d546603b8102aa2b5454a8c55f989d613bc94055f784920d2aaf2c5910b16342a952c58b1a9944c632e95f10d2942de15082c49287250c30c50afa54a04c264bc6cd0d92325a646c6cb0d9a3232760c0932bc93ae675c91311d820aec85b4eb9a15e0ad41608eb8a15f3a8c15b90aeabeb437c77482c122e157ce17182b0abe30b8c1748626abdf0b8c15655ed85420db2a9ac0bf2a6957ae0ee814e9b1b36340b6815d1b5157a60ee81170299579e0ef92808c97009432555e5875a00aaaf1c3c3198957861af8361145d577e1dc844aabab046c0aa44fb86a213ec1a65515aa2a153caea55dd85e20922aedc2f50cdd573eae78c0eabb3100c70f55d789ca137c67855d5984a30a42a38c2eab7f1a5cadf8690a9ff14eca7f55d386a2574608d86acab9f34841508c9aab9b18ac32e82acab972f4c2a38bceab7b0c74ade55c9ab8a1a5299cc0492671571e5ec8c010a8a2fc2ae2c0c1018619baae1d56524e95706601858117f956fe24a84d2ab7b0c7c01555bb9b5a149471155b985e60922675c58b19d556de3288c94ab6b279c2c089d4ab6713942c89274ab631aac1a65519aa323112675c59119d556be2c58591152554e62989538ab5b160454c55ab8d6256aa089c113022a1ab2ad5c31f069956a618c8317183102e610580b8ab4f18e438a55a5ab4e14ccad255a79522150465a55a58a6e29eaad1c4f1089956668a2926aab2f566429b95968a9b568c2a4854d1469568e5e785551471568629f85431469567e29a853f179d567629a853f195d566e1e3954eab332a3c2a08cb2ab2f14cc53c4da19fca36842058fe0ab2b0d54ac9c357145951861159460ab230d64611558f84562ed276fcedf0a1d563611582291681562e1d583f8ab130a5c97c8290aaff0f2cabf558789ca1be29fbc64527ed56161158c0aa81b200ca06524ba496431aa97d52f106d560e115831725e556069519052aaff0f1c653557d87960f1c64f556b8bc21914ab5557b8996130c06b55798246143aabbc67d25f555d61e78512a64f4c9c294469d8d3a15c2ab9d0a7066e3eeaab8c63f0c62301aab7c5e325e555b61e38c2eaad718fc3ff8837287e209440b8681056a1862848c2cf212155a6076867905aa4beaab3c63f0c622fb2ab2c7db1079558e18b87c2a92708aca49556187960f1c652554b89ca552aaaec3cb2ab9552eaa58570a56f4adc411555fa3fa140aaaec3c71941556e1ab8aa0a09b13942c8904d0ef5556640290528d7f177c35f555786ae310aa62c2292989555618b881eaaa71ecc4045551896240ea602c63118094fae9f58618aa9f1b248a4489391265032aa6c43f0af5552ea6b8528a757018c9d55549805213d2aa3c5032a8b508c2e155438bca17125f0c63117c155063f28800aa7f) (q (ReplayFast.packedGroup 6 0x4a524aac04f1d81253636692349283121423f848d23a524ee0eb808f01fe4b5247bc05526e5238e93e824a909709f4106824687cb0cdc1f2484981ee16da3f0c09105d6035a10ec2b1055a087431243f3a25e0fcc42542c38cb21a42067c7e105862124742895106aa240445e87e105862124742895113e6014c06780bd00c6018402f899709b212cc4ac48bd80c20174007801b11c521263f0884900a60d641af88bc91d3196431348bd80c20174007801b1d0a23a449a88bd24fe2534471c30d046e0a3a45ec0cb003216044a081a926092126161889b00be017400c800f10910b0e02988bd0fc2226c16192250ab63c04a398eaf11ee238c4aa86e30586014c757893a92b30fac7f78337222524ee00e800f07b20f1c2c6806300c2017c02e8da1127614942d091051c1a41f4991839b22ad2556780893509be0d5418b88ef0c0625644c986cd1f2d224e2598637112524ee031805f00ba3684292919691ef51cc7808581136223dc742893a91ef260c06780cd00c60074007835511ee180c4dd83d90cd60fac259925712fe465a4a2c55b244921262af884891c73a143f048c58fa21eba44dc7e100a63a1444288e306ae22b416192250b02231444d48e380a6254416192250b022504462c8c50ac11fd6072806c8fc31fd43f088e306c2014c297806100be01744a2834b12aa22c41cc818a92ab0dd402986b70a5e162c36d88670ffa159c02f805d1f86062a4a2c35900be01744b388850316078c2d387f910823f4a471c7f50fc222f41ac80530a5e018c030805f00ba25144aa835112f21aac892899b11c615e47d189d50336411c6db840b1a8d25161ac835f0b16251444288e9030a25cc4a6927f126925ce06680cb061a3e924a2c58b0a5e40aa3fac9450fea055c7e649458fea055c4db48df86ae25423fac7e1117a014c030805f0fea262c16189fb128a25441a5835106ea1aac36d897310c244943c785792052237c0cd89cc928b27ec091852f00ba3ac44e189bf0a16265c4a2879b08160ffc70a49c393f625147a2498b93161f843fa80530032003c4ee855b027d1fd64c587e10a5e014c030805f00ba062c0f189c313f627742d387f523f21b6c1ba894526a9270e02f805d03161f8402982c30ab6162c4f389c30b16078c031805f00ba238c0978f950fb21d0c0dc81bf13c235ec2928d8693c3018c02f80db005e27841f58efe93c3018c03085251e9a098419b84a89317389c02947e180a6017c02e87e1031e262c4f08e27915a389c16149e18a7a36324c5c05f00ba063c03180610a7636344588e272386262c89347e19f42278445e80530fc214ec29e89fb012e22c23f0cfa113c222f4029806100be3ef43f09127200a46ac19b88b112aa0d4489288e30d563fcc4bc9057033627527dec8c51f45278600c800f027e23147d182c30196014c00c8fc5139a237c94089e11f7a147c82b819b12e53ef602f8fbd200946ae29e816320093f16029853b00c2449c031898b23853ef629c8996936f00640078136918b13ac4db48bda3563ef445e8fc5118a47ec1af91caa3f727544cd84e52b8649e28e5c0530d6e1ad4815d16706ea21742ef91cb20561e6a8e5c06100ba23bca0c8297061a264a8d5c0530a7623128b3c06100be0d2a497c22b20a522f6462805322ce1a8c4db86b31fa620fc3f38359128224bc94b88bca2cf14ec0294fc580a623147e286b30b020d647de8940910b0d641b08884a0530c641b74ff5a8be06e27f9c05f00ba063c0c881a30af13f4e93c835912693f3e26f85269317174c8fd48c59fe6262c7e788c50d6625448b389bf00a63fd426f8fd31f2a1f3c3ed83370a553fd67f9898b1f9e459c03180610abe44527f9cfcf07d6265a462c05313163f3c4fd89dd137e459c03180611fe6449c8e18ff510c223143e8938911593fd62e986d69fe7262c7e7855e9fa704bc46f48c580be017443088670fa223127e7c2c30d5e3f167d18fbd8d4626da7dbc40523553e8e029858b2b69389e2c588b093cf162c4cd49dd8b1627ea4c5c9dd00a6262c4fd899707d627862c590290b16018c030805f00ba3ac47f98e21222e2544130834b06c60dd43c286db12e64b3c960886125624b143c7870493bb014c35786b3132e25441f58eb10d5e1a8c2c089cd136f44942bc498b80a6018c030805f05861ac44b383570b16266c45883eb0a72156c88a83371fe1259e2c58954928b018402f88fd866a0ccc7e248a1a46245aa438c12f0a09212609f818e813f1bf404f405380a621244a245238d521a841a8405380c2017c1a5837500ba148c9db88fd052e014c4db89e11d0a0c344f3887113b9148e4b386cd10922514030805f06960dd42ef8053136e278418c8e8513ce262c29f945110ba20fc291883090e3033c06680630ce21924a0c866d0a3a147c8e546f98d9a0c6437c4849936e0d644f04053936e27844508e27136e2784030805f00a60d644a2834b07160dd44f385d1109214bc71389b713c2174c4104053936e27841ac806300be01746d181571c4e21c40308053128a0d2c7d1818b1dfe0e2c1cd89e71fa63fcc07282d1277616542cb92909f47018402f89450696055c4248063030a3e8c031805f00ba368c07189451c4e4edc43880530716279c7f981c90b2a07c43a48745260e4c2c3da9367258a0b447db8fcf20c6) (ReplayFast.packedGroup 6 0x3dd2789c56d1b113c462b6817114193bde16681e3073e0404346831304a24b42777d21701ba02142cd8d7d1e2e015478e81c9091207bc3a287b51dde449c78982dd05b23c3c3ad8f1085c7078c2d88fd31f9a3d9c90b81e313e6401417181b3036e166c2838ef71e2e3c748938eef8a4a3bba893c05f03c225e40a78387003e004c013957b07ad3bde0db89bf1dee3d660e481c51e0d3bde4df9217036e3bcc77b8f0709123bfa77bc02f242e06dc06e8ef69de726fc017921701ba3bcc77bc15f03e21d24983806903be06ac2bb8467075a0e5c9dc8ef69df33e342928f7c9def3bdc2928f5904d23d0a77bcf5f04d23d22779c1df00aa06ac2bb8467075a3fcc1cb93b91df23bcc13492cd13f60b5477b86231e153f4e7e68f67242e078c4f99005036606dc6c38d7d137e3e8e6bd85251b1d3d9e0f1902e9e97086c9084efba6c60bea171c1e3205e0b8a6c1d2d3057d0b8e7e681e3073e04047e981b7036603744f98095010a166c8028fa3242e0b8c6be8e8f1e2e01540178411038e3c7c0f8868d0e921d1478e9307091201a43da8251059a0c4a171c1e30b62078c06e89f3200a26fc7e68fd3242e06cc0db8fa3073e02142cd850705c63bec0d481ad01a207042bb81f108ce0eb43a48745208e0f5c983868d061a00540168d8304923d2c7b3805b07ce1ed27b3cd871efa09e40344efb82020374042859b0026009c08283d70992119c03d80d103820c4c0f882510e921d1498392d31df6361c01792d09df7016c77d83e70f6a0b6415f8ef69df73d942928efa9e970b7416c8f4a85c70b8caf982ad002a009401481ad0aee111c1eb4d839b063d842088f66a15f09a40344fd383c63f4c817c50b0b6140ae1ba93c49fa73f340db81b313e6078c802902b0a1e14bc2ab902f09923f4c8578fa3146a08ac2c150af9f4629da817c1b7036640ba823c0bf01a61352817cfa314da028451a502b83c6141c2d850058ab2064a7f9c49129e53f7e2058efe9fa73e8c53c4fcd83c616ca7e2c1a9163f004c58f4fc386360dba7d1c1711f4626fc6be4fbd82d63e8a7d6c397051d3e8e0f18ef11fbd3dae02793d50ef13ac61a1839e93e7078c4f980fb0b653abe16a929326d1389e7258e4507c239220acc10702b12c7e01383d6960f00a40138b0682b307140ac81b7006e42bc0f84b0786420eba576c1c52726051a4fdc089059e0ad494a49f383c6477c4f3c5590b612786167830093bb0ccc7d649d581f602024e6c0132635270e10a82eb048d26fe08b95ea9377054c0a880bf091d26de24684810b49265e087815092ff0bcc126497983c2054a376d4350aed139e27386ec91a711ec25e4779809e08da399c1290a09160e2f9863721f50ec6323940d219905de7b5833312e5027e1cf809f1089014e0bb8abb0d8e2bb418c83b116420c340298b230c0651ec3488adf0c860d5c50794f115f62c341f584df0bca13e62c185d480a70c3411088d700a60d641b08adf141e26c427c8acd0c7e1de434b87330d211de611085df15f61714403853f108a514227cc30d13621b1c1ba838711a6177c57d84f9107e50e227cc31910061de441885c70656137427c83bf0246144c58648d3861a235c02986970d22125432180d70db21334566886115f62c1c31f88030bca0f142e54733873e582c122897887630ec457645dd8d8e424a1d8c221159a18ec8298179900e4e620bbcabb0bba2c8c0bb8179164217cc1d882f7164218dc3638733104a19243404733a7222c821d8cabb0bba2c8c0bb817916421ccca42828f02f217741d8837515da2c8c59085f315f614fc35d93ed104220fc58f86430f1e189c14d93de8e672c8c2f9863711aa234c11d86491ed6175c409881110ca209ca0593d929d21a040ea82d3045625620bcc30d0bba2c8c46b805306b20d8456f8a0f136e26c40bc828f00ee0ec41ba838715da035c28b8b1f0ca218c49f582a115990ec61a5922b073d05e618689b10bbe235c029823b048a090c14283b1163e05e41ba83430a2e035c0fd8191242214bc31386431041145e9fc865b0c4905e61cf81fb01ae1d6c32d862682ef2aec2ee8b2311ae014c35386a90d420d641b08adf141e05dc3998351069a052c1c38aed0632145c590830d051e01dc0c0817915f6035c288853f27f22b349898b0d249611d4aae45178d521a841a683750be61b1c9ec941910c2218c41888110a2e43fa399cabb0bba2c8c2f1823b15f625fc35d884510261bd61f585d88763178c32885d7101e200c866822b159905de35086a90d4e2c8c46b8053077e0ec44cb8b21061a1bd412185bd0e6609141a7839f029205fc0bb850f0056543c56682ad00923ae2399c9b7050a0c341c3838906861ccc0fd80d727f2196c3ad86288e67062c0c8804d0e651bd61868351051e06040bc80430a1e1bd24cbc6a10d5217cc4cb49b7861a1a5c34882910532125417980fb01ae26c60fa899b87120e7a4cbc6370c92170c40091f9101a4f642eb837504760d324c5c81310c925fe29f8afa902b40bc35d45dd92fe2c8418686030d2e17743628299093e2054297806515f61ecc2f283eb085525fe31b86c7106a19242f08637100e204c37e85c321fe19fc1ff8afa8bbb0c3430194b50d2208ec32185dd07d62bea4bcc34b073e48ac14b4973a7b24bd482949678ffe203a4acc0ed08fe))) (q (ReplayFast.packedGroup 6 0x58962e88e5aab87589402d8e4b01da09a4019806d0e024b04ae18e4705a2081c2e982411cba0cb424c8e591ca642340e981cf1c7e3fb472055c3ac4a392c0768269006601b438486f708f258f472e84991cb2394c04585250a3638fc72b817f24ce26fc1a18e411c9a0734ae1563d9c9609a407682d527a619e486182ff056a3922b1dc1551c7d58e606195b4ac6f083413e8248ac6b122472c56338906060c72e920b8ba6391c14292e51cae147c71f89cd83b205f44e6814e830758cca4a8e3f03b203dc0be814f137e054c48e80131c820cb417482f505de0bcc90592bf1c9639347248e471caa0944076820b030558ce0698e590a36149472b8e3f0312053c0099228ac63039c036562f8b9a3972b16ce590a4a38fab15c39b1c991306076867d098158a628d8e58ac4f174472356258816101c1ff8d672c47395c3988e4eac430bbc24c8623089a00a415752498c464922737ce6f00f9496e140925b00f9587e0b092b0ac3b02240458e491ca6124481b4ff388ce3fcab0dc1d51cb158661fa8e52a6474c8c71f5617854a58563ad8e48a7a7392c9e996138b9a396a9e9c2d501da094420585d31c8e19e413f8e4500664f4c03656118ba6391ab07c2551c893ec633c8fb083db120407382730cf207b4038560d8282143aaffc10d01ad38ae187869701f60a62709ce2b1c26102c8d34e2b87fe101471555f18c7e18f45f353018c7a28da7d8c0ed2601399eaf8824c9cc7398c15d82b51ccd398e73182b71f6157c63348298abd750145484acbabd6049c0958acaabd728e40978a009f0357ac7c0845d1ca957ae22f84571ca5570e16988f68f93039c3e488d2ab77182c34755b5805248baad8c47d0b46101c26055af891a1ed23e3c45711a618543e387b7087156b6026813e91a7115c46955a7944604bc4ff550d808601f281cc48d10ad37ae16d903891fb23f485482791b9523f6136826f1bd5026e47e809a9d1707dc2d848c984562ec212cc8c904b23a2ca8688c904b23a2c6e74259919209ac13882591bb9543612f8dcaa9e757c432e869098eb1b1c3668c749f7b18f43ff4ef18c7a2f326cbcef11f7a365aa74c40b07fe385aa42c01500520f62a2fc5570d8950e61ce8fdaa86b0e742d9540d83fe0e7a9fbc6cd0d9225b2746c5350a7626e24b8c4df0a6a13fa46dc8db12e23a324b2c6cb0d9a25926f6c5e31bd94fb615d82b71e7946860508464a2b319b4314500d8bbe10448ac4e93a3423c32744ce89201a06d47914e8b84ca09dc138909c9ae306d474547259d261c926b7cd6f27da35b415a8d70a7db0adc15d8dcea7d739142df8e4ea7ab177c36253c58176138a6f6c00b0bbe17946fe89989b9b024c048862a93db142c1ec4971924a27b415089709adf35bc6e682c11bd94eee01480270641185e31986c909ca10ccaaa881b0c2d4ee62788576a76f14bc91252a7a1864a9c31353938b4207240f8537389324f0a9a4d34910654d8e526812f14054d562208624a64f126c7ea44a38c7a119425185caa5eb0d7c5a552d5865250f2966d2a30b854a560298b24a52704bc58052918c62553a93fcb23025e33e293cc12b1625499e0a69255804a093a925c6610d2148d6ad795ad15413abe0768eaea4570c648fdc2a106e1424e36383792125474e4bf93710d21472e0eb938aa357089c8665127822600aa87cc34d06a20784ae9814ea1af0dd41b650af9d7e4f2283cc01527a940be02280b0a03f17ac9fb48c9a03e23246ed501fa03e097412b90baa03f42a413490f8a02b015402b805b1b453f4e0f982691df53f364d8838b13920e7c0fd87629f47161436b4f75a64e1dea7b3c4df0db6162c29893269eb301342864f39a49e3c9626f92668223044408a85789e2f178432492549e2713242374f11836e06c473a4f0f8d4656c277bc52f0bbe1ae43628b7a9de7036c0364eef8dc6199a748c2ef055d38a624983fa9b3f580c3714d95878a45aa6bec6030d8927ce2d780ff0b6121ce43981b503623a42439ce7d036e4052392c7251ca11bee37d8e46902b0a0475847ef81f647fc011801701ae01f41c395fe8e8f3c540d98f2c8e4b3cbc0d98f168df73c3c0d98f248c03391c2ffc5d31ca117b679c8e5b03663c7a171c5e305c50f9e0db81b5203d0b8e1718b710bea2e82171c2e30bf6333a171c5ff0bd9086e115892a83e700cc85741ef84ee01c20b4c025242105660128136806f078c81780368263055c0a740a584360ab201bc1ef02d603744f982e303de00dc27b859b02b205a41f381e3200a07cc50a87490e8e1c9497e813121ae0294082845506be27fc2d992170c02053c0f08e29208d180606e81f30e8a1fbc43980851b5636546d181c909121ed40d6856b0b3228140d4837b03be367a1f3c1e307cd05a62cd80dd03de00dc0f189f3200a0b8c0b481f30e924c1c034835f142a0f9e2ab85b083df3f344f982e303c640140f783e702e2281a1f3c1e30b62363c28392171b0e14946bd89bf1afa4c1483c8f1315f107be0f189f3200a0b8c2cd8eef137e16c429785570a0e18047ac8fa30c0203740f787490e8a4c1c208802f00b626fc90b80dd010a0f9c77987b50df63bdc77c46fb9dee3c22300c9bf242e127c1df8d871dfe00bc0e2815f0df6285430088149ddf485c0f189f3200a0b8c77783eb1b0e4c147bd92091e22) (q (ReplayFast.packedGroup 6 0x147c71f931b002a56e4b1742fd85fa09440c18e5b01ee09bc3c48e4485fb10dc0c18e5b1bda03dc32781d902fa4e7c72782fd1c960a04172938525ca20ec24b8e5708e23e0477b42fd81ee060c72d8ded086e193c6a48e5d02fa4e7c2478e4d0cee0dfc17e89cc86ff396c72e867705a60bdc72784790926125c72c8e550d26394c2388f8103aa105404589a727f90bf621b827d1c8a123c72682d303b2060c72d8ded01ee017406b87e1048a39241bf82b50412390417e872b054535261799326939b2734327ce59086e123c7268e3f03a240b472e82e10daa35243278785066a1e641c14d499c7e4b9428e8e568eb33524906464f886e123c72681831cb60a0472583350c9e395c0b382a6886f59d421b8e57245a1d64728522dac46391a21bce470306396c21b85878ba2394221bd675093610dc0c18e5b1bda03dc2c38e3f02fa3f5497c82e90521161eb3a80f7245a161c961522d9c8e59d49168e49093610dc12881831cb637b40ab96251c964db41748e4103ae587a96dd2db1ca159e672a9677a42e39429cfc043273d59d60c18e5b1c8e173c72e44379c8e10dc72e81832cc7173c72d44379c8e03dc21b8e4b25ca395cb118e51245a3924040962584160b440c18e5b04be055c0be8e3f066e09043aa878b054d588e0c19624886f03dc21b8189010110de72384370736588a21bc1831cae396c362839b1c9a0ccc13186b916a5060e21b8182ac4727341a5443781ee10dc72382852c1f594c6a4c01700f910de07b84371cba069400b92c3245205f472b96231c7d10deb0784371c9a0a3472583331a9238fc32796231cad352607b92211c8a583c12884371c9a26d49858771051a392c9b48e55092607640be8d48ac47147472c560f886e393411d80f725ca5434040807d1cae393c0be80172c1e38fc1a58339168e104c8ff8e54a7d74cc4722448f81ee4fac03e827d050a391472d848f1ca216fe2df96292c4558d672c851b1cad4fae02080431c8a393cb3180152bb9123e17896372b164faa21bc437091d1e7691783ab1c9d193e0e882d30f3a359c0728e6902c609cc72392dd0f421bdc1c183010da619c43ad8e4901121bac23c864f1cba0bcc336479d83a203dc0c4873125f24b0c0408e591c9e391400b96750f3a58d2b3ac251261603bc7239663850a16fc72d563585a60e0c36a9347834a3972916c49b01ee02441778fd51c7e40b472c520ba40e3912816c51d1cae1d669148587802e0692247c48f030739449058e5d2c6a060a247c05d01ee22ec72492211c8a161c1468e4b05ae081c128823b03b6123c120875125da0a949a38e5d0c2a58622c3c05d01ee076c11d807d0022005c06b82f51cba48bc3004437886e391c142902c886f125c72984931caa11e402e80f703b64d1c72e84371c96210c0cb828d2c1e598a21bc2df01ee4884722820704760164729808b1cb2395412d80ed0cf259d47279051091e09043a8875926161edc3e692e3086e161c91656759c8a081c11d80f723be05f42478e3f04824a644d4534785ea069424d802301ad123e19680f71c8e0cdc71f934702fa123a9fec67927f959ce15a8269166559c60e281c72cdf38fcb35c3431c99574608c95d090af040472a964d01b203e46b380fd1c8659ac723808901860304a4a8e512c720924127825110ae0b64726966d867a0d14a9f566b838a0b5c734566982ae057c0a68e3eac771494b1d566783a6073c0e48e3f1c82390c1bf95c31acd487e23f921eaccb18441575663a5ca393c23890511cae59862098b66ac1f0104b07565f84a2488403e8e45002e594c12a8e46aca740b4917561f80ba03e406b535d865a0d0cb0f8e3ea4930fac72c851b1cae05fc72181c925825914196815700aa03649248e4d0686391c13080710e161f349ae87b5001209029aec0d9018602fc05e8d2b05a24e3416f8e550b42215425d86390ffe20942e88680a4930724b22814902ae015406c80bf2cc2594c3da8e4b05ba0b840808e471cba395492485a11ca607c4b2e87492cbe4d72b30c0872cad597e128826d1c8a4d2e027934aacbb040472a80fd1c86036472790511292105c38587cd0976596e2d08e58acb338a47285653838e0b4c3da5249868639341798341069259140a4814b00be0cb4049849901ae0364b298e5702fe390cb2c92491c9159660e3808905b21c743cf92ff2caf06a4720565581120b64971565381b21264049806505e6055c297819301fa392c1698273075e1c1c384878b0dee0a9c1808e5b0ce24cdc335908f2c9f18447135645ac9e38a4b22564983025922b28c489090a592a9c6c2d105ae392c9c68e48ac9305f4b2696491ca9593e72a964d88fa11ecb25d6191ca159260c9814b00be11e43f79645ac6a39421d7c06103e601a4722802d041a00d401583af1c9d58fe1f596452c7e392ab23c3431c8d591624f842f032e11c482880f9051a488403e8b671c8a005412a92711c8d58fe23d80eb00b6022cb218e5903921684292851b0f6a1c7471f8e570f8a1fc40c088552c7e26fc33886790182030c7208e5d0cda15b43698598ac870b3416782d11c92391c10a8285049158ce168847d00b603b406184991cb2394c04596331c8607242d087b50e8a1f14b1f83ff1c9e477cb20c15703e158fe23e84bb20a2149428d91df1c7e060472b5633ac66) (ReplayFast.packedGroup 6 0x2cc723833905ba070419792e11c86038c734432f8166391c397929904c202cc723833900de396c0e080d1202e03bc0728e4502b70cbc725406f8166391c13284bd01c6390c0ec81d703b638fc7208e4d067240b4970815b24720014383806e8ebf1a2c26c44bd8166391c25e85868e574c6c72644bda05a12f238dc1db03c2390c0af8e3e897b0fd47298e592c8a12f49af92171c9d12f604580b31c8e1c0498392cf210639340f081df1c7e4f8c72042a3890a5862059c0b30546390c0c181d90e36359a17ec41b08221d7a151c0b30546078c17e8d670502058471f81e1073d0bf60b880b38546070491f92cf097a392c14182811cb6359c0598055217a393472c8707260e1d2c17e8e4301c607c496e86930b3638fc72a81dd1c82021c9b7868b1cba1cac24692e2a6df034c05f84d885fb076417e92e0897b12f47eac0e901ca0a9e72181831acd02ce15382a303c238fc0598e5d1faa3efa25ec4bd0ee24c1c85e8d6727264dbc728539383060bdc98d839ea6df0a9c06980d12b6a093a25ec2a7054612f49c98e450e3e3924167936ea727083413f8fbf1cb6483472e531b83c258b291fc2a7054612f4380876d217a359c0c1828104fa390c7258e450e3e392416782b5247d483616a920ca17b0a8c85e8e5b050609fc7258e45245b03940f950bd854612f485e8e4b04f63914019806ea17b034c07283e903de393c2088e6fa42a3942153c2a31cde359c153827b04fe392c72d80e5217a1c041f481ef1c9e10842089678a17b0a8c153827b065a4b3c970899a854f39bc6b382a3065a12f47228033245a392c1418e5b00de1c0496790bd054d01be034806f01ce106c2088e550ebf59dc72742a79cde0a8c722922d1c960a0c72d8d6700660cb425e81c1259e4b8472180e325ba4b4471f870702961d2c3c581f1054e0d8c2cd875ea5c307640eb8e3f25623902916ce6f1ace00cc19684bd01ca01a438092cf217a409472650bd83b607840ef8e43263638fa812c0e505a63f4c15a96149cdf0a8c0c182811335360e1fd8e508ebf1adc2b38e5685470a8c3af8d671cde052c05f80808ebf0a8c0ec8e4302e21d7c15181d91c86038c02a8e5903c2393425e81c1017e034403487070e124c1c3a5878b0dee360c12389c3041a392472292e12caa392c246847f062639743458e549b070a8c0ec8e431cb212f40e0832d02960d8c0f8858b118657823afc0d100663914106824885470a8c91642bd82c6359a151c0bf002a01f471f8d670546409471f42a382c648b472181db1c9a075c8198e41097a34ac102820d042a39147248369156206fc3a186d1057a0a8c6c1875ea04b409472e8fd5245940966b3815f01c607041c19393204a000400180330ee6391416a82db1c96418c724502582be12f49c980e3038240940348007217940968168055097a0704071939309524b2c72082e103be3932737c0bf01a239ba25ec4bd04a202fc0689024897b03446b3939f1cb6423c25e539f84f2359a916c0d1049140b60b88e4303b21c6e0b18e3e870b38fc0ec81711c850e0e24584872c9502ce12880b303b6077c7218e411cb21c6c043815f1176359a059c2510382393417080b303060a141408e431cb6392c33b80e9066a0c043b687990706042e36a8e58816739341288d670216021c0008007016639040eb8e4302be01a438092cf057d042e6b381631ace3934170902d1c86075c7208e59091a0e140198e4504f6042c0728e4a870b396436a848d03ae40cc72082e104a2015c0e092cb01ca392c19a82bf0e5e1e841c28e49042a57ba816c1e325ba396c4d4c283073d1c6e0ef8e411cb2021c45d8d670e561c6c816922c9177123414282811cb6392c16a867701d24efc4d4471b9cb212340ef8e412066070406980d11ace038c39585250e363942395c2d511761caa9c9c32d01a2093296ed2dd1cba39642929327a0e2394298dc58f1c814b766b388bb04f2393419a8e4d1cb21b5407181c125ba499e3d08382a45b0834722520d8cee0c02085c10b010e070419a87729177034c05f80d10196359c05a82db05c20b547248e4d1c96085445d81e103be390c71f8e4102be418c722803304e212a4196824e8e37021c38d80350f3940e607388f6a05b076c72190391cb13f5601481a5091d3bde16788571c9535260f08154939b37b41668101270a20ec24a962f1ca1269e14092708cf742b425ec26d1c89116607e8fd486cf58bc069847d00661084b18870b0f9a1c049d680e705ca12647298e590a3614942908e571c7e19ec25e885508b2390c0bf83668cf7034c01984212c621c1c3a58701275a0b9433d836702fe1a4c72143679a56053c93389bf020a0d0c72089af1c9a0d9c901469381ce27321fec25105e6127c142828304fe359c72583fd1c8a00cc3498e51081658c43808707261a1d2c4d380d32b86390c72c89cd82e24e4a4d3ce4b05e619ac30896168d2700cc24f849b242a1a4c7278611082e58c4380930d0f4a0a9472493371ca63e0423d83a5087119e633a86790e57396c1418e4a8d270bcc24d866a8c9f0a14b0945bf8ba6397228fc0150491081e19a820704aa0b7412084378eaa4c2c91c92e3000e051a1bfc281073d0bf619a8e3e830710dc1bf82fd1ca2060c72d827d0b7e3912247d4951ca10dfe0c18e5b25ca395c17e8e51086e)))) (q (q (ReplayFast.packedGroup 6 0xaba21ec027022e046408d8169003e006403780d702b6391c90f80d90172393402c8e41010e02d408286130d5a39640e7871d0e424b243dc843d1ca626be30f92548c271b741a38394887b34ac1d3856d087910ee1308d6682d3056c72389cd02d2392423c8059022e390404380b50c26394424b849b1cb2394c72e81cf0ada185439087b90875184e0ad8e47139a05a4724847900b2045c7208087016a041469585d31cba126472c8e53039e15b41d3871d0e424b243dc843d935e10f41b585210c26480a4e6c15b1d22397472380b313a505a608b8e4102d21b9e0e78e5882d311e40ad8e4700b2045c7208087016a1c843dc81691cba1b9c24b85fe8dcf045c720815b1c8e00941578e5308f2021c05a80590e421ee4308843b0ada396221dc479004e004c21e843b074a11541eb8e4e82d311e4012849b0932394472c8e530ada0e9c0b440b982b6391c02c81171c82021c05a8105004a07343738e91247e4b2405c8479093612643908e511cb2394c3dc856d135e0e9c1b489cd08794ab6037825f04ca392cb0f8d6681731b9c74881171c82021c05a81cd02b6391c02c80270236487c39087b9247e4b2408280251cb202e4729856d135e0da472482af24cf184421e83a722a902e672080b924ab15e422940b980b2184431180b91c9148fe01386e7022e39040e68087016a056c72380591d221c7490fce59091245560d28e509d23006400f806f01b202cc06b84951ca9274e72a84930bfd273630882af1c911b9e72e815b1c8e009c2e983f91ca1056e4e68e5124aa0d0c7268349022e390408d8019003e01bc0ad80d90166035c72a8491092a394c2bf8e5d1cb21b9c2b686d5271d056e4e68e5100b6045c7209255068639340e6811902360d24356832d010e02d40ad8e5d13a6395423e93290f42009497f8e490c423a424e9c1171c82495419683431c9a2734728815b1cba006400f806f2c16125406b81011d61056e02d81cd010e02d4012848b26521e8497f815a939b045c7209255068639340e6811b06920cb404380b5004e06941fa922f1cba394c23c84931caa39642bf86e7016615b436a89d324ce4ca20b4d665087902d601282cd02d2093c8aa8e5d016a39440b482cd004a09244e68e4b05a639341a1962c939b01bc8568281050639146b38e5b0e52273472a5155816a39440b482cd004a0b5472582490506584a4d3c033016f058c25440b582d202dc05a82cd020a009490f832d247e39341a18e3f255a397416d82d51c92392c8318e450492269c1288d6702c600cc8aa8146a55b009c0d2523f804e0b849a3521f82d20b3492a41699c8e0b7472682d702d2392285ec2df1cba01bc24a938ca1071b7431086aca0671b7c3508624a05b4cdc72449d780520fe23fac06f02a91fc602b80592c8e38fa3e2c4810916121c72a8e511ca6024c41d42fd9c86036472580650206057c0e2832d05e601bc139872b028e48e4383807103e60bf4722872fa11e396a395c105035240ca394c25100de0a0c72d8ded0e520c2c9c2472989360d9c728471b84ba1fd233dc283218516660c18e431cae168c24f85b507ea127c24d8e53245e0eac727847120a2104c65044bb893601bc174961f002237b44218e5a870b37b472d432f85d24c5a153c48b00b60b6c04482a703aa077472642a7881602cc245805b05b602243da87010ba6391c8568e45006619ec03641dd81660e6c72181c925661a4a077c089056a4bea075c2f1073d02ce07380eb054d01be0378e5101a60fea037c0b31c8e174c72e806f1caa525471f81d91c8603ac23e81dd1c82021c0e080b31c8e01640f08e4d05ba1ed43e28e590b4203bc6b3840b0976115490f86710e3a1fc406980d10ba219b472d86d3128e1664306856b0ada094472988f713ae00d472740ef8166391c02c806f1caa525471f81d91c8603ac23e81dd1c82021c0e081e11c9a0b74971930b2c6a0604077832d137503be0598e47017e4be40408e4504a203ba151c017258501be0378e5b0166391c06985d11b05056e1568e4880df01bc6b381831c8602cc72382a31c960b44074815a854702fc068828d26ad056e0378d670e9e39140c18e430166391c0ad81611c7e07840ee832f1c9a390472c930b010e5944841415b8166391c72c96510546021c0038e4103ba077c71f8e4d02b60ce495680b31c8e01bc6b3874f27d50a8e0378d670e9e39140598e4700b2070438e932924724a6419782a31c7d0cbe0598e4703c239341999330854701bc6b3874f1c8a02cc72380590382056c81981df040e39320adc0b31c8e0704394406f8166391c1978e4d03c2077c38d8e3f1c8201bc91c93e280df01bc72d832f1c9a396438d81df03b6390c07183851ca20a8c72080870166391c02c81c10e0e4d9c722815b0e3912f68168e5282b702cc72380d105a2056a1c2c72b065f01bc72d80b31c8e070406980bf05ba0cbc71f81dd03b2390472c8e43010e038c1c2872f1c961a3425e874503e2166c26c44bd8166391c02c81c1097940b61d981a48e5f0e141978e3f03b2390c07181dd1c82021c72c806f1cb602cc72381c101a602fc12e872f03e2166c26c80b31c8e0b7402c81c10ce21a1c4298e5d2b5e1db2397c32f1c7e076472180e303ba39040438e590166391c16e805903821d1425ed6510f690e161c2832fa05a) (q (ReplayFast.packedGroup 6 0x1060b9964305ee060c72180b3016a01bc0208e510702055c0f88e590e8a0fd40aa8e53211a1fc41cf4041816a01bc02084071cc2395a020c04102e7060cb2d8e428083060c721963f1ca602d40b98e4f00ba010c76082052c86127c0378365261605540a7832d030201049758e4686cb02cc05a806f0e9204c40f84173816a01bc73081831c8658fc729847d00b6590c0598e570b4605cc1b281f11c8e1d343a2825b0ba61bdc3da83011cba0224338902c86cb060c7218e570b4658fc72983ff093e01060c182850126017405a836504ce39141069221008200ac060807f0772212c1dd818c86cb16dc5b64215842a0604b1642158c9e020403f80c10a3d042e7288e470216391410a85be82170b4402d80b308f2030c05a806f0ba6397424c8e531cb2022c1f5836526521ed42e892990e02396cb1d832d021648846b343658392074c721843d1c7d085616882f70932394c72c83eb011602cc23c80d500de58cc6b380332b8623dc0e48e4281df0bdc72c820500b602cc23c80b500de34ac11d820d042a391472482cf056a19e407790910cfa58ec29085250b2638fc1b2966a8cf3035403786752ccd0fde725867d1faa126c24b8e5d1ca60fdc10682151c8a3924135903c87ef125c729808b1cb2126c72e8fd5016a093c12482510cea0fdc6b381831c8622ec40a8e3e87ef10841fb467583a60754b3743f780aa022c16a847927fa23dc828802d075648da1c2d0ad1c8a00cc1c2849b092e397472983f71cb6108413886750f921886ac58e4e870b138c03786130c420e12309c06f09c64e122ffd0ad1c890d16725827302e259c41968fd5016a01bc048902b1c9a0d0c1a2833d1c7e0ebc38092cf0e56051a28dc701259e4ac419744e381fa390c0b890ad1c8a00cc07e8e430202395406c84e326e20944141872900d2396c72e870b084219e43e688551cb1138e8568e45006603f472181011caa015406c967109c609b472d806905064c1c861964d1c92595442b966e89c7040472a80fd1c8642b472280d904e2108403887070e961a4c72c42fd842a484472642b989c6392c72d8687092a127c28d80c1208603ec7218d6705fa391c15c8e490bfe0b440b88fd5065a07ac90545ff9c96390c6b38e470bfe38fc05a87f48573138c725849f1cb6146c8218e4301f6359c24a868705fa391c2ff8e3f016a01bc9ca84e31c960b441398fd50c86127c69592c510b24c2c3b882fb05723a0a2ffc33710710bf672582731c8605c40608fd5211e19ac72286111c4e1c7c17e90252cdd146e7258687092a17fc72b86130a3619b2309cfd5059a0bd417782f31c9a3924723833304b64b1498592c10ee21c0417d82b51c8a1d3c6b3817500e2106420792db1c9d17fe343849509b213547258fd500de16b472c8e432ca207242ff8e4700b2096c309867b05ea0bbc7268e4906664624b2a467b8cf6035a309c05d00be4c8c6b345ff9c963f54037806105e6246c3f0827f0cd60944b2744e380de396c24a810105d2188472386870bfe135426c85ad1cb2390c0e484e31ace184c71f805f039e19ee8e785570c091886141891a89c7587c14684e28c2705840718261202e0e5c72645ff9cb61254343921b0a3748943024485a6b6393221ec0b500de146c0a7817f1cad0e0605a806f029d0abe98682f10702392430a82af1ca2423c72282a51c960fde14189d704910e0624383810cf6392a1c0c08b016a3f5438f83430fe238fc3da81cb065f22d472042af85e24c3430a82af054a0af68478e44855f1e94428856b1c960a0c96780b500de4dc4940839b1c824d7472142a980de018438486f71bda035c9c282f31c9639747ea82772419073e080832e834f58ac72140b98a4a394205ac0b91c7e02d424741698926395208dc2611c8d02d6013922f016a0cb405c8e3f004a035412783371c8d02d61fb8e59017238fc23c81d3092639540598105016a125c729808b0ee6055c061801325860af2085c10b00d9045e12e871b0217001412040b9804e042c72e91550172042c72e82e91c960bcc723825b05ea39341778e4920ee02e40858e5d05e6391c02c81171c820bd472682ef1c920da410582e91c963f540b480d5010e02d408280270ea24c2c97692bd25c60aa40d384830c22073a085c0b90216392c172811b1c8d073e2b584531ca5042e05c80d5004e10f408b8e410172046c72382f11c9a0bac724836902d23f5404380b5039e359c02a848b0e3a1e7c0858380839f02e408d8e4705e2060ca81411b81720354013811a82d3045c0adc6e71c81046e91785fe817302e4728816907ed02e605c8e5d02b6584205cc2af003e0064037816901ae036405c8e4d02b6391c02c81171c82021c08d8119016a009c0e784850c221ee47298613243e1ab431083951c920cb410592c50ea24c2c97687b725c60aa40cf92668c2701bc05c86131c991ee630f86130d5912160e781690172576c72641cf855e007c00c806f02d2035c06c80b91c9a056c7238059022e3904043811b023202d401386dd0d5a39640e789af1ca61214846856d0e421db43dc92670cd619c492f83011c950abe0b48027055e10f69178e50855f056c72385bf003e056c7238169255a396c05c8e4d087a3924157866d0cde1a2434386231c963954729825d1ace060cb1f8e42855f046408d80252106) (ReplayFast.packedGroup 6 0x9cc0c1421581de3954030806f0926035c01191fe830739640778e5500ae01046b380b500de060c208840f0572395c72e82150cea07240e98e431c7e05fc0a6421585aa120c0458fd50082359c02a80b500de4ca43d085251c7e58ec1a1832d0909060e241808b01de395403080571faa01046b381831cb60ae472e82d5042a23dc01982bc842b01046b380b500de19d40ea81d31c9a38fc157814d0e02055c038418380de37b406b84952c5d03be03080571faa0bdc0208d6700aa01bc0c18e5b1bda09dc33e80d708f20fdc72885cd1cba03bc24c824f1cb2394c33a808b0a4a38fc1a1894b1c99060e0c18e5100ae0bdc0208d6700de423c722803304d202cc38486f72c7a085412480ef123508560c18e5100ae0bdc8478e450082359c134803301661c2437b963d1cba3f541fe867101d6392410a871e81d70b3c075421580c2015c17b80411ace01bc3f083452b86390a0c1c0571faa01046b38055016a01bc8478e451cb200cc134847f030639744eb82d5049e0cb433a83f51ca6022c37582152595060e037849b0305015e02b8e4a82d3119c26a40b9808210ea059c40b2c61015e02b81691ca1015e02b8e5b01663954836921707ea11d2059c0411ace015c72d80b3051239140198251017211e424b849b1ca6397431081a7893e105c7c087c9074a58c432287010f4a10e205cc0411ace015c72d80b30512391401980b91c8e094403792151c9e105cb188701258226d472682e7030505a602b80b91c8e02cc18281691caa01046b38e5b051239140198251081658c472c87010e0e4b043a589b50d26069a10ac15703e3053c71f41ddacd2390a0e3c487082e0e949ee87c6816702e472380571cb6071c33886890d1a0c2472e8e5505be174c72880b300de1f140208d6700aa0fd47298e590116077472686d503aa1c843d186571bd61844af98e48838f015c3048e5a8307018c8a380d682d301bc15c8e5d0ba639442499147107502e602b8e5b05060b9405c93571ca902e602b8e5b0506430c724806f01723974172891b02d239440208d67054e396205cc2832289015e0208d6700de37b402b81831c8e018430990ad1c8a05a472885cd1cba073c05c416985ca01046b3838502d1060e6f6806f0b9e174472e8e5105d24eaa0b9d27d049102e61b38e5480af01046b3826504e217fc7234041817239440208e5b2c4e05cc72e80570306390c179897f218656e4b1b96711c920054722807d011202e4728805b0082396c06c80f901f6392c72a82cf056a09ac23e9576817305cc72e8057038e02e472396392b7102e60208e5b02e6397425d8e4b038e03ec72a867d05a2097c0f887cb0dee02e20f8c0411cb605cc72e84bb1c96071c07d8e550cfa3f5424d922f07560ecc7278e53082a234a0e3c1731cba126c0208e5b1bda017403780d70306390c0b98e5d05ea39340e382ef1c92022425d8e4b0082396c1798e4704be01641668fd500ae147c72a867d10a61db43da847b097905ce0208e5b0b9a39442e78e4700ae05cc0609639049105ce0208e5b00ae173472885cf2c1e391a075c2b505fd015e0208e5b00ae392c1408e4701d6397425d858681d7010472d80571c960a042e78e4680af010472d81f11cba37b402e80571caa03ec03781730926035c17b8183042a03ac72342158082598a0f8c0411cb637b402e80571caa03ec03781730926035c17a8e4d05e6391c1778e4904a202d43b7965682e7015c72a8e5101f6010472d8ded00ba01bc2e885cd1c8e3974179931680af09440c18e4300ae391c10a8e3f038a05840208e5b0cfa3f540c18e4302e607c43a686f713c2214c17e8e48842b0e040b981831c86015c723827d1c8a010472d867d1faa09440c08e57042a3944ad887cb0dee08ac18142158082396c72b841d093e060c7218e590b6a11fc0e48599131a2624103ceaf1cb9015e0208e5b0cfa094405a806f05a2015c71f817301721dd43e68e611cae107426081552c92053a05ccfd50601015e0208e5b0b0e060c72181c505a201640208e5b0cfa3f54128805726d611ecb0c405781165862020c1831c86010471f8057038a02e472a80b3040e094414682850516392c7238e4502c2590c19b93310eaa4c2c94c92390e961dc40a383b90602001c2559328840f02e472a80b30306390c0208e3f038a015c1038e4b2c86085472e83651ca206941fa80171ca601fc72c908d0b421d14b204365808258b210ac0b91caa12041038e4b2c8602cc0c18e43008238fc0e2805702c239642d083b90e9a1d1437b87b526d20224003825b1c922bb4723832d1385081e0c18e43278a02e472a80b3008238fc0e2805701f2081c72e8481244601f404081611c8a005c0c682151ca2594c723833705be10dc998421587be08543004207817239540c18e4300de12ec1b28e512c7e394a05cc0411c7e39641038e4b077602e2103c5df057239740208e3f0306390c07d81611cb212343a78e45038a015c02e806f1faa590c21e851f050a391c19b9331040e4c2c726961d25c5147e07d8758887b01042478e3e8777124c8c7884287733f540f8436589320ba4b0f4041816a01bc0a781811cae0104b148e50808302d403781550302395c0c18e4300ba0fd472c81c90082395424987ee8083394c24f80411c960a340cb80f91c9e11c4828965f2cc1))) (q (ReplayFast.packedGroup 6 0x1c0403883eb1b05001e0048e3f000a036406180411ace015472681d1000e392c08080fd1caa390c0af80671c8e0ce480b826503d6396c0358e4480cf001c02b8e4a800f01e40208d67000e09a412e810b1c8a08347234007800a03640208d6700aa002471f8e4d03a2001c971930b25a61ed43808079018601bc72780eb1c8e0ce480b811700da019c0598e6e81d701e40208d6701d600cc7228131841a0014060824e81d7002471f8e4d03a201046b38055000a036400392de80df01046b3803500dd001e03c8e4d001238fc00280bd0082359c05a8089011600040038e491ca603ac722820f12aa393c085806f0e024b3c0b182be8217001406080411ace094412e82471c8d01be00280d90082359c05a806f030601a482181dc81d739340208d67001238fc0b180411ace001c0048e3f03a2001406c833501d501e603c8e4c81d7051c95481f280f301e40438e41016a01bc0d4406d801238fc00280411ace02d4037904300d901e60048e3f03a201046b3832d00f21bac7254079800a03640208d6700aa002471f81d125c64b4c19680b500de03f4036ce430b1e595a035c06d0f6a1dcc3808003129201ac727840b1cdd01b600281011caa002471f80d90082359c04480071c92051c98492391c9e1c1c4a44009800a036406080bb0082359c05a806f02aa053c196815700da392c0048e4706860d241a08e4d05a609cc1d787070e121e2c37b8363060201e472285e90e5d01e60ab8041204a359a004c06d1c96002472880b500de05540a78157000a03640208d6704ba03ac72a840b00f101b60048e51016a01bc0aa814f02ae001406c80411ace040472a840b00da39341a18e4704c201e603892490e0101b600280091ca202d40378155029e055c19680d90082359c02b8e4705ba07ac72285d30ba2397472d86890512182202bc0050082138c6b34009816a01bc0a7964502ae001406180411ace002407792151c52040cb2e9618801302d4037814f000a010400490430325002605a806f029e001402080570012392a02bc041093e02d4037814f000a0bdc0fd8102801303f40c940058082359c05a806f00ae01e4728815b1caa0024002849b1cb239740e481d31c8638fc03680ef1cae107c2ce81ec80db002472c81d31c7e02d40378130800b01e472880411ace01b47238009000a38fc0e88e4d00de018c81b8e49038e1c0496083e4800b056c72a810b00f23944031805700da391c16880411ace097405a806f02aa0cb40e3870125824b141208e49000a02441fa921501ae394c72782ef034e39720e3c15b1caa01e472880411ace015c0368e4704ba060c3ce400982b6395408580791ca2018c02b806d1c8e0b440208d6704ba3f5403781c71c9207c47278035082e060c47b8701011600249608e530482125c81b83331c9907c603c8e51075601e4728922f0082359c02a80571faa01b472382d100f2394424b8e5304ba3964846876d02b6395424d90191cb9071e0ad8e55021601e4728805700da391c16880411ace09747ea805501124b8c98381831c9e0eac0d28206830700d420b963082b701e4b2c410b8706397403c932681df05fc0a7407980da391c03c8e5501d7174c2e882b91cb901e61ef805700da391c16880411ace09747ea806f0ba6042c205847d1cba01e4724809105de035c02f8e3f01d621b402a87b525c623dc380930b000a01c40a2824081d707440778e4c80f301b472380411ace015c12e85d31cba0f7c08580791c9a0bd407580ef1c7e0fbc047815a81df0bd403781cb1c82023c89280d681d701b4723820b011211f40208d670816015c168825d1faa015405a806f0f6a4b8c380930b00e209040ab814503e101e60368e470416022423e80411ace102c02b82d104ba3f5402a80b500de01e43da92e30e024c2c038824102ae0ce40f840798082359c205805700da391c168825d1faa02d403781d11c7e01e412092c10e0204c4038407980da0ccc723406d8082359c02b8fd501de0b341798e5d05d6392403c8e5503063944205806d1c8a0bdc9e9934b1c9e00d4139804101d6359a0c1c0791caa03bc1758e4905e6397416680d500ae3f540208d670306485472783f5006a105c729825f038d060e077805700f239541758e49059a3f540208d671cb6108403682151c8903ae05987090dee4da2036c03304d20ad477d806c80f303bc1758e4905e6397402b8fd50082359c0c18e5b04ee19dc1358e4500f203ac30886150ee2394c9838ff307d2393a135c1831cb6085610680570082359c07782f31cba03540638061016a0aa41f48e4f009e00ac1d585cd1ca1060e0c192a11ca1060e07782eb1c9202241788e4d05e6397416680571faa01046b38055091608540c18e531fe60eb4233861107ae586c02793291c8a4d3c152418381de0bac72482f31cba015c7ea82f70c2a060c128827f1c4d060e07782eb1c920bcc72e8615042a015c7ea82f703064d2c713421581de0bac72482cd00ae01046b38e4f006a101410a825f9faa01046b3825104fe01b47228709056a474210ac0411ace393c20280ef05d6392402b821526c259cc72242158082359c7278405006a03bc1798e5d09160bac7248089059a015c1398fd50082359c47b86751cb1060e02082731acd03be03080570082359c03780ef1caa4b5c72982151ca2) (q (ReplayFast.packedGroup 6 0x1d4eaf28d128e9b04cc09a802a8e9718f4a4f400981fe00221c2c5e107091d2629987e28e8b1024a74472f88864ee2395c635216d1ca631b8f168e4307fc802471d890635aa1dbc101076d1c6e07c925a8e1b061c42d40ef83b203ba385c08d270d1c2612a89b48dd718fca6146e78c7e560a34ec31f2ba51a4e31894ae8cfb18c4aa3467b890255a233cc6c92ad519de31e953c8ceb18fc768465786fe565a327c3592b290eae1d583b50a25188665f858b196d186609b813b009a3c62309c1f5073d05a624881688c031a8c9a8406f80de384c207840708023842037c06f0c0210642098e1c8c03465c20f8e0c80df01bc8cc45ff8d421aa410545bf85e209322d1c5e30a6a125a2b7c5a5250615ba2ced55323d916662c5879a8b0f05747d4451b8966138ea8e8e82898320dc3c68fc2897b178c31f8714897716143cd44ab8c920e02254c7b10ff5125eaa2924e891f06542be43e38c720f8a0e3c639038d12362ab850e890f053c61b8154890b0f1c23fd54527dd11ee0cd952e88b7051c1eb443d8c7620ba004c495001110ee1e98f6e8873179431e92311b2910de27681472ae910762f285d480df01bc8dd43fd93e613542d743f7825e06e21f4c4b323cd0f9611585c487bf17148db8366877719243288d1e8773348c3228d2080ab021402a80db20110ede24a875e876719442eb43af80f615ea1d2c72d1b3d0e16a05898b21fd0e0e315862505de19b21c0d2b70cfd0dfe29f85430a6a29ba1b2d5392a6e32b42a08a8884fb142c13e4345809a27b204ac0951cc6399219cc64b265d0c0e091830317522eec1b28339068a1b3418b86c3244a1a8c5ed837906fe0d54599437f8bbe180c5eb93d90c6e2184418880309be170c69e8bce868b1b3418b855d0ab62f4c1a28bce86cb2eec1818ba902460ce4a7886c5179e3c042ae8bdb27822f4a19cc30317520d5c51a4139809a142c09c430386062f6c19c836486cf0c641954365a4e614bc36386b106ca025c2ab8a3517a6162ca6e8ac886cb048c5e792730a5e1b1ca23433986720d2631b8bd686730c0c5ed86b128f62ccc1a4809706710d26a3d8b3324e61b1c0918bcf067230dc1a48bd3062a0d1626f91fd1f290c0e1b2834517ae28d40919225177604ec564855706062f4a1b2c123186e37f49128bd30bbe156c5e78f950faa201c1b28bd728f62ccc11490cd04ca2f521b2c123186e2f4c912855b179e3e543eb8bbb0d9a18dc4274349986e2f4c35881230ab605ec5e7890f069d0d16a3d8b3306730d7451a4173869e0d441788172865f0a3c183c2f1049d0c0e366863703ce213c106874117a206e4180c19526090bfe1bc8bc885fb1b3418d883085d714c47a942d78c7e08ac87942d58a6251120f9c4a10c5507c60f981f085a7558465883c519ad0b3e2f283eb23910b360a385bd24ba268215fc5390b02353215ec4eb1b650ae6318959a855f1dec154c8610f1e1f9c34e836e854f15dc0d642a59c22116c7074281813a3f8a13ec04d28520f6204ac0951cc63ebc1608fca807700bc01c803b1ba109de98790a284e303c4057426b8d9a1ffa134c6472115099632c938084bf05f41a5425d8922112a123c37f0695085630c914b06d908366d2927684170edc1fc4207abca34720f9c26311f900162f2800483e323f413082551bb507be01482ad05660bbc95d41ed8d5e182a0f5c447066107762a3871483a7074c0ee8dbd04ae41a20eec26904a636ea0e9d05f1b72097482d41c9830e4c820e3c4b10cfd069e32c86e083070c1c92541758cba1d4a0b7c3cb22d5059e1e8851282bf12bc741415b825237520a3c027002e04da098c12b024e2c4208dc12b024e2c2a08bcc0b180212c45f2410b81260184179945a800f001c7618ea7056a3aea07ec127165103ae0758f0302da369a075c15d02c6362a05ccd090b16344205ad2090b5d02ce0598fa902c6371a059c17102c236aa03cc6a30d560d3a038c3eb0bb501be70984171c3d01b604282cf056e4bea035c70d0e021db44198ef3095e0bfa034c3190c6208ac91582a11da206d419540678a6a511202bd5e50dad010635486a1069900d66c6816702ea05ba004c2f520fd001e0039133057642ea003c2c1056e42ca002c5e30bc2333a001c6670cda1264315400180060cb40038e47001238fc000800500ce4a247228ef71c920c2c4e14003801238fc0208d6700d2390c0af8001000a036405a80351c96040c16a82d3000639747268e510572104428d81ee806b001c02b8e46800f000405a82dd1c9a0cbc0048e3f066e000416b8e49000a02f485e8e5505a2392c00380411ace01a4721815f01b24f8c2549239006a00cc3838e4f1c8a01c498484211cb5001e0208d67023601040038d6680d3001407e80679c96002471f848f000700041698e4d059e39241688e47000a030cb36871e800359140208d670002391c001800784a209cc1368e4b1c8a08349384003801238fc0208d6702c6000c0048e3f0396390400380b51169000e00380011c8e019c0048e3f000a03640208d6700aa4b2c00180330ee63914196813080cf02d4043832e800301046b380091c7e058c003800100da1c02000c0b9000a03640208d6700d201ac000806680db4b3c0048e3f016a4f8c197406b801238fc0e98e5880cf02e400280d9018601046b380550f6a) (ReplayFast.packedGroup 6 0x71a43fc4471b6615ec27981a890f71b342688e271a7d051600786cd18ea230c608895d0d9231bc09e8c730d5e1cb46cf894723ee080452d8979028a34da43ac6cd18ea1b24637813d18e60a9632c9472827b1b3463a80cf918602f61ac8c1080cf14d463440638d9a166c27b8c671c4e13441e983cb1aa1018633f8c7080bf1b343648c6f0d9631ac6d9806718cd01763659204806b0f3c286401d82024e1200dd5d1029d00661528d72801f033c05e801d0d46003c00c8e87003604dc246805f00ba00d444a887500c621ec7e885331ef1006e05e86b1019e3a1c00d806100ba1af414a8fa6803b033c05e8e870032003c3618557027a221400e8fdb112a3ffc44780cf017a3a1c00d80631fa221fc11590d2911f033c05e8e870036018c02f887f0456507a00ec00f019e02f474380190aae04f400e85ad10ea0f646ff4885819e02f42ab8e8710f7226c05e806100be223c4c184df06ba0d5c47789351cde1ac47428351132631d418a8f968e431014884401b801e006c11b41259b5a05c47d540cb824a27747d940bd817a003c00c8eaf026e50e4390800f00323abc09b806100be22147428601019614bc2878e608197018402f80cb06960dd405e830d1d5e22aa390c00f00323abc09b8eaf115a02f4030805f1fb60e6c1a588de879b058c0b08dc8856f0e8c1e640cb9d5e032a066c6992239032e4a882b6817b1c840668901017a003c00c81370a5e25447ed839f115a21ec1ba8885117a3a1445540bd819602f42d682029203033448081ff019d240602f805d0316443406742b79d2e2402066c05f00ba006400780cd056e04dc01a88ac819b033415bce63019d03364a880cd017a018402f805d0032003c09b8e531d2e21d401a828f015621fc44a888f240e152415b4e538032003c09b8ec311351c864a8806100ba394c0678e6d1d862404147805d0e42018402f94f71d6a18042894ec380ba1c84030805f1d2e0a3c75a85130c02221275ac01b0ef139b672980cf0032003c73681369d2f0d8443d4e539f42017c02e8e531d2e157c0c74e979ca6018c02f805d0ad200d475a888e9ca7017c02e8e531d2e223c2b280349d2f018c02e8e971d6b3ffc0374e978aca394e02f805d03fe062a6ffc06300ba427c7bb8f6d080a362a4a8c35f04a237fc1aa8e531d2e2542757c0cf03fe017c02e8e63221a062a319c633230d22c63f29296915722b4455941911613a661368261214d3a5e1cb91669ca7394c1308f9c9d2710148424e91878e4fbc744d42326b13a1e2ae8e629cdf02f40308d7d061a180c2ae95889cdb1564731c05f00ba07fc0c84e618a8614d444a4e5d82460f7a72dc56b089539663ea86371caf178489f48a18c7a228272ac3eb26b23d8c87f4e5380ba3e7412a8dcf84b6373a6dfc1611b7d394619a83331f8d27364e691009c9f0f1c726c4df253d392e31786450cfd39266d88e478d4e36ca722c5e10b85390e400880b0f1a1dac3c080689a8f066c6a344a3878a028425684a29c830f141ea4e2f8bce17945b847458e8a38bc7db91be9c7f14fc5e94745a2561d147114e279c4e319c2588c709c4f12b42598c7884af17ec12b4e1381ee0624a868514853b18e414e4e11992e0f761ee91b89b5736ac7494e0f9c1e06d40d98f329c1f00040d88e96964b2c5c2c88b249bd732642fa8c729b7b17e42f98dbb86b230b26d5ce89036e06c47394da589023aba6cac76b0e55363605080009b0749f41274d6b8dbe0e526b3c871025e1dca6a6ced3236a11748cb46f1810e1bc2695c089010e40d2684c19b209932de044808501163ada579d1f30a2513c6356828189e613c4015409d813a0a04736845f1ff12bbe13692d0822b045499740098dc616c400485ae95db1b2ca084257900e1ec440985c70852095c2ec4a898d62025a502c63d246527ce267869493db1b1c3668c9a93c347d468c85311a05224e114889293af16e42dd874c824b0cdc09249d38a92151c5e949cd866e3f724e1c05d007e449a15bc0011eaa0adc7ae49b58a66334a4d7c131025e284a4d0c9a10a6e14d452b49a1949a150c622498da7da00024c4c5e11a45255e5db83571485255608084d8877753fc662853d14f10ee61dd83b8929b02240428eb49293132434b847301e6243a48dc3cb289a05ba487c47324ca11ba47ec63f0c7a2f92462c53324a2231421248f7893e16ca469c5e51b2922ee03b828e9127179c2e3486d8a7213942c08f9290af17941f58801101220343d9841d28da479a18fc31f2749215632c86de90a7408c8c048518bea224a425c4b312991a162588684814f029c96c92e69087151c8c0483b8e0e48b21f3c3e71d3206c47434839883210046c34833a80a57ac0938b14902b007c09b47fb804e005c09f47f5833613843f5c7eb1f850abe0cd82ae8fe32b5c0978c148fdf2bcc0978c888fc74934ad647e181b6457a08dc11b025e2a1a3e6c0dd250d1f2e3e5812724f11f2e547812f142903f607e8aa68f934f5c41547c78e4e498c0d447c587da36744ea84768f73132434b47b58c622d7a3d1c7a315d604ac50247a3825e049c52f47a1990a04bc57747118c62316a083c1070e211e7e1f684768f3b255c2bb47758a0a408c1b34773a0460caa3b8c1df0e4d1db608c8d48823b04740d6475f89ca1644293475989ca160435d95650a4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c6358bbb09c221d452d86c323ee14bc63685810adf20dc42794a10fca1ff41df856e90eb08ac9128f010a5e177ca548fb90fa91ce644290cc853f0a7c65988c32a350a7e002829e8c2b17cc638429f853e185465e8ccf09c20c645ec822b00be560230ac36b0b3f0d642b8c8c318590b1e9308366853f31c41b58c72835f1ce48dc4067835e019c152829f1946327c6338c9d0c620b1c6118dfd0bbe226a163c4e1063218c402f8875058e207c32186150f22435c935429f80ce06bc152829f195631a465785710b3e4e022b8cc2509ca10cc31e805f10e90a7e0078067035e0a9414f8571130e22546fe92732702177c297868912363f3408d8af8912b0a7c2b883cb0c7a017c613867789be14722b8c3cb0c7a1abca2e857116de22546158dfd24e6177c2978677044e2f5244ac4e100be1472442cd95101521d618d881f1036549a35fc5e728121a4a28ec31b253e1afc966429f98d615c46374067835e019c64f8c67193a0c642708ca7053e328c163864327025642163c05f103e206c84582a117990a7e65384e104ca308c17e883f0a6a5142033c1af00ce18f414f8cab197a55f42d1429f8a3a0b1c657859f2702309418d84e500be207c40d829f179d167e65784330c8646e440d84e500be2212163c05f09c20b1c665859f0c864e046178bd906364f9c14f459f8866017c8dc881b118630bc18d881e8a3b099428e951b1965147613286590c7a017c1e584e1058e30bc18d92cd0bbe3a0471742c7879618f42d1406798e631ac63483cb0c7a019a0d7c1af058e328c652867917990b1e0d782c70a3a32acabe8cb9295a4a4228ec1af058e167c28e8874910b207c18d88c3184914762b8851c90eb06bc67182c7195e52ac270805f276e44422cfcc6f18d231ac2b8d4ad079610cca928e10858f06bc671805f058e327c633888519390b1e0d782c7195631a4657851d8866386c1508bce858f06bc67183cb117a168c66741af858e237c0d78cb10c7a22aa0d7c63d035e0f2c28e8cbb1c8a20243eb92250a5e511228ec3cb0c7a22540d742c78b3e319a0d7c00510ea18f445681af1956017c18c84e5240506be163863d0c0a00140d7819507a60f2c7f488bd079632ec2e188090fae20043f284e122b614742b848ad800a31a463588ad18e123be01295488b3f167c634406780ce528243acca7194a0dac64e47378d461cb4aef459f87961e0c63842c78b3e0b1c39b887491bf329464e86370bc2226e5e68af510f708ac09783de8e6f541c225801700521cdc6558c69179e2bdc05882370142066c8d147378c7a017c44d8cbb2afa48c472242c7858e329c6528c9d0be60dae31b805f0a6a1c52163c59f2432017c39b863d00be21ec1638605000a18f41e9805f09c222f463882d3208244f41b592cc917b0f2c3c142c78c0a001431e805f0536188c45e8cb10da220d4a09876b100e414c110875b179e4dec5b4829105ee3b6c22f82c6917b181400283d3079646748d9875b0ba6443a456c3cb15d9167e2cf88ad10eb32945e6863b10e922b602f87370c7a226c65888ab979e21d602f8874913718f41e58895a76e5282447c66328e5167e02f859f193e319c6528c9d179a18ec442c4e10632480a2cfc3d300be1cdc31e805f000a18142cf887b99622f3c43ac835100e24ba2cfc3cb0b3d20b62d18c728f07017ca094737995632ecabe94128b3f46c48d2856d20811286058812d008a144a231c12f22390e9622387370af50ceeabf8cb283771abc2759473128e4c14693861f0ee21ab20a2c6ad027b003c2504009801e404400486de813f4a4c659406382de508ca22406188920eba02fc6c90d9a1b3c3658c7518d631bc09e81e300c631b42d885b30a5e127c04f85df028a31cc35d883f0f76018437286df071e1a8c43f85790aee319c217846300be00dc0a0851280bf027c0a28c750d9a018c636813d03c6018436f86a30bbe16c42978c730d7620fc3e8805f18d1018604f85df18ea1b340318c6d027a078c2d8852f028a31cc35d88450dfa16cc24f86c918de1b3c0304145801e1b3463a806318da230c09e81e30b6616c43648c6f12ba1abc8fb89470aae0e9452d897901f604ec6cb409f98ea1b3404f8f0118e5027e09e81e30d9a31d40318c6d0b66127c2d8852f0d9231bc36785e30d76211437e809f00c3190c32c8060813f31d4366806318da04f40f185b10a5e178c35d883d0f06358c4618c110b661a6c3728d651c520dd46ac85d30a4a0cea031c6cd0d9231bc63a8063013e31cc13280bc813f1b343648c6f18ea0a94031c13d18ea1b3434d80630d5e2eec57481e714b6025c634812f1f2a1f643c092b880c71b3463a806318e231cc29d809f071602f204fc6cd18ea1b2463786cb18d6027c37086a11b61027e09e81e30d9e190c2f4809f2839018e3668c7118ce018c2cf8c73037614ec0a241bb98ea1b344e481bb1821167e4a38c7483771b341ac8c7280c731d4366838f1c4e166c268813d0d9631ac6ae859f1ab6018c1d7855f260a0d4c69c83f50a4a35520a2c6430bd2507482781c680c71b3463a86af028a025c0318c68828b1b3409e8a5b03ce2ba209ec00f18ea1b343648c6f0d9631ac4ae813d18e61abc396887518e2251ca398d9f071e190c0a28c6d10fe319c2688e2710f607ec07b86c114b634a42ef81bb105a) (q (ReplayFast.packedGroup 6 0x8ac5ec491b825e521a47bc1e72061237e188887a917b1a2c372487b8d261b9243ac0f3015d003e0078af289e3003c2784281801e0a02429c00f13ad1d36007874c905b003ca3a41f3801e07ca0bac00f02e9209e00792d6839f003c0e74783801e57fa3b1c00f1f991d2e0078d9e8ddb003cb0146bf801e5822349c00f0ec519de0078ec08ca7003cabd45fd801e56f228ec00f206d0ff6007865286d7003c92f40d7801e035a015c00f00550d2600791f285db14bca2540699ed23dc42928efc80cf0f2c53640618c7e0d22004c00900c2019c57b836b00d218fc5e740698d5e51745b485e7045217141aa8c25179e09947218cae80cf002403086af28ba0dac03380690a3a0bb444d83fd0bfa003c6fe9273270224fc45e45fd89be017c2fe85e7063208a497945fd89be017c5598b47291a04bc3e78f9487fb2bec6608b6d17a6390c9bd42ed89be1474033800900c201a4357945d06d60bb429883fd001e37f493993810bbe15843448fcd13021a4c4c843fd8a3a1bb41fe42ed8dda33046508b6d0d7e0bb228ec0670012018413281eb0e32489429783fd89be0dac02f83fd06320d5494f83cb18450ff600480610d5e51741b5805f04ee14745a342ed80be557433b8c2880d34044a3986590d5e043441686e300d2077c0d484f30f8d01a62bc95a30af50186004806700be018403481eb195e18c43a5882f108217f2034c067001201840f5874b06d60bb46628ccb160204bc7ca87d50f9e1f643b4878d0f0201a45ec42edaa1e246a0f5c659088e07ac6d8821d0d420bb40d3406180120dac0338061193a18f41fe826b107e17f6659950f28a10ff6007898511864f9461284cf098e0c6cb018d9f0bfa1b943518caf0c8615e40ca914d179d01863c180612a1e2f8443a833b07fa2f623c1c00f0012019c80893e5099e131cb018d9f0dca1a8c330868b0af215dc49d839e80c30f4c00480670cb201842fe950f0abe1c643968875194e0cec5ec8b0101423b32396d341299202ba2fec00f20264cfc2fe93e480c3034c03047198c7e3bc2376c63d0c62328a33fc3cb0b450ff631f805f2a25002603383fd00121bb4658867f179e1c6433c8cae8e3332c402f844728260efc92b878326de01ecaa646ed87fa0dac3768aff17ae18fc78085df10f51bb603383fd001219fc1b586af00be18dc9128f010a5e177c376882f0fa61cb438c8f95025e525c57e472d8e5a1e0c1df924e8f07111ca7d92568e334fc456446ed97a621ec57d467fa02220b230acef91e11002630a8cb1001232b464e95290c6e19fc1fe461587fa1abc1b5805f0d8614bc78085df00c6329418c86148cff51cc321805f1e02177c741400987fa1abc1b5806723ee230c0048a6f06ae3092004c6af001214bc8fb805f0cfe29b418c84df15ea04a48fe91688cff18f41e586af0dc60e3ca2287d50f7e0ebc00786af0dc64044217950708c2582447b43fd86d60ff466788c3185e0c6c659805f0c2b137c7cb43fd87fa32c429a800500be1c5431f8bd687fb017c31b85f307fa543c38a43fd801e17cc31b806707fa404449893e5098618546cf9603104a209c35186e5103221046d985770c861aec21791b92b3918560078931093e130c33f9603255d0ff63768cb1196618541fe46ed87a6185426886ed194e333c19d8cc50962157ca8791a68ddb185402f83fd194a0b4c29a863d2a250ff6a8783fc8c2b18542cfc59f199d185603380090a5e0ff419d878287fb18dc2f9805f0e29002600483fd0d461bb21b5c06712ba31a41b586af0c2a51745ab8719105a31b45748bbb025e4dec40487d71f291c6630a836b0d5e51745ab806718d2319c11494ad0e3231b41e5863d0b9620243eb82d48e331abca3980090cb214bc63784df295a1a4a30ac36b0d5e31a44ae806700be31c431b93830c2a319c4168bbb0456525c9198c6f077e495c38c872d29f120b600786af128e24c41c78d9f2a0e0eba30ac6af2706185463683cb0c6e3afc4129525038d18561e586370d5e0024297924f1cae1f521b5cc6900be31cc1b586150e9631b41ac8c1104ca31bc31885e303b91d2ea3c93e128fd18566338c69079618f4416436b98e631a4638861506d50a7e3a593c880cf017c14f80670d5e517446188df126a32ac5b48c2509ca214a49ac8df053e019c46186af28ba24d4613835516d524d64bc893506aa1384357945d16da2acc2c088ca926b1abca2e8ad9126a2d1a4bcc6af28ba47dc4a8c95106aa0d5c50f4951968e0d74524493598522ea494b954126f5237e14f80670d5e51745ab83551186304245ec6891f9a1582429c31b047a179ca928592897b138409587732951019e14f80671966003c4c2836106b20d7c5378c2511be2da2033c067053e12f4a87852f099216dc0ff8656897b017c4298cbd097a2f42429c8bd10a60a7c1ac890104ca246e44d887492032ea431f887490a72f6404f822b10a5237e1868fcc917b017c6358bbb15d218fc2709448915b0d841ac8a48913718fc3188bd490eb017c417884128a10a7e14f8cb10c6e22aa14fc29f0d5e21d465d8c7111361b0c8fb88c30a5e330c616858115fe066c3fa83352a95226e6388bd714ee0c64095822b0656520c3bf4875853e019c02f863710ea0c6426f9202912b08ac442c32b0efa201c829485390a60d9a43ac6370d5e) (ReplayFast.packedGroup 6 0x37fc3a24fcb82c63f246d04dbf9b7e36827e4c417080a3fba7e3c16d02c63f7a773cee7082e10847674ee79dce106c7654fc58a82290a7e1c54114593e9e29c8541153d02e67d380b89f7341c4a394fb782523eba7d9c5e51f5f0f1ca2693b29f5719446684fa9895a339a68dc58b165502e668d859101713e9e2c080b89f431b346ea4f9d878e54ec9f74f81a47a5052463c835100e231a428d51d10a13336a268aee999333246664c978a8614fc44841af900620640d78c969ecf14ec38a4f5da63a02ac26585b697db0bcc3704acf959e04bc5f64f59878e168a14fc535053d3d5629d8cd49de71394a46482d905a1a5215ac2b51de53c5e29f8a6c9e2314fc5034c7798ee12c46404f09975a46045d749af81423c22098c9af02622a32784c4af08c9392e2598e4a9e07002465a4efd85ca093a722c3ab07f138be09184dd0a251dc62f18e2e8eb314ec3ac46a58d4a1dc2577c6371c891db60198aee867f0cfc3b6473589da55d223dc6cd08f50386364873480d70384035420d8d9a083215fc6cb057d01b606f806c8dcf1b243734efb88aa09da77cd5f92c193bde14192a69de703947e943b18c6e0ec24e9c9d32b8d1c4631b87109de30114a1649d3ab96274c2a78bea9db7349c22680d302824c123b8c6ab0ee215e2768c3c7078a29f2766c0d3193d3b0e1e383c518ed3b0629f85351969395e36485ef1cad3ad61b08a4a98371b343648c1a9d5f05444cb84ef0a1d3a8e272859108f53a5e9a181e103213a1e0fd818a9d0b04bc4b84d6b892a35aa733c317183935c673382968df71bec7888d71201d2d7e36686c916bd39be1868299052e57f43344e6d83f216ca485c90b1495398e31f86311765398631894d09caf1b1c3648c5e9ca70d645974e1d81423a8a538c31b14e1384637695da8f3b1a843ce47718ee21b8a6ffd00d1f92383420a8e1c8c37156430d4dc986b22d1a6cfc13b0001365618c8d669b231adc2fc809e9aef0914ac4479d8d4e1e7436f49c98d5205ca163c2c7105d0e461c886611391091e123818a9acb4bdc74a4d6381a202fc1894c698a6a31a26aec24501ad356e26784c707dd34fe08181749a73430cadc862696872d0c2c58b3a9a6f1b346444bd587122f52694cccb08ed338e34b8ccb899a131406b43938d660e4c3714cc1843e003a1edc5f900110bae7a28f6705d6048c0a183da95eb0c346f685df0d2e3a0424a8af4997725f41a54cb980520ab210ec21d0c5132be0c68191007e483a652c4d325e204041cf4ca3831654342894c9f9d7a3f149824c758c622cf2637c4eb0d5931ae01f851298d314ec5c04bd582960d2a57ccaf90a1e14341e7874c95f313b41a4874d07a2145257ac4cf01ad2bce7ac850e8fd713ac3f549358d8e510a0adc4df02b52406185839e869b1644272834d06a20dd40a18f748fd752ec9cb47c98c7255423b9c38901ad0aa626f812f0ee613fa109c3592a29027e004805f0eca334c6178c731602084c662809f055232f41808bd90c7e20da154c3792bb216140cd82a8813f1d94617809f18e5084e6398af5013f0c6c02f809f17b224d431f82128ecb0d643b291eb12011ef60ed928b04051d966088ad915e6309402f8319025e2ea431f822b0425186e0ff8de28b07164431045718a5e16c2180c3790f1a0c047e14371a3d64f2a164c19b0f9109a61508268817b19248494009918615c405e80090d5e51744a28950834f069c1c6838f0cb20cc43c140bd817a15c40048c7315f233145ec863f160224d418c82c906e2332c1508e430b8a177c7178e810c864534845819b103632f427594be86e32c04639826503d630bc65e819b0b0213942c183750fd50cc6188926e859331cc18c8b0117b218fc65380a10592332c32c8371197a13aca5f87670f7a19d4165829b05ee0cc434a842f28ad0dc61328c2f119631ca164c319014218fc15082c917aa1d941b88817032a066c30d8cbd085e4592465c58109ca232a5eac63f0f221e4c4028769103a172433a845d0c352be605e800911862bd461745838636017c2728583267e332a57ac3572c0229e2067c35714f102f62b880bd0c7e226c1329498817b230c0678009017a0d6457a448f885e123a57ac05f184e2ea427583190dd52bceb008af2819f230c067949900be0c6411584e52add160e150858294e30a849fa469f93ae0e7a2c1d3cd0d3d15c62b880090b062514538835714ed29c62b880090b06251402f863715ea2be45ea8a73062e20dc3f28a5b252e29c427586eb14692f561ab857095f315c40048583128a0d5c5034165812a05946b7457195f215c257ec22b07bd2be657a80090b0618dc57c88c315f92f46115836695fb25145248c291822049c0f3805f0da21d0c0dc8195041a4c146134af991862b6257ac0091306160a2f9c12707bd167e185830501ad160e2cf806100be20d44038583126a414a2c1c3590012018446185f300be20d440386d10f0230445d4822b1ff60d9c2c183bf024653aa579c36114912bb677786e08c33200440b908a8223044430c4ae98542509a090c12102ce00aa0aec16302ba36424eec1d902a5267e1cd86e288bf04f43164457813a058c00cc019133e115c22f8d7693af0e2c00586ec932719ac3724987abce1b8a4c1c557244925e61158b3292bb0a5414880431bf124ee9dd953e926b))) (q (ReplayFast.packedGroup 6 0xd7ca8b521b86be0d6490d521f8d9a3d9a90dcb4f0a9e2d1a7ecc0f90102543403e85591fb122f645e85b29fb304d428a4ced83f23f6258cc20102e9118e38a86cb0d321b24676846316313b6e0a38eda935f0e6437247bb8fa21eec3ff93cb0d32017c27e8bf3162a26bc66d52198d6e4bba393c7270af14856021828ea41b12542d7520b873a482c147923b0a1d482e1ce8731051d07de2d985af03ee1592902d3490fc147ee0c9818f03b205526d8c4471b620e0c85191f5892a243a8f9c3eb196147a663c8c8f23da31c28f3c0af2b8a1cb25d5c63d0c7e2eaa8e8c63d0c7e2cd28e0c53d29c519fe5c4867f16f946de013802520d2189c12e9131055946d65c4937b17e531d631f8c74a3670f0c79c51b1a62642f2477c8ef24f946b6305869092e309c49a085b6838f2cd459f81c71675186630c90cc874f25c459b400d874e003438e51a5992214c464346658cca198c06b51a3863647ea14fcb35053e2cda1adc35b1759465e3189202844f089ca1e51958a62337a450c3cb11413e5e2728f96a32314ec2a18a3ca31f31a45cb8531170d29c631a8a7097831b2c3668bc0a3132cec59c92971661264e06880d3071e264a831c695266a418c23b804f1fb9461e67c83cb19bd45fe2b09272a2fb1b2c3668a60905b19648098ccb105945e66a486e2a2d70f1c004450389be140a8b3d559105d212e93e8bec8aa3154442546ff8dfe19aa8b2c7450011457e1f590a4a2bb0fac6595085a586533a19dd0850675455612182452081128e2f284a2a29b1a9c2dc924090e72fc466c80a116251d1e439874700012fb6127830717d9452e29e927a852751a443a9313015e02c414980c1002a093a8a3c6cd0d92325289ed43b0b65403690082390dc1076e0ed86e28c53189c31485b908952a060d581df0dc50c3e540900c84f70c3c88841ef84f609fc348413d827a07bc01548bb9176035a63ec6c70d9a1a6463e816f191144ce35b950ea25718fc5da51278c6e18fc5e34d3d9a7a2bba892cdb3074a523a81ac6372069448631e863f17bd25864b08d26a22357144f950f18d8e1b2c6894e9387ea349a6e2cdc521e2105c7494fc98c8639220b7c3cb284a05ba0adc53702b517fe2ff8fc8a21f0354127510d8c7e18dc6054ecd9d9a15da885d0711c521a3a880c3f520da427e014909ea1fb156c6be406780ce29ba86bc85b1df9414631f863717fd380670090d720a138068bc8e01081e45fa86bc4190802380a85ec47708ea4dbc07d8826a16f18dc31f8ad0a16750dc23a4ecda9b63b349d750ad99fe194468350abab6e326a852c5d51ec6171284ed09d0ca2501a437c83528964444403886ea07b16e40f7c1ef2079428e06080c30cd9427e2dc9068a13b34143228d009c6338c4203841f1c4938c6718840f2381424e363933aa123341431d8bf297bb18f431f8bdc9b433684310508f8c0a00148ca508d8c6e18f46734efd85323bf414a42ef8c560bbc3125085878a0f1c66c500fa3d2403a841c0772b7d26262f18988819b033438a50099b9a05d47ee45f98bf24022704d1911c12102c8c2507f9ade058c04a507781362942836d22f034a0fd406a821ca0d3573431250519c1210148c2504f8d961b34645504d8b163452746ce8d138214c44f2504399760a5a820c2ad000532ee144827f19760e7a81ec4450c5540de31b863d0c7e2f8a81ac63f148140b60018c048ea74794103c2070b021d4a448c093011a224422b8980a00b12cc8025025878a0f1c5ee4cd5878a0f1c66a4dbf9f9636fa811c5f5181540867ff8954893b127406b5005a00a09b413090a4a00b375c12a8de49ff310148674de79ff2379a769d0051da540661e38a8c9fff035406183129fd33fa47ff8405082e460a7f4d17d1c02102c8bc4dad9fd236b2797d32b0a9615545894f158e4a35a4202887300023cbc0d98f14a02f42ac7b684051eed3f9e8108d8a9e5f3cb42028f2e8a9b15345f8854b14852dde5bb84ad09662de25bbcb95095e2dda6d4cffd1fce36a26f0cde116d9403e6678ca709623312806ca7714da12c45395001885e1bca7f4d001082e3fa27ffce0307fe381a22fd04708bd2a065408a9d095e29fa7e4c3f51ffd37862c58b729b430cdc6d08fc91bc140262fa8aa69f9b4c646074dbf9b8a36fc0b08de1a242368a1ddcde107753f0e7e68dd09f4f3f4c1cf4dff8a7e3f0a664cdff19912a0625684b315013786a7f8fa69bbf37842008ddea00b0cdc485445f89aa125441380c908bd3ffe838862c9ff33fe46f2841922113fe620f84131bbd3fce71c826122513f8e12a8de88007000c3134fdf9c2a457471042ef85de0ab27eec6270c52024c09e4fb79f6e28627edc04d07b13ede59e8aad1f6e2cda7ecc2010d25379e6f3910b082e448a06ec0dd26a53e667cc8de5080e37827ccc40f083e444a71acfdb1bcd1c86390833706663f62390cf9921f90f366f391150816448a1ded071077904961e681248c431c843104423a35a38d421184171c5247627edd10b080a44527e9c0c11fa53f56981936f251613627e9c0d104053f46139826d04c242726e8cdd31bae0ffc6e846219fa237922c1c5830c42160466343dd87ba43327e8cddf07fe37827e6c2610e431c8420b840b22091c8639091129f5700c401780009aeb35cc6bc83ff1ae937fe98f8faa8e8b) (q (ReplayFast.packedGroup 6 0x1aec41f883109ba36ca6cac00b0992304c73689130cba3e92675ceb30ba63b5a592cceb025e2c92696c22b19530c5c1544ca1a90256ea633c5ef18bd237e264947f220e07e41cd88de97831ffc879822b178130ce81584da98271324736918d06621a54487843f06d52c665628bb1175a2ebc2a38843223e06c47644949888e182c4a4491383f22c621bec35906fa30cc0e38c350442308c78b94c686fb178c1be45359c8643321becc33038e088429a83591e2e304c2e283df1002048c489837c9867364431e81c70442118c87d4b5f80964e8409b4b318632399a1eec64307b91cde353873695b70c8ca1e491581423a7a489c6f909ba581a33fc00919510f967618c6686fb2b6c0978c3285271b1c41741c786fa0a4c35b89130bc624549c0864306be474433f8b5f0c0e071c3668d4504562cc20e3c82f0ffe201441283e5038d2d7e9c0865916be3d9a33fc35f0cfe05e45ae491586fa0a4c2f18f1706be0d64597822b243643ea489c37d05261adc48a82e3206e0d7c2d1853b12252ef690d93ca922b0df414986b70bc60d7c8e885a31226153c48a4b6787ca2cda48ac60b16662acc5b392671a65244e33f8b990d73201c9ce467fa99617121edc359148d0df61ed837d0a7e002229ac3591d690f6e1be83db06fa230c00485351e2e19fa29ac63d0a6919fea3090fa86fb0df435c867e8e3308ac696467f8cfe0a4c1be853b2be2300c11592af192519fe1be867f1226153c3638bcd0e322a12489c67f06fa0a4c29f8ca08cff0df429d82930d8e19fc21c8bd28cff1b1c31e8a848b6b153c3b2437d8bc60df4af885b517ce19ee11590fa8b6b0df4af890fb04562f6c29ac3c5215d0df61be903727950df635d883f0d8e4f2ca58863d061a1aec41e91f904a20a4c5f09121122624545e68bbd2202162c36d8e9507d6494c1be867b22c50a7e29a8f5485270a4c461829e8b474f2ca4990fa853f16d42d1960106be178c13b829f15862d94a498ec11b2a2e2214fd1d10d8e539414f45a38526230c2da85a32c02178c72090371e5d168e2da81ff0526178c186940d071658048238f1107a619fc2d18cdb1eb232a22d1cec124de40cc87a85a317e543d611580a11d39411e81780ad247140ce56a8b0310ae3fea797c71521f60ca463e4f118e322f74768c3c721e9394e272847a9b7b08044804cc19d4628ea5a4c3bf229116d614988c30bc649c466083610b6a1b1c9e595a1150b08aca1e45b594f6291450b8a8507d608ac1e280a11d3a562c74f40679da2019a149c2930b6a36f22aac5490ec90a4e14993c70b6a1adc30385550ab225c41af83591ca62d245578d33845602847534555852616d435b860706be0d645978b4b169208ac6a288a085270a4c231c53f0ec90a4e23185b50d6e181414996010d6e181481b83610e2a34cc1ac890a88c7118c3b285550a921eec720c1ff0ae11eee1ac8a4c88c73c440ff85b30b6a3c4435b86051c82411c26a849509220ebc2da87bb206e40cc2314f118b6a1adc302813b1e2243841948f8a9e231adc2b24883802a48a23ddd03727961d9435d883f1e22220c93787ba9107220c66d4f1186b248b2720c07706160a626adc0fb09a932be18583050016035a64bd2c323be00fc75e45b59b2216d233fc571279516d672085b5192e4f1c0ff867f0d1616ca33fc1ff0cfd325e186800b19da19fe949839e8b6b325c9e38e410b6a14bc2ac867e8b6b07fc657868b0b6932be0ff839f0b6e002c17a8d5b195d325e788960124e20c3472092191e2e4f2c2978c972b4216c40fc820102ea16bc9008687000d3c461868e410c863c44a06837505ea0e54745852f10424aa2788c6b724321b1c797852f1e2216ba720c6b71c824a448d686e4a52339049e396011c824a42956c25504ed19fe1af867ea35b0e5c8d652918d6e027c1af853f0cfd39061868e4125221b92720ce4103fe15c495652af8d9a50f2956d6011e5e4aa61ac92a797724a861ac822b1842311c573929986320aa2797d3cb1e2f0d645d54f11813e127c7974e41a4321b1c18686b70d2a127c04f92992b423c5c7208f109e5f15242aa86b70a9a3cbc76883d514f94a6690c8cc127954a4e32f800b13ae1afc3f9445b8a1e2bcc22d850ca52327cc34a84c713ad00d6276803490db1b3416441218e6a04820d0c6cb034101ae365886c805f00bc0354e91871650820d3d013034d1bc62fa8e908397072c3784e13a476384a088c1111d8933061b0926280a3144c0288cc0a517075c982528983f60e7a943d3050282327a941c63f15954a06a2c86dea4f7183c0035279862e0c645a2524b87964ec2766c4eb1db63b349255271a68209c42d9429d8c920a72937c3cb078a3c0a1add37b06b519fe8e8867f23a24f2a4d1d3bb1345499e43a93410d2d498e31f9300a1eb152487a515b8a8614fc53d4c838d9a1b2464149c989be1be208dc50522b604ac08d8a0c8e6f1cdc31248298d4e2722323c6471051497e0fc899a9df313ac77c525b8a7614fc663525789d61c9c63744ef829e13bc289524d83b20d2a925cedb1d7949261a5831d0491490612f828e9c5738acadf523f87162bb291cc1ff24670a3c758818a84bf097c1cf4ef99df215e2076c0ed07c13c462a18f109e2f150c78b5231873e0d2c0ff81f9029d48b69e58c62982f1b2c3668c16a443) (ReplayFast.packedGroup 6 0xebc5e0414b819a45ec0a588c30373259429d8969138e235c75189ea829745ec4b285e311864f2c7b389ea819b03340dc863f074e06e431f8631029603342f188c329de0d8493190350b5e28fa0dcc247037203341bf42478372150c06688c3037214bc0888c8d0bc6456c5428a33198228020dcc5e32796033446181b929dd052e066814b0c6218fc8c8824729de0d8481a8265147d091e2f186bb107e03340a5863f074e18c41b09263206a28fc1868a35055e091c51c42af946628f42f186bb108e1ff450082bd14761614157902b1d91052e461814a874f0d7c1b08a188297052c06694fe8297178c9e580cd0bc6052a1bdc245051d052e1b087bb148903360a59601019a18fcacf80cd029658042f186bb107e1f4439e86570a9103360a581ff0ae2230c2f193cb0296580406641b98bc619ea0a5c6b702960dec0dc863f13a6178c35d883f0fa218fc1af83a7166e04bc556437b829606e431f837b06be19da1bdc14b037218fc0ab85e30eb2230ca4d86bb06f620fc3f3835f23111d660a581b90c7e18c411881c709d60d7c6d98b3c8373052c2f181b91186496c363835f150a19de29d8b3a8373052c2f188c30b45052e35b86770c7e052c4e981b88097012c11b45498c7a18fc5ee8bcd204a1eaa123c3c70f5506e60a586770c7e055c2f185491186091c0dc4549829619dc31f81570bc6230c0dc86bb107e1f4439e830d13620dec3ac887f0a911d667428bdc8e7b18fc31b90b71d0a2fba0dccbf31da22f6a0a5c6770c7e052c29d8e3e829719dc0ab85e30296230c0dc82478d7620fc3f3863f06f6091c186871117ea2f0c2c8941a8e23162c619885c848f18fc31b9051224e4a5c5fc41b98c7e300c5fe875907d62f6a0a5c5e30cee13ac46187110d7620fc401863f0c62052c0dc8246829703445ea8389029626c43ad95fb061a40b2123c4eb0af2050475e83bf0b8d06e62f1815706f613ac1108329038e1cbc0dc8bd50712052c0fa82430e9a091a0dcc5e30d7620fc3c7873d0af205040ca83530372078c12383751c8240a45e2437b959a2b1c45c88b706f51c4631f86312be236cc60446778e2219dc89947118bc64f2c38840cd8bc60332388c6770bc6230c06646778e221fac33b87ef0da61b1c128853b252a2fd47518bc28fdf1b1c2f18a848cef14bc762813309d62bcc78c8ef91a4e2f5412186768fd7230c92d47118e221faa18fc18502fe1cd41a58079048a090c0b3831f246e035a3f5c8c30bc61fac6018f670d9a2f2a3f5c5e30f75136e220821c86f71aec42387fd107a47e436d858b1d2a0dec26d85a5136e5272066d0fb0f760ca40668bf28f7718fc33d47ab90061f447cd85048f3f190c20e45498a92226a3c1c3c71acd08d6010801104691d961b088b28e23178c9e543cf81a2034c33743bd879e4aec22283bc8e1f0ca428246f78d8e1b343f78d3489f7009418e824309f516de02183d8841f08dc107870e869313acb0242fb8692051215bc2b705f61bdc3d545b586be31a22a4d3ef2acd118e1c7838d0dda1e0c350851683bb36441ac81dc86fb19949aa41dd88c647ac23181dd0b6a0df460b871486fb118c2a481dd0b6a1c4415e837c8b6b0df431f835b1cc62ec45d381eb06322ebc035876483bb118c0ee8c591842151c90f454988c615242da8c1721f620bc3e9822b06523c222dac63f17622e9c5d68ac5175e04bc42188b10f9d15262a485b50b6d1c4660d87148b6f1c5436686990fe2447460a45b59cc618dc367837d03d630746218ae31d0a137c18c91fc8a93077461086cd0e2a151e31f8bb888c7118c0ee85b508c616dcb00800b0a92305c0ee837d2432237c2a345b78a92305c0ee854706fa473c46f92a68a93118c0ee85490b6b319c3188e570e291556657839e8a930df42239125177230c429f8d2725410dc656d9202842715642db41dd86b2084c1b882130c7e07742da8bb083bb18fc10981dd06b61aec41e91f9175e2ec42c28fa32982494c321849f2901084e231835904261524b0093c68a9315244108711279515261be82130d8e15249e381ff0ab2378c2a3454986fa002c36385af0a8f0d6c38a42138a92084c2a38554844f18fc11345478f3e151c910455583ba15244a486ba8a93084c1be93c70f3e195ca1987650c6e152447286ba8427244c109837d12261fac1b0852f09924ccc2aa87ba9227244c1ac8e63279520861be86bb107e0c3426494810c8620840d78375281a53d2109c6b70425244e0ee89130d6e252410986ba9293211c3fe883f0fce1f4436394b106b22c62489c00b06fa16bc3f5c4630fd5211618c822b025e0caa3f5c6bb107e07741ac835b178116be18684c90d2a16bc32189130a5e5414410479f86b24bd20eec35903ba0d6c23193ca86b718dc89541dd86fa0d6c9e381dd0cae0d647318bbc8caf13240ff85b286b70d640ee835b0eca398c36388350e2a201c2a78c53119243321adc30d06fa1b4c35b84c9182639b43219111121e10fc08595db281a0e7c1ad86570d7620fc0d794f486b713ac35a87eb051e482c3cf41dd86b20df46ca86b71292488436394c10c7e07741ad8807108a486c35d435b86fa0af41ad8b4a9b2b0d646ca4e419f9220826cac37d0da60c346ca86c70d6e390431f8715057a5452720c37d0da60c346ca87650d8e2e9c5d883190a9e)))) (q (q (ReplayFast.packedGroup 6 0x543c4f6815704a20cb41b18785259e07bc31f8bd908870f1c22141ef906e20bc8fc87db0fa607bc39ec5e5118d10e6a87855f13da341c6438cb319f210e418c83eb0b1601ac66c8cf10e5e154e1fc91c28a9333449888afe852f1b1c69b4241819a017412082971bfa49cc35885df0a5e154c82885490de20dc602f83708a9341445ff85491985154e2a9867f87ca0f1c34c45538aa6002433dc3c70e79154e38883c70b5e154a14bc55f2a1e18140028d61000a44344638699199d09061208dfd0bbe230c14b45438456457a211c6cd0a350a5e2119051052d108e21184978c6e19ec1159053100e150a211cbef1a0a0abe31f82ae87971b1ca1e43a78d8e4a9214bccad19ee2fac67d83eb0456192485242418abe543c30280051a0632cc1d3842283df331466986db1f2a137c2c589a50a5104b6066837f025a07bc16983cb078e55741a3867e83df04b406681ef24e614bc6fe85df06fe125a096c0cd03de49cc2978dfd0bbe1ac41bf875305a60904004812d0a363352120c2d304820a5c6564753819a07bc6fe85df06fe170c40488070f6613441e991492732354463b91e883df13441e9855f03dd1476115851c8e7b0fac92787d510261e7c36f473581ce195473444438bca137c221924e8e3308ac5ed471180be2f5c0308a848d33178402f863706e3137c1b8431f863e392a33dcbcf04662fca33bc58b0709178e023928e864b137c1924423aa1e157c67c8cb307d612cc21191c523e247622dac2211cb90f9631b83e5109e1f5c26f939a8b5f15141f5858b1e71154e66884df088649422a4c22b1f39110e3ea87d7100e110a280c7d70a01150e41a93990d8e322228ec86f0d324a6c2e444438b86171c36783230f850f9634c805f294e17d474443a787d6562c8e243478d8e19246b2431faa46407a14bc05f193a3c0c2c583e284bf151426f858b24e909061e383c519aa336c119c4b30b161ca20f7c33b2a1e168c8d341b9a18243142058dd0826b442481f8d4b227104b636386cd24de0f9202ed60100b9042e002914880bb033402e810b061a26c43b18a89037204b41438387048a490412f9042825b0c344d88763026a04cc5448853027a145c121812d00ee097c28e9008825b04f41218141260a27b41868297051e32ec1ba812d0c7e2b4c6078bc91a122fea0dcc30d136205043b18a8906fe4c14251410b80ba03340ab8251065a0d8c3c292c10f0e1edc0f7810b11862a2433383b908aa2a24128832d000a18140dc856b1d26473438e91d5088610fc3a6820504862f54896859f04820b448bb41ef80ba04cc09a80cd021608cc81e813d0bfa07ba119ca890a8606e2085c8c3021507be1218e908217017409a80b115120334085412d851e154c14b410ba21a00141d3851880bb033402e812d03de0c344d887631512042c0d58287070e091411942879996083cae28ca0846726c4787839f0a1e07ec18f420f9996035c9fd890e82170c344d88a8909d63af49828d2702ce06a421f8467004a328411b95c52bb6042c92041ef861a1d8c143412d819a2a2402e93bd1186548400286050cce0ee43a98b491d790176066805d0259052678e92b11e0d017618689b104ca0a1c02e807702ea1a547408ccb050a1d3c1c3924080bb0c344d8887f035616bc02e81fb073216d40ba850f03de3c3a02ec30d1362099443f81ab0b5e2a241cf818b02920dd40a18eb1068e011c14b8247041e177c26e842f040e152431f805d046516d60fd8399063d05264d8839f03160e1c0a48ccb1a7e418a2d7c9b1051e48cc12181fb07320c7c57c428786fe0c344d88a89193e128a096c8c315120334096873502ae094419683630f161c1c002860507f20af41038f8d0652438c2d78e3900ea0a1c9a6825f041e44a49b988888b5f4aac3f09173266a3baa096ca89019a13442d1812d2702002483885e50c0a0fac8df412d89a203342d1812d000a181410391dc825b03341bf812c877b13b41de45a3a01e34647d48cce894743c441b87e5094610e46698b01197a3a8c63945538442153e2ef943c8a933004607854917b106e6878910d000a50f441b822123f206e46008c0f2a56302a2a4c5391ee9150e4298db08947337c63d8b09252e33721d3c6c700be0e9c5968d1d181e33a411084a28a3320d440391490b8a08ac5f283c517b104b675e83bf1ed604b41d388352292201c2f294df17b10e9e3638b2d181e1c64674437fa06e51ec47e431399162294686424782ce4e5a119d04f19160c6411592f28373081c302822b21c5052e8268d20819b0c4c06680110042052c11981b9018e02ec04680910bc61adc12383a6862703340a581b90bc60e9c31f822b0aa643ea0a5c0cd0022008411b81c7239e052c0668011004208dc0dc81c7231a146431f80c50126007c048917b029e0c4c3599381071657ec3158eee86271d941b08965113e223475188788373033406380bb011a004404880210bc61adc1bf82330372150c123c1c7231a0c4c93d41b986fe06e406685430c7e16d412341b986fe03348bd80cd0a8618fc2f188c30371150e1af88e6837306e42d1437f829603340088021046e071cb0091ce829703342f1814b0c6218dc31f8921124a248c1869013122224b42a78710855f1b1c542414b829603340088021046e473c0e34247818a024c2f186bb107e) (q (ReplayFast.packedGroup 6 0x51ec26883fb0cce49cc6fe8251019a0cb421f81ab0b3e09fc14280d9081a015e077813908fa210c2448057199103be80a84d10cce0d444218489199203ac7e38da51bf50366077925d003502e635884fb1bfa10dc2de80b90cae495c1a5928b135102e66fe947b01720e7c4808283292210fc3cf811d26de034c92a890e81733f4c91e941508a602e405f890e81730ff4252400f918600bc358805d09f637f42ef927328f60944066832d001e10dc41387eb057a41b464680d906ea0e1c1c48399208206ac105929d0a16148c13f8285060602e40a58637093e12ac54295c0860702cc1b18785259e0c0c235d065204e37642c78fba860708ac1918303147a01ac51d420b805e51ec15e8dfd0bbe144c1df806d229218dc31f905100c22fe41058c0c81b30af4646805d0c2213ec2ef8251073e3f4c91e80a5208219b4a0a80412bf609fc14281d9123a25f406c8513077e01b4251846b0a7a05b67a4816d1bb114f6194822b04463e3c7af8fb11ead11ae81a914880db504c05c400f805e1ac402e947b00da0e24235800f247a0e1c42e44a3a2de43641f0914e891313441b1830f0f1645bc86c883b1c5911f62c192351f96115c6b78be70b162f7a1a8c4d10b0602e441f9234801f017403683890d6211ac0d5838709f649cc6fe947b04a20334196800f24221fac82080c30bfe1aa423e8513253a0d4413f8285056111f68ef811088d7495c98281410352004c8a643ad82e205ac6c742ef89a2425479b8dc702da0c3a158c4d1029602cc121c363061e1e2c84a81afa1b238b4383876c8297160c6df92348223134458f8139029e365c1879235212a41547c293451c59042e0d7925680db37f4a3d806d048a0a0c1cf923d09122172036d47b087e0d2c32b886e80af3f2c7ef402f805e0174066805700da230c186810b070e0e24143410b8776159c1cf8fd3247a0a1c158866f0222075c103905722a2464c8f18369215501b646186530759015e017805d019a015c359923e80af4ef48a383b9109e20bc3ff87fd100a218402b84eb0aee10bc4a98d151546052c8a58b2680af0ee402b8d211a46344c4c490cd06463e5a017c05d019a128c15e8251065a01b41c4810b061a09944cd81d903ae01e41a595fb04861d6c17782070ace0eec286850f22a2415c8c9917108d648243bc923b05b24bfc77495f523ae38cc3cc802e82170af44618207000a18142b383bb23c101b615e825102160c34132910100da0e1c1cc8ccb0d2a1a5c32185df209e081c2b383bb2386425c8eb853d0c7e11f229ecc011486079c569447da292424c1ff8cd280db099433881ab073e3f4c91e820307fa03fc19895112092081c2b383bb2386454482b919322e2475c774805b08fa0734036410b857a413c0858375071644343ff8861040e1dec68e8b2d1556348c29e88f68217230c15e904f02164434827820710a5042e88683bf021521be06980d110bb19b410e844b005216e4820484581ae05d49fc821c8947033442288c3075b0dfc251400fa786087422583ad0052005c0a3800e90a7214c8aa8f0f06964a7428948538ffe218441788050d4e57ec94e8513077e45242e4898928165612423c0050a31211602e86528913195c244834a8ca7159c4b04489abf6455221fd5ab2a1109ee6de827b01ae09141a58f0f06a615e213dc43f075d06be3538523137e15e206ec4eb00ba3b34b0288c301ba0c34609827b24be083caed824524620094009823721090376066805d09d63b34b02872f245e230c33383b9000a181442291cd01ba0dd41c383890db2194c43081af05ae301a06ec605000a230c33384eb2c0a36f484780dd24be3574ac440dd80b613acb02859b2be6167c8a981c103f239b404482d92136325c69391e51c7a11a4244817101ba3bb2422cc0f1a422cb429a8c9a908738ec872900b20b245d407289a6895712ac05c483f81d612cc7e384af1ade2f7a1bdd2c306f520f606184410986243a3f7c14f12621fbc06b4827860a0e5c14180412081208600286051f151fbe1c3948a8fd751ec35391550f3d1f966458afd17f51f86077834e8f8718140028567077613442d191d88f77190c0b747b7845605ba3d9c6cd0d9229923cfc6b10d4e1aac87c4657937e4c122ced2f31c5e0f7a1a6c3c715dd0c561e385ae84171ac41f5853900d60c54191820b069a434c13f91c8864b179415c41ef8bca4ecc7b1940282df17948af4083878a1674469405d80ba023400f80110042023c0668083186e07fc470821b046e04b66d59601027d020e02e80c90176024c04680230022020ca3d86b1012e13641ec84710259020e066805d02de27d4041899882df0174066816f12ed020e4f28539010625dc18c806b13a245ec72789c082df18dc36683191f2e27448bd89c11d1a0c9202ec1ef186e0174066879f061a50344d8838715ea1ecc32b833b06fe11fc6538b01025e137c0b747b3861a32cc5f88c87162618fc29a854319fe190c10e948113e6209a3cfc05d03de230c61b80cd221a00141b8c371000a44346838d03196619242a14535845614d22a1c54317e11d962f28bd886e31d941e383708ecb452436389b50a3a303a3b1c5331c99140628088088eb317943a9c63f15091cf611582a888731b443c0873d048331cc5ec8845160107be066805d048251ec18687630872) (ReplayFast.packedGroup 6 0xcb4939922f258614bc0158557026e24741ec916d00b219ac9c080c7019219ac795808d0002004401183d91bda00840478237007601b405b8cc91f5e427205bcd9301b63c8478580b71b2501b66f6892315fa25b202cc0bb00224b0c063801f0122473c22f80b9112100ae00780c728f60324015866b270202ec26c8011004208dc02c89f913d624b44ce89f10966191411590dc80b3003c0088021046e51ec0158f2b27ee02ec6f680c5003e017409b820311b6016417b86471152276c4b689910aa2236202cc05d001e02ec0628203003e004409b80c728f60324015866b27024b0c0478251019a0cb41cf828f0686404406c402b80560e2c4a3402b801e51ec06480c7012602448ac400f80ba003c015947b019a0164461806d2ae20ca406e812128f603f40938b2d16022c9c328816e81fb29e42f280ef954614d450a40dd95a6049c5214059805651ec066805d118627b40779571109e20bc3eb926100b251ec08e824102720f1ca274059819a0174007802b01de03f4a3d95711186037408881210456016207ed47b2ae2230c07e814904562f22090d47b118604820a4d47b024331cc855816e82230e1c1ba8319061a497ca3d88c302220d9c3be8777100e1e34814830d050e0484766819b06262fea088d47b118627b4186925f050e3b3408840fd861a51ec1cf81e301fa04e41b3877d0efe201c3a085c902420efc19d947d037d04e6a3d822b17b21d945f88c070a9a3eba07ec30d073e078c18c947b118627b492f80fd02220d9c3be877f100e1d0409092772a8632f2090d543160104461158bd91f9a2fec7e284e51f2503f613d8ecc81df00ac02e800f00db0c3492f806d070e211410087f280db0c3492f8dbd02ea211434a824509920d2c787804106a6053c2bc91b680a3066c814402b80a2017446180cd221a01b4a908837102e00ac07780fd024e2cb45788b2704d22b4a077c0cd00a24434461806d2a4220bc9308111023a03bc0909023048103be88680ee82230144066800f118601b4a90910d105e498406e80590222048611583671bd50446a90910d1509016602c8bfa80db0144066805d118601b407e87cb024627b408883bf2825044628986a30d4e1aac8aa90f880db0144066910d00ba230c08889ed105e498408e812100da09042a585f882430334886882f24c2047446382408223014446180cd000a44344f68847287a0af43f2822b00b327b45698c0f1d462f22028c00f24e6155c6fe85df00ba230c066805110664a0c36392d480a349cc2ab852f1bfa177c4618051180a312ca238c0500b1014693985570a5e37f42ef88c3022201441bf8c7d288d014635884fb1bfa230c413805082231ac427d8dfd1186209c46192730aae0a5c6fe85df00a20dfc02cd43d105e20441158bef17e653845e74051a4be1ac427d883d0fde24c400980d7046e0dea015caa3155629a455382691485003e007805d019a0164a3d87cb027600ac0888050823b321c5e88bf08223230ca3d830d0222177c7408697079e57146bb8cca822355c4077d147087242b42a18cb280b3003c066805d22fe0162028d2430ad2014205cd0171fcd01b6886882f289649841e3824080b31f2c09d92430ad2208202bc0c3088247d410e402b801e01748bf85632486033409d87cb00563cd402b84df09fe1f643c084430481015e5478cf903ce2c4a017c4471b6615ec35186ab137e0e941a7402b80ba003c8bf92430ac604ec06687cb005600bc028c33b087500be6d9887f0732076403c402b801e0174066917f0ac6490c09d87cb1186081c7c4400f805e1ac40078051071202e4015800f005e51ec028838b00ba312c1c486b109f637f412880cd065a03bc02b8e7107da0a14145801b0f3e148c02c81471385016628983bf00da0164051c0a302d6161a051cf0702c23cda02cc4d106c60c3c3c3916f21b23b947c2909525fa028a02bc38900ba06aca3d838b0d6249cc6fe8251019a0cb408880590512015c15880d9028e0fe202bc14f253a497402b405984a20174a3d927307160e240d5811109a2199c1c386b11bfa006c02c902f028e040c1fc84510939016602e8251019a0cb406c80590a25006e00d925d029d03be1cc8050805701441c4802f001e1ac401580b989d61f1c982402b801e00bc015805080af06ac00d80d880570174a3d92730d6213ec1c481ab00ae10dc2de838b070e37f400d802b0172142c0898ef1026d02e602e8251019a0cb405c80d880571ac4a3d83ed050a42f4021869d005503666cb8363246a1e149678149065211aa05cc6b1048e016613f879e80af10dc1c48387247a50541fe845308e203641e8850704fa17f40904051801e00bc358947b15da0174017800f01723b34017947b00ba003c05c84d10cce312c35884fb056637f49398251019a0cb402b839f10ea0a0c144828d292256ac21f811d01a6070422783fb00a204e409b802d01de160c91a806d128237143108fe9078a05c402c82dd1ba235d411587cc81df03bc0d781711c1637a46fa93b51b6d06be83d906f203a4ed483940ef89a2090a028c4d100a20efc03682ef075a0d8c187878b035d015ea3d84d10cce017435884fb056649cc6fe8251019a0cb491e8271089e0fec65b80ef038207640eb834b04fe0a14141805681df017435884fb056648f42278271196e))) (q (ReplayFast.packedGroup 6 0x106007802b00b200ec3588c370d86155c36085df0a5e046c05b8129008218fc8e8802f021504a61df8277078e3c4c609802f12f22dbc21783dc8083046c02081292a8a1412020ca1d0632010208dca2316b22cdc55b863f045617ca05bcaad156627fc1e3812b09be14047fd403b8056016405b803b01db003c00d8c370d621b0c29784df191a046c1e380ec823713f43ea8807112503b61ae8a3514b64dec18c92a280771ac40158c370d86155c36080b70bbe03b409c401b8d6230dc1c983910716099400d803a81db08a436584e506ba28e452f863f06324bca05bc6b100561b042ef86c30aae14bc007814509be046c00483c709fa1f5440380b701da4de208dc02b001e051435886c10d8630dc2ef85570a5e046c4bc8b6b143e2d5c18c84bc82370f1c08d87d50f9e201c3ed85c7292656cca6241458d621b042ef86c30aae14bc0078b7f16d21b2c1f584e516b20c6427c8f930c8616449c08b8882730d74543411d845250fa089c325173d044631b8422821318fc7ce40ed845608a405bc67b166d01e648b85d8806342cc268402b9186003c015803100f249cc35880970a5e37f42ef8609016e03b431f8acd17d64a645e140ed81da040e57d8c6d253232b2076cf9d01d903f640487d727dd03b61188b0d19022e045f594b307d614d4400880b07be33d4406876b22021764830825b036e0b2a05bc00f24e608c435880970a5e37f405b863f01fa03b456a8bcb25322fca07ecac9179e4a645dd40ed8a5e177c07683c70f561f7412f40ed812e559c880858b07d6434a05bc6b1012e37f42ef800f01da1b1c05b805e81db153c6fe40b79f3a322458a91b517e60c64721808302de01ac6808cdb0c86392467940798d62025c6fe85df1186532c114897929261b1c03c863f0b8216bc59b4079906a231c4038b66806300ac02c88c3006249cc0c4800f04621ac404b822902fe20a40c281f503c614bc6fe85df07320e7437b834b01da00ec1a78079023a0bcc69c872702421a5424f80fd20762c9405b40fd8c6218fc5674031801e00ac02c88c3006249cc11886b1012e05fc414818503c614bc6fe85df07320e7437b834b01da00ec1798d390d2a127c07e8c75207503f65c08b9305722db2018c8c324e6524c36386b102fe20a40fa81e30a5e0e641a580ed069e01e469c8727006218c408440b7998e345c15c8cfa8147289c50f8083144100c61158b3c805749cc02c802b0062003c07e80330ac100ee35880a2806737f4344868d061257cc0078231006608a41ae8dfd1ce24e04358800f065a00ec41480b718de0e5c92440b7a46a036c8328dd9216243648728fbb0492038c16d8481004a072c0d6902680771ac41a9801b0cae034c1c4923507f6409c6ec90b121b2434c85f83690816296a019c3091bfa39c400785df0d62044401988291b2e044c09b8397002a57da019c00f1bfa177c08892731ce208c4019868927021a3418895f30d620cb41a9801b0cae034c1c483fb016e479c01d82cd04fa142435683410206160c6e281711ba1040e0d781711bb102de21b8102806737f434493810d1a49cc73895f30a5e532c95a806d03ce00cc6cb814709d209f423b8be1016e3b6c228403380da532c95a81e727021ac41a9801b0cae034c0e08389298a0fec09c8d2b1b8e422483d9073212a426401990ef09160b6481c411193fe287450c8535145103f63588fd3247a0e6c22c80a3a4920d3a018c02b24e603f402c8561001e49cc1cf838b029208e44cd82310d62006c4149257035600c405c81110a12365c91a806d024100c611880a3006205120a4c08113aa5722018c2310062044c09b8045016641fc5a14145a46a27fc50e8a250336409a018cd970061028e03694c50272028c98a80b28273532c2c29492824342e41398dd8807708c401d8030823b3cf41398d8082173edc5994109a9965104a62410388a6243a020c06d1446359c4ff402b80b237f4358802b06121a2477b879f014a010206dce991bb100ee6d5816d15762b0c2c28ab8805701646fe80fd24e61584358800f13360e7c1c38845018600ac3cf810b1e9600ec25086290d0e040c98a8d9d0a2500ee02c826501fa266c35892730ac200ac08581ab073e1e7c7a58387108a19c4308800f04620cb481e87c51996040c05485fd028a05cc087803b00da036c018403b846204240b5817100763602084c2310212417c82e8db910b2416a084d2b5024e00ea018c231246a01b44ff90651e9206c4813402b80b209946fe910101fa266c1cf8387108a030c939856109ee003c11886b1218600ac19e8343022200540128029040a086463795f90a12141c89a807f03e6365c34390150296112c0368d2b21b211546ec8f4921a6432481380310746102c08487a881fb49cc0078fd3073203f2088d27d005503f635880ed0492493421f40ed804a0c743f040b98172036e7e88dcf1b9503667da90c88173099c12a826d1bb902dea65806d08ae08a449a8b7c80db08ac1148a1880bb051c1d540599bfa003c3044041872e189c77b8040807708c4a6592b503ce074c7998f2901da3c9a015c2492bba3e9a007c0cd00ba003c008801f005622bc4bb88e1026e049c046801101220084047821b125608dc6d58f3b1e1a26341b4839b1e7d00aea3d800f0192031c06280bb0046007c008805d04a2) (q (ReplayFast.packedGroup 6 0x56c2ef800f00be24cc49b8a4904da30c4040825a84db48944a2852f184a137c02f8ba904e62b6212dd52b1852088e0ff8f3082b7177c007805f06ae24cc49b8009186218dc32480812816096c82990a51002148437c8c108103192431b886110c6219440188110dfa414c87f85d70d020c8c111822d07e2020441884e70ea10486007826104da048443088670fa21ff40ad835704f6517c9c48c2484f73c040078357186230a48e08ad882b7178416b8a34824309b4362852f1e02098402f815b14f60484539945f140e29bc51a84df04e718eca24415b9e02003c02f8357186254ac614945f17522b64612863b02b509b6a78826100c21a6445542678c9247e4406826727b109a6324881f0b26218c19993d884cf0ccc2eb426184c2333c0078dba84c3098400482691986099c1368549196109b6a7885df0e2109a602f800f185a0c5c134826123ee1b1435185df17ae018411592f30b8a137c4058cb10f02529424642698aba09861308a7684cf0024668800f185a0de46384261801e0d5c616421586f2085212dc22b1751094e07b950c84930924123c00f048d09261af800f1b91091e617835516e10916ac98b5284870bfc5db414da32a3362040c2d104a6440a03fc08100fe02fc009814c8483003c0ee41a5834a47fc34742398c6e459a11ac2bd188a2edc11a8c6103d63194363863f045655b49bb42358ce22b9411a8c5718c218dc6d984dd09d6311409785311f42307a11ad125046a391c6d84235888e1324789847300924d942d94211927648ba107c35518ad034605f80d126ad082e70184071c0d081e34594728227044c5c44205810203ec4244203818242d20f9c533151907662df897f24d5075e55e8ab115722ab455a90ed155d074e1fd83f901860a8a02ec05d07f1072e1f58a7a837f0edca3941af892a19b20d6c22b1485064e0128013046d05ce0988649106505c696191df18d505b637f947282d71d1c39283ff02bf383c80d8e0f22363c6a038c64300e103b62c580ec829f0fac8d9414b87d63b5a0a4c3f507f20ed42bb410b87ea38a408541458bd619240af4139a62621d4a348298825b1b2c2c083e2819b14c42c080cc80b34c4c138805882532e8431d8b40824354ac53b411b9a42573c070410bab1611ba077cccb08e503b6a51898b2805036e1309116819b1384365856e818f13aca5d8210817717ac18f40b78a8a162c3a4825f1f22219c3ee87df096a129c74a86db0fa21fe432a8f950b4e04bc4e540b38b1602462d28f4f2815023e565863b02610236090826d04ce37ea019c0db1d323f8a00ec4c90949006e12d9172801f006c00780cd003a023c008801f011a240c11a835d045222bc01981ff025a238202cd02f03250076461801c8083514c2e5401d803a00cc00d800f019a01643b8958d046207fcb00804080b3006c00782e3003a033400d80332c0244341b840418c1651fc19d83d3219500ce007801b0ee200ca01dc8690db500de8d582a1100218643c6864326fe4f7a019c01b001e033446180331a3a0abc6004033918600dc4f6958d007618fc5698bc917e20c64019403bab1a50f201bc8c32b1a08c401b8c0f0c7e182c020403793da5634118803709d600ecab8943c807727b46d988fd0a3100deaf2860b21c500ce29882a8805f04bc5c3402b97e204bc569401d801e006c00e80cd005600bc1ae85fb14f100be5168b41158208ac31f8127005e2e949c082650c862e745b182a112860d9a017c6c70da21e041b38b6280570074007801b019a00ac1ae8229148600bc555826501de29a2017c63f079500ae5a08ac1055e2e941328b9d0a6a2d8a00ec0cd00360074019801b06ba033452185f70c6e00ac55593810c8600ea015c5f70d8e18dc542401d801e033400d801d168208c4171822b0c1e2dc46ff90e0803b007402c80cd003614bc1ae8229151e29a418c802f078e359c50a401d819a006c02c802b005e00cc2fb800f06ba08a4307823114860be485d8fd91ac63ffc6ed81f10e164e1400e8ea70402436c8338417006e432a02cc01b001e03345d082e30c1e003c00d80cd0c6e08c45a0822b00833514542403b86ba290c53482f904d64df2019c35d154d00be1ae8a788057159c00dc02f001e006c11a802b186e37b406480c70176024c0468023003e004404880211bfa01f491783d90066016412480b90d121a347ee847104522f842e288090fae3f0c4c7898505aa2602019cded11f223cc1e393ef0faa201c7fd88e6805f2a24015c01b005600bc35886c30aae00cc062801f090e031c0498021001e016407682490c0215da017d273005e1582019c35d113100be015800f003608d405d8011257e032406380c500421ac448e8059049220a421f80b91b9a0e6c019402b8036003c00880c9018a008c00f92730056121c2ab813b22da23cc91783d911f20f1c034402b8036003c43e88eb24e614bc01588f9025623cc1e387750456239a015c8ff10fa02ec00892bf0192031c062917b11f624742c082030165006e358802b0d820164020803b0d86155c61b800f003602dc00782310bbe00bc1ae83d3027608c4036926300ce3d047ce891a805f003c2648c13005e39b434495c50f8a083c17980b8816f177c007823104520d7451c8a5f141629bc31f853502de2a2c321802f0e5a0f4c53e806721e9) (ReplayFast.packedGroup 6 0x52c4a3742698296162c09c81630d8a14bc363800f0bca0fac33b82691cde074c8e44269a9ba2b8a0b1c24102c606b6007863f176d058e0078bb702961b1c115943d0bca033a0b0c235189d052e0078161048206b44ab816302960c3460f82c318ba08acab88139019e550c721827c835b003c0b0824101d631843e1800f176e08ac33c8c5d047208d43658c4e82c7003c90c8c6482c3003c780814b02c2318c2f086370d821a8c6188083017612cc61d8c5f1b660afc6284161801e3c045dc863f186251943db414b82720574780835d04d104e60078139001e03ac5288f0114b2162c524814b14aa12cc394414b801e29247808a5901d629442c5910b059d04e60ee8a5681d7003c07582410272295c78086c528be2964524852f149a0fac26f83c71e7249442cb87d50f9e1ec440987db0a56179420e88c508521cd42ec4139848203ac09c8a151e021b14a2f86c1142e281c2978a0b0d460fac0a581ef078e284479c85911b6628320a5c0eb0272090450a8a0728be282c0a28a08827303ac09c814b28be05845368a7d24c61794242416182961b14297945f01d60c5c0b0816314821cf454641638f721324a1a4161829603aca2f867101023c040b08a39152218ec32487b682c319c43788080829703ac120813915060c7c7028aa7062e06b40a5816102c62a5c365829989ca56020b1ca43224a29a455185e10a6905865218aab154e1b1c31b8317087a4984402832b024629e42fc8ffb077e3af454b82c914d1052e12080eb063e381455387cb110904e612080eb0272290ca2f8a3514720516a8f87d5100e234a09cc455048203ac0b18139028a052c553830d0142115453c83c502c21a5c26793a325f243d20b0c2991ed6484c7678d7308223b9c8ff8ec68297058c22a8139028a028412080eb02c229e402e85eb0295051622a8163027219040508f0128be04ec0008833052e1b1c19481450d8a14bca2f816301421154075800f195229bc54683eb1cde499c4dd81d31cd63a7c19b934d1d55058e19186c70c82090407583551b86058a191c24101d60d54122ca2d1e0228ba0b1ca2d28be287ca8f8a2282c31f2c6cf415d86ba003c9e38244824b003c1b38c1e81d70d841ab815d04fa049c092813b001e2684617856507d603ac7bc412582ba09f40078357024e30bc02e83eb068205741ab800f185e0fac2a0832300ba265c0b0850b02c639bc3a28c610b5a17ac0924163a64248ec2d941619fe2058c0b08e1f2476421a191c35702ba003c9e3835d16a509f61ab800f06c22b920aec00f28be04ec1ab815d15b22b741f5812b01d60d020aec00f1e02517c09d8357067a049c36286c106460d0c351852f07d603ac7be85eb1886318c26f91690f9e1f643ed87432b6614ac62681611fe903ae007958b03a638a41fd83f920e20354069802902a6093c075827d02c6057420a8d848647517c1ab833d0d821a8c362852f1e02003c1ae8b4b16aa135c1f584df0f9e1f643ed87432b6614ac1918b4c868f003c1ae8b2e868704ec0078e6f03a60fac1a0c5e51ef90cf609d800f01020a5c1ae8b4717520c3473787b907da3634611432d8f9e47e43ea88130bd6192436c83330bb50c8e0b08579032a0fda18fc00f278e193c52b431d801e50ca189c69524d60cc426286ec860739bc17c80fb0d2d0bfe11880b885f351746be86031cde1a8c2b092c310b6059a177c5330cf50b6e3248ae285b3318c3228c5e806f2fac16c8037057a33da16cc6cd190100de0078c3f006e0d6467c403785b2320401b8cf5001e0c344dc8d7d28ba180c3508e6f29e61a5c28b80fb03920fec6568561108a0fac0c4861303be2c349898724806f003c61f803711ea33ea16cc2d9001e30fa16cc355170100de01b826505b22e041aa8c3e85b351c40ee8cf8806f00dca38824119f100de5c0803706be33e201bccf5044a3c042ef8355187e00dc64042cd99f633dc5f586c7057b08ac11c42b7abd254c42bc42b38b423f3a10ac63505420c6c10a420f841e2e5a158c637106d0a8e0138b1f1d7a112a14bc91b14de049c57b4281956e049c511405b8a6643a2006c05b0116003210fc21f050109a6007835716a905a6233920902d2134483c83d3163e265477140038cce0bcc38f800284173824134820a85132b940978c44850f04bc020427d9b5a09f46cd85cf1b5d09f6210841b1fc9056600a815884db39444e64269883e103c8c1425b9f320f3211fc00f001508b62cf88ba82b708c45608b411a662dea040c081013f003c04f40cf801e22b400780cf185d0486007895081030984090815b0bbe017c0408317047e08b412d8a730aae00245378a7b09be09a212dc1210bbe098402f855d0ab632b426f800904b508b6040815b045a002453d855b0d323c0a116c5df00be08b211fc12104da098404085df047d09ee1308061068d08fe912805f0c6e08b411f8801291a137c2728cb5197e2d2478c423fa44a1c64829422d8c6e0d5418b858b2a561924133867704d21ca443188011046137c25884b910222bbc82986810bae08ac116823f056d09b636186a3244a0984090808102b6177c136827d04f629ea13ec6c30d46489409085df04c25804663827b84ce200469e426d84c209b403088aa84db4894130812101020c5c2ef805f09be096e13485df00be018438c92f28103))))) (q (q (q (ReplayFast.packedGroup 6 0x146c051822714ce069c8be86f10376297a1c5c0830145089e0d3947107161ecc122806d044e28ca1c5c2a5034d0dfe1aa806c84bf541c22642458bca028a0d3ca69001e0f6a0bcc355148d03f605180cf148240d40bc8a3901fa0f1c2fa85c282f3028c0678a410bea40d42ab927314620c5c0bc88010b860efc77041798bea2034a708a4502b628ec3659586819f03ac301806d001e0d5451840a386f609840518a75019e04840b1c60302c5028e09080cf001e0204004945d1afa29243018a7b0d460c5c0a580eb0c6219442b08a351d2a08aca5f886280db05740bc852f00da1b1c12f406d8146069c0368a2311422882051c1790a5e4f52036c1a702f214bc0e285e501460fac51089ff00ba2864036823112e224520bcc17907220e940d38a2113fe569c051837f143201b411889711c3905e61c886b70bbe09142ef814b0d8e177c0bc81a714423ef4a374179834e288431e807102f228bc1c886c7106e20bc40887ff10c20e2c36386b1143652342f0940b0a4243fa1c5c39102f228bc0d38a210c7a1b1c4178805074a0ca41c586c082f30e4435b83a5034e288431e86d3065209141c5817914390e960d381c5001e286c18b8a2111a6202c3c0806d06550e2e31e85df0716172a0d3ca19143a08ac31f8241145a0e9451786af06320f2c51383cd00e251ac3c8881b0646069c51443cd8d9a18fc3578f010bbe146c0e243cb86321b34115815b144a13941e5958100e10f2e4ff815b144a066c3578a8110fa237c4c18a29201a569c09d918a874b1b1c50c806d0c7e20bc402954303890e461208a2c87170f140e2437f8aae028a12fd225145d01c61c88b95074a048c1c5800f16a20dfc1e68b850ff60f2c7ca853109be1f3c3ed826107f2016c1f5825f0b4214ac5d1833700e207642689112879b0e2c1bf8b3f128a53c45d185df055d0f2e1c88b95074a048c5c28f950a621f443fb83cb27e62e8a1e5cb85074a0e44912818504c201c45bb8b7909a21f8c1e19080874b0c745d0800f16a20e941ab83cb14550e961c58b8507222e541308abf025e3e543ea87b1079a3c0403885df16f20f0c8f64071957e2e145b08261167e01c41d28b9a80e31abc1c88b95025e3e543e7878d0faa204c15093df001e0dd47808b510dc2177c1998070874b2e141c88b95157e04bc7ca87cf0fb6137c130854524ea16044a383a517190f365c28391172a2afc0978f950f9e1f6c130825f17450dfe1bf8a2a8797156c76f407f830201fa1c9c0d307250ed60ad8986808b01147ae43b38d9229c21d6c6c71ac90eae31c8684874719048d0439381aa35aa1c8c37f145607fc798838b863a2e821c4c12729a90dfe1ab800f16a10dee3388080838b09241bd81c50aba04820e2c00916e62db4559837f16d204bc1bd852f11da23c402f8de109be511c7a28f950f9e1f448fc87db0fee1b5c29485a70b4a26dc17081c503d219cc9ba845523a10dfe1bd82490ab604821bdc2490d8a177c02f837b12f250f21bdc63f16650dc6378803686d31b2c21e435b8d9a09621a6c00f24410c8e49c92272bd90a8e007835518c1096612c835b1921096612c834d05461b141918608869b003c1a6435b801e0d6a191c5df0c06323c636863706461abc64994e10d8e259a1adc35918310d3660c835b18320d341ac8c90869b180c36282a304b10c8e36182a38ab60da463680370d7a0c8c3ea8807069a0a8a12bc3c704ad0d36a2e834d191d0da62ad803718da37f47808c1906d21f3c9f7436999261b1c01b84df29190d6e1aa8b5c864731b415bd3ef006d096612c8a628547003c5ae8355183109660078357183108066758eec838f301c3228c0a82b740441ad815b03f21afc10080d7128e1b9433081ff0b3618140a5415b86b6230c2d885b3038e51cc36f92810dca1a8c1c789d7071a15dc0d481411262133c08080fb01ea056c1518564838f0dc405f83af018216cc267814912621e7407a80fb06d21a942d8852f118600240ad82b7250e04ec19183d30d5a15d46cb8f150cf6282a0adc55d000a18146b8824d0462071c12c815a86e30da41ad869e86d316cc1ad90110d1604040e78993224a13521adc0d306b616cc24883ae86b7034c1d78499135d0d460078956869f08ac5db434b8c8a2a921a1c5f51ca90d0601a8552867f197c3a540838bca020a19ec4d11a610c8e35785648607003c18140e986aa313a071c0e31b8203a46fb40e381ca038c83a429787d60a5a18fc6e3067e1ab2181cb9d06aa31720aec15d063d0be61cf82cf801e0e52164c3eb16e10a76a51898b076509a6114822b165d085636384df2abd05760ab815c829704e4075814b06ae003ca738a9e829704e40758f0106ae2a840a5837914c5052e075813906ae3c045508355144e052c1348a9b147a0854531426982720d5c07586c10d8a29cc1f5852f0d460d545138f011542058c54e93d90bd6218c43287df0dfa1d7c14e8a931b6629fa0b1c6c10d4203ac007830d1cde1a5c28b80fb05f2134a0a5c6430c923a0454e413981d6003c09c814b06c2315c075800f02963c0462c86c71762232431f943d0bca30a20a5c163029618fc09c80eb001e0d1c1ad8bab061a0c0a0a5c14b0b1604e40b186c50a5e1b1c007826906ba537455742bf801e0d745a3426982c61b140a5852f0d8e003c13480811752) (q (ReplayFast.packedGroup 6 0x5704625903081fb0e6439040db84b60202027c0db163d0116071806f02de1b140228253247605f41428f51066e3c12022c6c500de065c00f958b01c60c5c338816f244a49cc140839f26064a3426c950d050a020402284b3009b22546014045a376476c2e99122803f007c037958b01c605bc912927328ce013c0268997026e00940228ff1066a0cdc8c283072229013e7bc804586ae072a00fc06f0d861a8c912801f009e519cad2848d026e00943bc401fa8ce1b0c35086a30d8a19c403786092b16038c91292732b4a09ec2468af308b601142d88137003e00942ef923b035e1c7c127828305e6189c07e81650a822f6a07eca1701fa291429a8aa4835f07e4338828f0b3e130c906883d010238c41ab834a81c718dc912927302de1b142ef80e307be3082071c22b177101be36186a3244a49cc03780e3186214343788c46831f143462340e38ce202041f5864900de49cc1a18227070a0f1c2c88baf1e322eb2037c6c50d861a8c03783170bbe48949398671010212cc29c83eb01c646ec1fc83fb052e009c069912302aa0cdc7fe40e387d614e42cd8e2909a2466428683c7017501be338816f0d861a8c1aa808106ae038c037850d006e0fac19680e4821f1b1c13382b081cb14cca31406fa4e61b14361835506ae01bc0b786a30a1a519c1ab8671010204ec03689bb03a60a141f58f4d066e3bfa071c06f0ce202040b786c30d464894286837128ce04ec0e995a503963de2037c671010205bc36186a10d461b14912927300de0f3432686490c8a038c1fa83f91c520fec14b8027002e034c6f38155066e36a407282db1cbd0396288818f2b49038e04083cd056a038c0d783330ba638046a4810f1ed220e47bc40e38e3e182413f828301ca0fac6e98df71bde361c1f0897d01c50396141827f079e0ea4207840501ca44ec1f090c6879f09fc14183a901ca0f3c20c913707c243021e7d14307c2434215ac081079e06bc38f83eb07e20f6c8a18ff1066a38042df827f05060ad486843f18102368c6c383351c020c1c00a80251cbe0e640c843db8e3e106420791371fc20cd470085bf04fe0a0c86082b5856a0ea21e7c3370ba63fc46d184191fc106be71a8ddf0832103c882406f810205bc36186a3244a49cc83890a300de06bc24a82f505d20bcc26c839f1c021434a338335066604ec4ee8ef4879b0f341e791c7235e101471b43cf879e467c2078e18879f100420c8e24879b0fe471483fb052e009c0698de702aa0cdc7f590070826400a16dd4670c4a345a14bc3f907f600a48874281873e4c0c9e1420584461b14301820484f749cca338eae82df1b141408d7d052e0b6c09185df0d861a8c912831702de0f34287803704f602ee1e78d05017634040358db319e50f3e11980ed19fa36cc0358cee879b05bc1408d7d052e48941ed83cc84f709ec65a43cd806e02041e582330106336a1e5c08319ad05be09186c30d46143c1408d7d244a0204194946702e64a0c0b74281852e0b6c36186a30d8a48941ed83cb079a0a0418b8223038a00dc2ef80ed1706020c0358b751b662dfa1e6c35505b50f2e1aa8b88852f0b6c9128297025e0f2c1aa8ac287970a5c09792251afa2c0c3788b2a852f137c1e586c709ee0b6c36285df244a0c5c0958355079a35f4a338173052e13e21e6c22300d90f2e1e5812f05b60f341e7835503890f3e09782db062a0d5402943cd9afa098418a8b2087970b6c912812f062e0f2c1aa92948797137c363952b1062218216dc3cf079a49cc1e5812f05b62b641eec22715890f2e1ed83cf0d8e1b142ef927307950f6e36186a32af1095e12b87d4879b048c76f86c5079e177c93983cd0d8a180c1e786c724e60f460978aaf15b2137c1f5853304ae1e9c18c87f0879f4894361812324e61a8c573812f0a1e311a1e6c6c707971d4c5d642138bc2179413041fd83fa132c10941db83b616ca173c69301ae1b841738694874f0f1c5a543a59f82174c7f74391801e2d3a1c5cab5095a2aea1bfc04f272d0a766148b4f0bf60d74528855b012e1a8c287812317620964122c63f07bd06ee0ee8c57037631542f08637048a3164912825907be2b7c093812f14a2156c01b42458d8e08e20ddc1dd18ae180c5d8863f18521eec74041a783ba2eda0bcc539074d036e012801f15f24ea2048c179034e036c35e86b1148e0244533837f28ca0e2a07ec245037629ac07e81a701b61ac412c858b0d4208ec38f829d14ca189c3218e951316175a06dc0db071706ec53580fd04b2162c849863f1465089e31f87b681b7089c32181a70122299c06d87f710060e441c586908723089c0488a67034e036c1c8868d0d810e463fb8803034e024453386430d1e0e2e301806d26f628ca06dca5d0c8606ec535865114ca0e2c0bc852f01fa09642d2849f0122299c0d3864314ba1a3c301806d037629ac3288a650d2a3bdc738838b2576028c1fc83eb01b638821c5c0fd04b206ec53585851c922982113c0fd071609620bcc17914ce024607e8259014612cc11381bb14d614e4048422781fa09640dd858b14d505e60d386c5034e180c036927302f103f60dd8a6b0d8e09143a980fd034d06ee0dd8259034e089c4c18a5e844f069c35782ef014506ee1138a670376299431787b3034e1abc122851b014506ee1138a670c6e069c35782450146) (ReplayFast.packedGroup 6 0x3924343890f017e21fa0bec231010e0214007816502fa1d6c0c784eb07a6065c73e8e75255a39ca0cbc4f30d4e1bbc2ba819d0c4a1a241cf418f814a0c2410193d082fb08c4043808b010a022473b8eb71d360d4c2ba82691cca238c19b8ea882cb09c443a801f015d04860458089024227a412c89d9274e1e4c40e861c8243022c04481211c3625aa090c121010e022438b41218006021c0428e61274e1e543a0875d0712559c2ad88810c6a229a089c0e513fa1b1c49481130da21dac09041138c7e24a2072c11301ca04de4ba93a70f261da44948121810a022433a40e5826e05940728121031e04da072c1970d5e021c042809701ca4e9c3ca87410eba003c49e40e58d5e025c043808501c905960cb86af010e02141ab817d012e05949d380e592be04bc3ae926d01c90596042808902c905f6042808902fa222a0cbc8c1031f0214044817da74e05963c987690ce904de45c8087026e251444089090e460e2209bc087010a05940de81370e7d05960978918826f1f4c0438085037a1cec3c693a701c90486027888a81cb256c072895e8227278c48f88d5000614bc1158113010e021401b812f0eba505c39f4113928a013c451411181aa136a07bc0fb01ee441c00f40fd80222052071c3870ee5013e1ab804e80df3afc3d7404f80de04440ab813900de059430180fd024e177c007804f183a038c1158ba6809f059403781370256003c090806f02ae013c297813902ca180c07e81270bbe003c0f386cd02fa18dc089417d8d9a503cac783de82cb055c07e81270272177c1ae800f168a0d1c1348244826f03f4037835d001e04440be8137168a2d2c26b84df0df21f3a09bc12702ae04e40078603031e2cc40b281371885063e0ab804f0a5e049c09c85df001e18dc0c78c1507be08ac5d6418f878e3a24399417d82ae01bc0b7c561009d04ae2ab80028223055c09c82bf0c06020207ec06f06ba003c07e8aaf0222055c09c860301020594027852f0aae05bc09583c7199905be0078adc82cb003c0018c630a5e1af42ab867b188504460ab81390c060204007811100062cc42ab8c43025604de1e382148223192400783dc81fb003c08880fd024323240dd40fd82ae01bc08880fd0272180c040800f15c608cc57341138ea62ed2088c35d001e2aba07ec35d001e2abc03786af02ae04e42ef800f0c06020456b8adf02222b8a076c6370a3501be13e815706c2049c00781390bbe01bc1a7863f07be307a071c637287a1a6c44240bb8372374420b8ff880f348ec289406f84820d42026c6cb1de501169b1812702562b72001c06f009e0134001922504c20114299853901c50116001804d0d8a098403c831700de013c2ef86c30d4648940229467006e02ec1e540e3a8ce0b32022c003009a098403c8317008a0f1c06dcd530ec501e6037804d008a000c36186a1244a49cc6318c4304c20fac29983c703de466462d83f520e21892037c0451dc1013e02286c30d461434001804d04c249cc037804f06ae07ca037c003009a0984022816f24e604ec7b79019078e555a027ca550a6e310a026c0450d861a8c026806f009e14341b2404f80de013c114804d0d8a180c022816f0d861a8c2868205027608c47a08d8108320482037c04f045201343628603008a05bc36186a30a1a04ec1188f46809f0134362860300da05bc02281c50d861a8c2a0835724e6143409d823104d23d1a026c6c30d46011411186c50c0605bc2ef922524e60134118804f00de01e4157937b10121f5c1aa8c3127de063a03cc229244a0d545d48bb90b1614e486f406f80de4dec1aa8bb080df08a440487d706aa30a414e82b6809f180c2ef806f062e013ca658b3b065618fca69404f8c06071418b804f0bbe0abc30181c5010601ac59a8db31671013e5cc808300d62df46d98b90809b1b0c35180450d8a180c2ef922524e6013402780790a1a044a03cc04f24e6489436186c50bbe180c11186a3008a013403c8b9303de143401b40798c06177c15780ed167901be30185df165e0abc5aa404fa4e6489436186c50bbe180c3518045009a08a41aa804f18be0ae40c7404f855e50fc5d9404d838a01341aa8c2a809b08a431890cd100e0d549ce8c30808b000c0b786c50bbe49cc0268045176a18fc11583df18390116362958b24e648943018045009a0efc0b785df046209a42e38801101620343c083670bbe30445a283eb00f101361df816f0d8a177c9129273062e0d5c1aa804d0c0601140368223009e47ecad6806f038a08aca659493010614e41f5858b06822cd2026c317077e05bc36285df009a01bea2a85c6809b000c362826106ae0c5c1df85df0d861a84912822b181a2904363946717fe162c29c8f93229240dc6028db109ca2fe2001c00300de0efc31b86b915dd01160cb82532a1a007e946839e8007038c912801f0006556c912867101c601bcac5801f0006020436186a309660fac29c91bb09a2119c1ab8577246a470a001c00306f614e4071801f244a05bc18b804c8007007c037958b01c619c43629273008a000c74b9343073e4dbc6b1828301b60204199820a8007011400f80e300de0efc36285df244a078c0018355038a2e6425983e9095216aa001c1f503c619c436186a10d8a4894939804f23f60554ad680fd0e3e09fc14180030c4e4c7477c8eb91806))) (q (ReplayFast.packedGroup 6 0x17ec0d68f9c8037065c007852f0036177c046855b0aba0d5402d8037185208a41e393ef0faa201c2e3405b8bbe003c365805b02131d4c5d4405b801e016c03583191829016e00785810d96094402d87dd0fa20f448c0408d8a5e065c128800f06aa0d7c124808d0396044c2c084e515ca49d4a6b9296811b0944124835f06aa006c2ef800f0ab231141148109176d006e128824100365634123800f06aa06b42fd81e704a2090400d82470bf6003c1288241041e563411881970b02438a00dc197001e157478081bb04a2003c00d85bf26c2092c9b8839f110602320f3c5591f3a31120e7c5bf26e20e7a0e5c00f069a315a0ddc3550b22533200dc1bb04c6095400d90e2837744a4137827904ea429c6f4922321ed065e1aa800f02ba0d7c627415d801e000c04b8121184e013c527855d0ab6312418a8c3c816f021405b401b9fe644a4911801a812f1b4c072815d0da6039418886af28ba230c0ec817d0bca531404b80fb10aa06ec0e7409783961abc54086d301ca517446181d902fa1794a6282310006441c0cb8097039e20240dd87d7007a061c9f78dab1615073e8668bf726f62e2a0cbc1cb0d5e2a0436980e528ba073c46181d9046205f47dc81e7007a36743e2931502d6065a0f3c0b9009e28920e7c1cb0d5e1b4c072913d1e01072e36986af01ca5174a6282310006230c0ec92e50016267c05c8b3916b62d3431f927928d61e4440d832306ae2e2c4a38a2503f6118a0ddc23101722e2c59c8ab91c862d6a0dcc1df128d06be29c8856832f2c5c0418b048323013c543418f839e51ca072c18f03220394378817c8323063c0be8cef17f20f1c00185e51ff614bc40487d710e22c6a072c0e518fd063e027818f032228ec115917d047106464a28120831f06442ad818e83234894090418f809e2a520bec00902410576a0089d7128d04a65438357187904860ae8cbe81f30fac0908b9101f204a4679415d82422e44007835518a104a612b93ee8243057468881291a260484001855b0de233ca0aec1210252344c07c90fd28f633cc62883c7062e32347264129801e08ba090c04f153103e607c852f0a7e49cc68940f981f2077468940f98a5e000a063c24116a500ce01980c7128e05f4074800f02ba160410740e981d22e3a019c947024205f407c800f02ba083c063800b02261b944bf8129031e358c7ff82e92c3e08c4019418f873e078c0c74129971e2b040948e52831f413c00780e906aa2edc572863b08f6083421884dd024652f4144415d928e04840ae800f03fe0e7c0058d630dca073c2d9417d8242251c0ae80c7063a05f40ff85e906be003c1ac8b2f182e18ec2b8871482fb048418e80c7001e0d341af853b0bd21aec4208359169a0da459741218482251c0ae800f001604840b2c1190c2621ea090c00f26e2003c4a3815d0242083c063811302ca2e3c5a988cb158105964a38113018e413c0ae800f0242083c07484e50b02003cac6823102ca2edc18c85e70c7e4bca0b2c23d214d04860ff88bd073d03a600780e882330c449444113801e307c1aa8b6281f30a8c03840c78226182407c80c703ea08fc0fd81130d260456935860a822703e408980c71e0207ec0ad855f0232543c08a4119801e1e24325833923f504563b882412b1a4382089c0c701f225140898e1309d6003c372897f0af23fb40078771048208c413681f116a5044e0fd917b03da1b8419f860c81f3251c0ae40c782b6013c00780f902ba028c03680031e021abc935839f06aa1584738897f0d120edc5288a55018e401207cc12102b6003c1cf86e501f23c042af811281f303e4007800b073e04840ad92c7076e45143449071017e02049a181150abe1af40b2818b1fda05542be802500260464278861f1ddd0596007875706721fec7ed800f026d045600784f32baa062c08a95ad026f02ec6d0826881f30e7c090815b01f204dc2af95991e0104de1cf800f0227523c0894121801e0e7c275815b0dca15e40a483b71fda044c09080f90e1a328a090c18b0a16050405f914522c9044e2bc8fed03224cf40c640e58d9a18dc007804f150e077467880030aba32ac01b85e1046633cc357851a8117013c044ca4301221b343ac80a2810b003c0ee8084810f16048f784e507d614e4a6c4085811204dc00185570aba02140278896810b000c297855d010a013c43b4085810a1cfc3e9812f28c5021604380850eb9022607280890226273c04591ef0112039408987ed0f2e4e9c4ba4113810e044c090804f24b21fb43cb93a711150486089804f1139044e0018087010a156c08989b312c64e9c3ca87410eba233a089c0030ab6044c3f68797274e044c3f487df12be256c2c0805a8227022c8f740e58112021c04589c509ca15cc3f682590f2e4e9a044c0e502260224001852f024209644bd86c702ca05f44af855b1116162ca6e88c082fb021c0428d3b1181059631d890882434e9c3c686cd05620226090816513ee277c4b78089001e253a044c08701120c6c1bc837300771e5c01d416582fa37f40c786c102ca440435094f30372065c22481ae83730934334830d1c5506be0438085011206e40d78e751d521bbcb108ca50d1d06e60cb808501123aecb108200835f02142e785d11db2188c4a64197811602149ed8eac831f52246d9417d8006180c35e817d088e) (q (ReplayFast.packedGroup 6 0x550c00440b797f602dc68686d302fa089464540b782920c345fd822b0c7e0c5c32c821d220e0b0c8278c8b2412177c2ce4097816e000c04b855d0a5e03940278a0d149e2a5418b82a90456033a072c003012e155c2ae8190816f000c04b855d0aae04a404b867101ca137c001852f0aba1b1c0278a0d04e628ea04bc1bb011a002405b809702421b1c2f2875317d102de04b8121037603e400483c702ae05740e288cd016d0716097809702420c5c10a40f9837602340048b17189200dc18b812f012e0f1c10a80f8837706ec04b8120837700240278a3b0bca0aba0b0c55915f216ec01280151d1607f41be8665040a035a053c2d1014d047607d8495117d040e20b80088147102c004409f8842002203bc411001101861e3800880bf0904ac640098036027c001852f0012071403b8bdb037602342ae8bcf17a6137c02f860328f651bc5d482fd1775017e13081c500ee24340048bdb00be018410980818c920a4c2ee93911d06424c408882503aa175c34082dd023901de040804f0146027c001855d011a14bc004805f0c0651eca2e830d1d0239bc3518697045652c40c48077093e125408187f7073e56fc2d295db1b66160a076c0db01da0bbc00441458456301a076c24119fe00dc06d8f010012177c64188c3188203b467e9471296d042e33184da81b709043578161019a1a8408586590c4a036c2649477088244c430581f71059036e35780cd02b6058408586a10cb218941fa86b32bae036c004833b07a60fac6a792510f9e52340a28c3882171abc06d8009000a042c19d908d08fd042e357800907d6001490e80db0216443411983bf07d63564299951284670f1c8ce416184661abc06680db001248740028161046e130c2658e2913ae08e42b286e50742503211cc5332a6508de06686af27c908ce06686af02c213248c68ca119da51fa0b0c6b30482002435780cd02b653f4aeb80db29da0cec0b085e5259a0c9c7ce416182b60904a7e83c70bca140c33e87cf291a17ba06dc6af048203340ad8cf10d663114026880117e218fc11595431965033612080cd01b608cc357816119fe321c5f88b13196608962f2853482c3033406d82330d5e451c0b08317044a45ac7264161819a036c2b586af0d66311411c8160846b0c648cb40db8d5e1acc06d8c4518ae1abc3598c390d5e1acc16a87cf1392307a06dc6af01b600dc18b8225230e0d6c72640db8d5e036c66c80831965036e3578317044a157c1e980090676036a0a7cb292b0a0aa2066c0cd0d5e08943598235188a315c6278c390b02053c6174235819a1abc3698237046a05f40418cdc846b08d411bc0cd0d5e575c11280371a16337c36583172bc64a7a066c6af019a08dc01b8d15064a331211bc6af019a08dc3598c4518ba08e61928c2e846f0c5c35780cd29fa575cab187d7001201ac9f78cf0819b033435786b3046e34646308d0f062e01ac1304237846e1abcaeb82250d661a8432c855f0012189421783f507d608f46ab823918ad08f61f580871aae313c11cc3c7062e4a7a11bc6af0d6600dc6228cf1046b0c5c0358008819b1abc35980cd006e3114678831700d632ca066c6af2bae1acc36986f102fa1b2c0668c5718020c5c48340cd8c6e0332119c6a31b6508be365883484533964927416182c23172112c6af2a1d053614f814c841f23bc5f6420d8732251a105c3a5200508161558fdc84033264ac283de83f31a1c0f641ef893207ba05ac559016a14320f9c28d073d07be4d1845283db1b8419886ec83cf008400882368397064c0d441ad8d8e06b2036c04f003601b20ddc04f014506b63ff946e832f1bb41cf4149871a19843724085810a252a08ec08512b1044e04284be8213389c12c40f799ca2f941508c7a8173315c29c8c2e80b70bc4172839e8037006c1af805a803708a40848009244a09444a3835506ba003c08e81d9003602e42ab829d0106292c3e2839705fd02e60078a470632489429781131499006e007825103b2251c1c786af011a006c086823113ae0e5c05c803d01f603dc03983af13464f3c226411d821208a40048f010bbe489429786af06aa003c08e808d23ee065c0a48c4322563e720cbc0372b521e0c56f41498c6e21442118c14823b042412882291e02177c912852f0d5e0d541ae800f148e29543668637023a29342ab851b053904760078a470632044e1e38d67140504261aa800f023a02340848c47186208a42fd85471f3904261aa800f0d8e044c2f38108822717c4089811d011a0d541ae86c7001e1d4c48280b7175904761aa835d001e04e452c85df0d8e1d4c518411386aa0d74007811300362944001835506ba003c2ae80eb0aae177c5268a4904523e7431b8a550c7e033a089c35506ba003c0898a5914a2003c1aa835d000629242ab8a4d0d8e0944518822502920fac1e8823102763d0a089c00306aa003c046855d006e2ec41128355001e000c29795a905522b7a01dc03b27bd016e007835506ba295c02d801a811b156c001405b84a2091c1aa805b001e08a42fd811d18ba08d461c83c51409016e366811280370d5400d800304a2003c120824700b614e4299820f2c02311202dc2510036000c120800f048e17ec02d8c452c02006c00182510482065c007820f0b02478400d800304a2182a02dc2510036000c1208229048e) (ReplayFast.packedGroup 6 0x1c0a28659016a01ac42a86a111d21894a40814919720972035c007028a404c32c80b5003a0c34a4081490662131410e882d10aa118c90486a3019a184ca804007801203dc01080df01ba02d40038273003a0a641868115077e022c2f2806b012e13ac75e85b5010504562f2801d05320c340d785c281ef008406f80dd016a0c341288671045600242f2954310161e041958123019e09bc37384dd0a1e144c29783bf10ad033e29a82f3019e094a06fc0df01ba002406d822b0bca550c400878d102e03dc133828704c103de18c832281bf007414f800913a600ac7d940dd8c2208fa067c22b01ba025c06f8805019d037e11582a106321d9c3c8881b0cea1cac8d195ed21162ba406f819f06ee1ba206ec22b063213aca5f87911036468c2478ae8810714342898187051d008618c831704dd001e05a8021047e0ce40a280070506177c11d800b009e022406e808324fa137407b822b0b8a2004a46826f0a6a094a07bc4dd04e60c64a8e85928107002400e86a3019a03dc13982990632020c03583eb05a2025c2ec83490aee203c21788031032170c8dc83bf0c8614342898331030a065a07bc00904561714400880d0de9037605a8007009e02240058283060e0592010c71f11d21a842dd8bec800f1c7c05a8183049e086447480070042036c93e84dd0672051411a827504c209cc133822b2495008600380b50306093c38f821911d20ce40a28217004231bc93e86df012e137432180dd06321e9c40e908b0c6603da06ec2750c2e09ba010c6a3016a060c1278007061a3a0434b86dd003a54d4010801d0d2641e408c9500800f02d40c1824f0042001c1868ce2800f02fc05a80090bca060c1278029034a009400a86690e3e02ac186838f0c26001c0a8815901ba185205ac0b512fe16fc08a91d2816b02d432c823100be2154350862507ea1dc430590d52152174c87340b5828a1dc402f823f0b8a20043c6801b04b649e401983752bda0952042c1c522ad00760ad80b5010a51e4264918d027a022c2ac80db021a076c00e82e701e251fa042c13d016a051411c815b012e19c416880f7001e09d418c84e504560b0431886cb05b6555437383b30ece1e4421a82c50cea57b491580df039a021205ac659047204f41aa835904ca0b6c42a815b0e6e04f43508625016a0d5c0444359a026237a1aac0db10a908e60ad8097027a0d543218659028a10cc8dc881b100a08e21aac13d06aa051442a80090d423284312849f20010d560ad8097086604f400486f3093e32821a8c22b05a10a1e1e3828682f305e40044241848249fa100c2410401053e120814e81ef090407b40dd848203720e3c241038d0d3e120887285130904144402f848200ba044c241011102e612080b8869b09041a7412584820492164c2410591090e12082428237090408d434b84824572015c24100550d1e12093e8868709048d243418482168a19dc24106750ce61209146865b0904846432784824432192c24121550c7612089ec862b090447e430984821f2a181c2410771045e12081168437090410d4301848253b217fc24127790bf612089ac85e7090446e42f184822382177c241124d0ba612089c085cb09041b142dd8482336216dc24118710b461208be4859b090467342c38482337a160c24113550afe1208ac08573090458442b784822c8a15ac24116510ac61208ad28557090462242a384822e9214fc24117e10a761208c0a8533090460042938482303a146c24112550a061208d1884ff0904691427d8482326a13dc2411a3909e61208d0684eb090463d427384822f22138c241193109be1208c1e84cf09046434263848225da130c24115e1096e1208b6284af0904596425584822d02129c24115c909361208b868493090458942478482340a11ec24113790516120800f18ba3254ab88b27028a34844368097001209040a28d212a4220bc41b87d306024fbc67f414584820514120823f047a2c9c4f7824702b6230c04b94fd18ba0c5c64a819b0116093414c8d1e848f090464a8241047e08f459389ef0632091c04b819b01160924126c30d02ca00241ba954311a20dba124c241048e025c3668b271a2a347c45882b0848f090407684eb06321b343758c06847f0904ab8423d84820c0a11cc8d3001108de275809684671ad44d142259d7a025a10ac695136205d2107c577012d0816982809683fb0f0c00441f78a6600220eed6010115075636584e524d106ee2568008827b1abc371813d0ec105b624d8210827b04f491285570aba04ea09ed2250aba166c0a59473092a1abc371813d01f6275a09ec6af28e61b8c09e84950202275a09ed2250aba155ca3986af0b5a41c409e806d0c8600240ad800f009e083c14785e3032606ec78a8227140104f635792250b5a44f42ab813d0d5e4894a3984950dc6155c1e983d909960044376413da8e612540148023004e005c1e9813d02d9071686082c11d8d06ee35783b483231b2c0bec4e5259905760ad8096811709040454129a53a13ba090d4b9272d015e06a805681f30f1400440e98bea002205bc4af0011025e0078009016e17d40ee809717f6413c3a940b7812e02dc0ee8d0e816f02dc0ee8097163a33c40728bfb0c7e08ac030828681cb179400440b783ba025c5fd822b0c7e313c58e80e9016e04849ce8807019f)))) (q (q (ReplayFast.packedGroup 6 0x37c3564125801e069a087c299007e0a7207cc01b04a902067c18f8d0ada3c7a002c00505c60114193805f032d00160028327021e049411580f905261b1c1778251010103e607c808f064e001408781250456086c0ae88c30d96008427280f7259a13e403081c702c20a7a092c0450b8a0f7c400880b0f0205dc0ae804d024905de022827d02ee0492087c327008a080207cc213065a01141008045065a06d4022800f01d6011418b810f110a08ac149815d0d9603e40be41b5859a0d440078885062e0b6a0cbc5c510161e0400d817380be0cac18b80a882c70c740a4c1f7288d049e0ca80968143069c05082da81d70d340d3824504dd01460288272811f01040454051814209d2020c04f025603ac2ef808f027a01140289035024e01840204127801e2a3454881771499014602780eb0bbe023c09e8050815f3dec7b8815b1f090146007822b146229040878a44808b075c0ec805103fe0c24022808f8c0603aa022c1d700a207fc184800f008a04f4419808f06f21e8a047c05103fe075c3d181d903ae01440ff8309001e011418d8131027a05cc41986d910ca1bf4430878f01d209441b68acb011e0a841c0868102920f844b9405183ae014411187a303ae0144111800f008a2b2c09e8833015e0de447a8b0f03ae076409e82231066013c0b1832912e6284a057c051001e07640eb8223159604f4419812f024e29341bc88f5161e058c1948973151901460eb80af00a204bc0fb82610632057436581db057207f4726416d80c23932057c051015e075c015863f0d8e20d4403806129bd02be097825680a3075c015863f015e09e4363824900a220d43b482f704ce065c0da816c832f075c015863f0d8e1b443cb882b001e0a220b6c02b04560b2a057c1d900a20c2c0eb824905d20c24091815d01b6065c06e859f2096076c1a580af0e4901460eb8249061200ac091940d06ea099c0e5800702ba036c461838f00a203740cd87930f7e4f940ed86df093e0e4c9a08d5b05ba0d3c0b683a31ad204dc73f41cb83ae099c015863f04f2072c1a3800f017a0a220e5c1d7061250340e5800f2519072e0eb8309005608aca068249024651fc1a780af07a60cec3a38e9d03be072a0cbc0d3017e065a0edc0db27ca24c437184c313ad07660eb806d0446006c017c02f057d075e09581dc839b03a452041c58042561a046c08d00d9070611b850e835f16442c0827a835702d410741a581f20f520cbc1ff0dda065a0cfc237041d065e37189e701b500262138008830710a4004416b884a00220b2c42d0011056e1ff800882a310240044149896e002209bc4050011046620a8008822b0f24004410d88060022085c41b001103de1f5800881df14e400440df8ad613d206ec56b0355025e2bd8096819b15f404b40b5888e025a054c00f018d029e2dc83bc812b0354085408780361dba042c01b26d901fe00d92d080fb006c17240738d9a130201fc4b3001100f6010832a805b09e4155837904cd004624f9285001e0044346920f0e9e275400a803f005a145424f9285001e147c008868d0e9e27549078015005a092c01e801b001219c41f580730a7214cc59b8037099209dc0424073a1a2466488a91611daa3bec053402d807a177c032852f031201fc2ad801b00120e7c90883eb08561ebc3d687d1101a4fbc2ec8b3716960cdc04a401180061b0435180fb13aa157401e800903124a14003801b0022190c24a868b09a60e7c23a95db085e36cc04b8087044e2cea008c01b00061b0435086a3001e03ec03e80150496147c4ea855b005a00442ae8157007a1e24004807f0312061c942800700e61154262869106d657bc0e0801b07d63fdc05483371d563d34875906b21420aec38940a9874e41f47b483f31d8d01ce07d807d0026005401e89d50312061c942820309a654d413b82ad26061244316857703521d1c0eb406b877e44fa003c00f000d007619083c0800f001c357801d000651742ad806c803b001c357810d000e1abc005801d019a01cc035814903da19640f78689016a05941c786ed01de11bc05480bb960e0f6205ac0070d5e51740364073898a07e200ec0070d5e1b0403580070d5e2a04a2e8073041a000c00e86df02da1a1c0368231007a0f4c004818702d64ad400d827707164312039c0b5000e0f4c004820d0d5e51740ec88550d8250ec7dc8073073e35240f095d524ba0c7a05ac0070d5e517418886c1228a0e5c935406b800e1abc361800700d651ca039c231026d01ae07b800700d6037406f86af00e613ac3e3857c80e7001c35786c1000e0074357806b01ba037c2b094710462076433080f7021a002c06b83d31f72002405a868700e602ec1348da12baa3fb42bf407383b201cc10f857681ef001c03580dd01be06e42bd40df8d5e268c12f40dd927e001c06e84cd040e1abc19f831281bb02d403580070d5e446406e86950d2e180c0ec8231067e02fc06f80a9043e03da06fc0dd0d2a001c3579119067e02fc34b80030e5e180c11881d90cc202d4035801d1a520d1406f80f78f8e15e206fc0bf09d6575410f856100e63a1a06ed119000e1abc08680cd0d1207b2066cf01000d02d603580070d5e4032035c2a5000f001c0a2806b016a1a8442a40b583d6007447480b52bde0ab41019106816b4cfc012801d10aa033445a930480d7) (q (ReplayFast.packedGroup 6 0xc9485240218526090c32885dc801b003400282ff0046051436480e5118600a41df8027024608040108645006500861158021110900ce0878e8280530bfcaa78144804f00ac46180e5044a0084013400d800a00a422a82ff01ca003c181802b028a1b2407087ff106e45244a9943f101e04542178209038a17540068237020a0332014c023000a0c0c0a286c90602046c0ef83ad0501008e016802b2c02023a002c02d0056001401480230c36023a011c00f0056001401480070046139407b81af063a039401087a71062204c3ee85d90a4e14b419b80b88053003c015800501ca008401180278d96009c7cb829c804f1b2c3a94023816a067a002c02b00460fe401380292c02009c1a08005006603a413f8281065a05e2019c0270682134401183f90c0a03dc8df4029805a023c2b383bb09a20d0407b91ba804f022c0159601005a0c3401a802d007a5204016802301ca0144014830d0056016402686970cba009c0ba8033033d009e02c8315000a00ac06281f50c2626c474b83ef00ea0a140cf818d07ae009c0d781230a1a201c01080eb09ba170c2e281a110d611741a84051800a00ac186809327f2396c11b84a1007a520432e804d01ae08543099325040901360fd9518807b00141019535059e329201ac0c901aa030c0698844805300a42dd86a10d4e0394016830d004600ac18a8035033e01ac013403384c60a340f38032806b00ac0908513033e1d34131828d00670bc473c82fc805300ac18a80e5005a001418e830d00460fe46e685170c4a18ac32e9069240e1d6c83c8083051e08b414884dd046e142408e89b1035e02bc010832925e5008e01585b90066008c0148559014e00143128035213e0e0a01ac0e5000a00ac24a865b068218140cf81af23b900a601584ed0a1a00ac01a8005001e1ad45834027862a08ba011c017004e008c014802d0056023c0078567006a001435a93bb05f500ce2228005001e08ca016c02d05c6181c193801b00be17144058781046200ac164817321aa048c722402d81ca00b4015805f000e1714400801b015209541518317009a1b1c11b86ea805b18fc07c402b805a00ac139402d806600ac1308267045600b434d8343055100b6015802d032e10f4930800f007900ce0198045005601cc0ae82670d960522019c02b04ce01cc022816280571b3403983190da21e040158033065608ac0398149053d00ce0228240805f003c2aa8032805701cc366802d109e1f5c41a8807125e0a7c0158f94805b031c0168221000e0c74039817c805b006c063800700e600bc13c829f0d8e08ac0168045058e099a016c0c7005e001c13c8073006e162c007802d109900be017950f013100be017804f011201840ff80db008a031c2d985b128fe0f4c9a0852f0eea3a74028826081b7031c0278089061a50340ff80610436036c2d880450a5e14143e7878d0faa1efc063800700e616cca3f849f099e131c1a8822b01c6118414981a704e610bc093882a81b70dd400385b3099e131c11580e30526069c13982b10b221fd204cc0c700c2001c18e807301321474015409980e6512a017c0c7000e0a8c3638073005e011404c402f849a137c063800705461b1c039918f005e3752063c24704e20c640fb814e814300fc0d2409980be031a039c31500e6026431f86cf053e274c0308e4d06360492039c0730c7e18dc14f829303ee166c31f845505de018492787d510261ec407280f71e7217642ea816b030616542cb82df01ce044a04cc63f04e501ce0038326800b01cc04c950b000901ce04c8117049208f400280a103b20774366859b01de12c441b878d105e498441a86fd01b60f8c3e4858d0b1207a446186df0dc60aac32183750d064f7c039801b036227ec1b34117800a07640ee86cd0b360264077882f0fa60b52077c2dd029a072ca2340a1800e026412384df000a166c4f081dd0d9a0764a2482b48133026427280050b0207740ec800708f60ad409682b881330774002859b0d9a07640038133105e49840db82d105620a7408b82ef03b60d9c00780a1003602641358825046e166c36684d101de1f241f181e50366162438b8073040a083c4fd833506a60fd41d586830b9a3fba0dbc1dd0d9a076400380050b3604cc417926104d61fdc0de82b903c20d9c09181b7038214bc1a085aa83c307640ee86cd106e1e3415d81e10e0906f60ec81dd0d9a001c002859b105e49840ed8bd08267077404580050b360764003826b0f5e04cc16682b9037a048c0e082250a5e0efc1a081a482671b349cc87bf046e12842cd8133056a06f40918225077e0d0423241bd8d9a1b443a181bd03c306541024133846e166c0ed8d2f000210bc09980cd854e0332096c0ef0259069607b80e902d5001600281dd056e0a64366800705860d040d241df868203a474141dd800e09c40ee82bd04e50776003827104ea1b2c0ae8259096209cc0ee934128d208ac6a141dd84c20144003827104ea1b2c0ae825909620cf20edc84f0f82048c11b8513077e0d04230842f041d0766003832c818f1b443c0800f018d075e05a846e83970b7409782b880ef362c7c380771eed031e195801b062e031a043d1832226021c8a041c7807e40ea0dac0f71e7103860708144800b001c002419784c204bc13340e1860603820bec0e5287905de072875282c3) (ReplayFast.packedGroup 6 0x18dc033406b800a3ee436486cd0d96017401f801f027a001c33f80ed177e08ac07b8d551a82134490985e3016a4ffc23a4069800a017478085df00d619fc034406b800a007c0038b11000614bc030924f0faa201c7fd8ad080d3007c57586370d9a001402e8f010bbe00fc033c0050d5e138a02ec005027a007c12c86cd006e001c02e8061000a414400f8037025e0bb4001405d800a04f400f8037000e000c2978b2100b701841144059a9960aa2020c319062e308201ec627265900e6268801f061e019c7b68329218900d60028003030e0604034832901b100ce0028223061a00a43019082805b00fc059402b844601b2013c00504460102011c58b0369007e0028023003e4994024936501e60e7c00180bf0182156c1f68507001e01b46b883950d7a212c090828e80470014001801f0a0e0efc2ad802327460394007804f00da00ac0b4903501220c64013819303220332013c0050006156c027801f0256008c03693a3001e00ac048936f02a6134422a81691f02006c90b80e5093e142c01980271f5601fc38087030f4a4bf401a8329268a44bc7508e73005a3a7a01ac0050006007c2858023093e156c9d180e5242e04ac036800f005605a4268845526de054c02780911f0200cc01390350036000490281c3006a01ec786403585761c5a013c0050006156c0278319202a003c00f850b077e13dc29781650f5e1e3c01a8d87000236046bd8d890072009c241833506de4f7c7ad885e806b0ca46cc81071ad900ce0198db9065235fa019c00f26de054c2688455003600cc0008f2304564812019c32920c23e7c2929064805b037438e4029800a51ec0154023800a000c2ad806d004600b400280030ab6013c0148a40805b008c0028671003e0efc001855b025614bc0278a3d206a073407b803f00de05aa011c00f009e00140148005003e008c001855b077e00b4072803d0d7a00cc5098059006900ce00280030256156c00f83bf007a1af4072958b0a0e14bc019812100b6283c11580f7007e433a02dc0050006156c02cc091000a0c64001801f0a0e048428583bf04563fec6d58801032a06e43c687c706de02541ba802e8067039431f82d70f5e00cc0508aa0807b00140728f01006a08ac0a5803f1abd00d631f8aa900671ae47fd402d800a007c001855b02563f4c398802d000a04ac001855b0d7a007c3988fd30a0e04841ce8d83051d008e00280030ab6007c283812b00463f4c39880330d7a0dfc83c824f073a0a3a019c005003e000c398855b02563f4c016c39d1ae100ae00286031cdd00a63018df08047007c7b580050006156c00f958b0256008c4ae805b20f2093a011c0050c060c3c11580f7219d007e00280030ab600a400f8237044a05c405f81410409007e02780050256000c2ad802b0046024418c86cb00520164297808d001e180c14289bb006a017400f81e30f7a071c83b401f800a016409580030ab6008c01489bb003e180c0e9924507da07cc946847710b601aa015c0050006156c04883190d96016435e85df007900a6002805900061af42ef855b025600cc11286cb0052180c0158f8126de04a40078d9700ea001409580030ab6008c00fc0050006156c09586031f0200b44aa801f09b100b600280030ab60244095860309a23e0435e85df0726015c1cf82f70506026c016402b800a016401982250d96000c35e85df0ab600ac027807581220c6401ed51d007900d650980350336075202ec0050006156c81a40358b022a72015c00500660894001855b025601740154033800a000c2ad806d000a01d401980030ab60564095800f16be017c01a8073837e001201ac0050006013c02c80750d7a00cc2ad815901fa003c5af805f2bde13a44cb85091096001c0a383f9025611dc1878079006a541c0418072806b0014027830b0b3e275c0dc803480eb0014019800300b2156c28486bd133e003c0368b5f10960a3a019c005000601642ad814707f204ac01980290c063e0401581a3040900ce00280030ab601b400780050006156c02c8b5f0c06051c1fc850902b21af4095899700be0a0c185830509d202140188477014a013c1878079006a050406980330cda082c2928074806b00d409b80872089021600280030ab605645af839700bd020e09b80751fdd01e6443890b1d9501d6769911280e711c46bc80191be6375c15d8a3680bf0cbc1cf4059800a000c2ad8dfd00521b0478086a300b2017c1cf8513251a2d7c0ac90d680bf001401486c10d463c04001855b02560c2c186805f1bf2074c923885b02ce0894027806b89a20c3c01180af0652436202fc00500521b043518dfd0006156c289815916be3bf202cc00500523c046fe80030ab604ac91e89dd07f601649c5839b23960c349b782050056001478091cb040a3f5c02781390046026a02cc0050006156c0958fd300521b043518dfd00f235c2028d4fb09a10136026809f02320544706404d809a385c0ad8e22809b040c051919c805700ac019403d81ee139427c40359be637946d380851b6900ce0198e151c5a056c71040338066040c051919a806746a409b91bc805b294c51880270e7100ae0278022805302340024027845628c2011c5910b022a82010c353033a062a006c08f00d90016006802d0056001411f80e5000e19c40a2825101ee003c010822b019e))) (q (ReplayFast.packedGroup 6 0x61c008849f002600646f8801b2b16039407b8f7c8037006c00e8005003e001c001852f004200966828bef01ca0aba010cf9500c21f3c7b98f2d0fb60544159401d800a003c008802704a2001c001852f003e00dc94a8c551a5a2ffa00dc005003e004401380030a5e00fc02d80368033001424f80112626000c0078027000e1af4301801908ee40dc084801b007e02dc67080bd1869006e00280112626127c00780030d7a07cc00c8477000e4c0c1fd828b0c06007c16980348033007c58385b680270014008931304a2000c297800b065200fc0dd80130c0607cc142828b001a0dd42c58f532ae63eec1f98ea4802700140088251001600fc24f800f003e001c001852f0d821a84009839f0d2e0dd498187a1001a1b6c01d93c30b162184431829b109a1f443ef803d249e056c7e7401380220944005803f0652003c00f830d24461c6c009812f18860e5c065401380220944005803f001a162c194800f2ae62b8a008c06d0036007c003801117121b1c0bb8b368023004400287cf0fb61f5440984df0026000c29780f70a560cdc07285d8802f13fca4687ce8027001400d82230722001400d8007000614bc00f800f16962d54557858b01ee3c949f84011800a000c2978014801b001c00f8d05025e2caa005c045000e007c01b812f2529000600280070006002c07f85ad001a09440088f8109b2055c0c4817f030a11e42498495002e004c7c78d8f1ef63c1c00781371faa3dc47b2933903a20b840004017800a002c07f80030b5a003400884d9092a134412881e3093e001c29781111896301400b812f20764a5200bc005003e000c297903b006d004e07b8012800301540004013800a002c07f80030b5a003400884d9092a124c7c0818502fe13440038eff1efe003c7ea8f6102221b5419a82d88023001400f80030ac20624014400d800a000c005801b003e16b40f1849f0a5e004c006942f0b1616a43fb87d100220056030924e802318fc59b400d84b22aec18c80188017006c002800d00221a341cf8375001600a424f802b000a000c297801f0026166401b825929964a6455d4013800e2b0c5b28319002d0046002800d001600a41188013093e001c001852f1bfa1b0435186a10022073c0f89279004200749338469251e005c00c81ad002a083c8348d470f690086002859b0446052a00ec0050d821a8c6fe8007000614bc93c8017003205e42cc91d128de1f9c23a842f286206ac73183790f69006600280030a5e007c02c8036802f0014001852f003e524c1548b8880230014003801f003601b45578ab715622b0c111837905d6014a005c0050026003424f8007000614bc00f801101f607249898251004e1584186860328f6002c0198691073e41c426284751c220dd417a80b5264a1b2c00b9295097601040b68b14802f1d1c392810d07ce17b2009c005001a007ca42877900260044186860328f652d47df86908027007c00683d308ce1324a428779275256b490b9339000e00a4009800f0036013c036824b031635240aa839f0032025c34580d1252a2b0c2c28e7a8027001400f800300421582006c0050026088c0064013800a127c003801f09a24dbc009846d08ce003c7ea839f12aa01ec06a8057012e005ca968157003e4ea4a4295ad02aa1de4127800700320394040826d06522b8c57383b115c100666d58e8f0df61c2419987550f1601f200bc005003e000c35e8b072752521406f801c8027134400980fb09b203548d8401380264dbc00380310182040417c4013800a4dbc2688007003e000c76e805101aa01ec04b800f0bc64a3c02b9303002a004c00b839f049e0c8481082950b7a1af40b04007800a001c357813d00d2003c00c802509a24dbc0178039282a136410880fb01ea11d402180dd25d202d43e340438e8e1c9409b8d68807300143578393128d00be002801f001e002c09e8007004a4dbc0c786af00ce006c038948501761de45f69214804b001400c86af00ce001c00d8071003e003c02e8069004a4ea4a4280bb0ef22fb40248043051e267c0af81b90351009600280190d5e019c003801b00e2003c027805d007200bc98980250616267c055818b002645e2012c0052626019c003801b00e2003c3578025015600540238bed051d0096989801900ce001c00d8071001e03c4480818b1a9200940c9805e805f11dc0174039803e04c454680611ed900be00280190d5e0174034820d0072057c0dc802f0352047c44787c6807300141068067000e006c038800f015a51a40588875002a017a017c005041a00643578067000e006c038800f0016013c09e81b9035200bc0128193071a2fb41168038803300143578067000e006c038801f001e002c027805d027a000c09d87fb02f606140c38fdb07f201e4025805f2bde2fb4039830b09d211dc035874b000a034ca838141013a00646a68137110e04d203cc01f002a009409f405d893e01740dd806b000a1abc0338007003601c400f800f166201a402e8f010bbe01d45f78c8523e614d431f86cd045633f497990a5207a1374272864303ae212c37093ff0b6e3eb203ac005001e2cc4001852f00ea1cf45e34075800a1b34097800f000614bc15484df1f2a1f3c115948d176901ae002806700d2007c00380030a5e2f8c66b8c7906321cf2033c00500ba3c0401f85df00d6) (q (ReplayFast.packedGroup 4 0x40c2818903c6006c0ab800f00220944003852f001a2cac631942b062e018403184df1ace4a7c0cc822b240a3492000c00100c2006400f8007092e007c003801b000200646828bef00261b1c08c87528003006c00f8007000200240124013800a007c0038d050b16003c62180030a5e1e6c1bc8c848013001400c803f0002007c003801b000614bc004909101d201bc0d24009800a000c297802c8003001400c801b000e000c297800107ca008c5954001800a0064000801b001e001c001852f10e2359c3e887d30d360c5c3fb8009007e10f42d2858b177100260118c628003001400c801b000e000c29780090002177c38787d50f9e1ec43ed84df01ee05ac293803f1a3500060028221000614bc194850500021f5401787b100ca004c07281648013007400280030a5e21c43ea87b102860084110802b005e01940048029003100be0078011031601e477e402b800a000c29788710faa1ec400c85df02d600a600287d10fee000c29785250b49008600c801b007e01d200ec005000614bc43887cf0fb6137c07b852a80030014001817b0302003c008801f052a3bf40008297290a013200cc0050022009c00f80370036000c29780188003000403b8f871b16562c0858f6c803700140088603000237c200cc05b0039004e00280030302) (ReplayFast.packedGroup 2 0x140008011004e007c0b74001803e00440138001006e001c24b801f000e006c0128001800a003400486c70002078c00d80030a5e137c005858b0b4e1fdc3e88014801700140078011004e0944001852f0016005c62a400d800a0024001852f005a0062004c005000614bc02d80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41121 : (runProg 6 (evenMask 217) (s41121,get4 s41121 0) p41121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h50 h51 h64 h94 h96 h100 h107 h111 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u49 := (R u57 (R u51 (R u50 Z2509 50) 51) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s41121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,Z7285,(R u1 Z4 1)⟩,⟨(R u96 Z804 96),(R (R Z4734 u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1820,(R Z5296 u86 86),Z1820,Z1820⟩,⟨Z2686,Z6848,Z2686,Z2686⟩⟩,⟨⟨(R Z192 u100 100),(R Z3983 u86 86),Z7463,(R Z192 u100 100)⟩,⟨Z1002,Z4856,Z1002,Z1002⟩,⟨(R u7 Z1987 7),(R Z5544 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2900 u64 64),Z6926,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4182,Z7603,(R u71 Z370 71)⟩,⟨(R Z1207 u32 32),(R (R Z5000 u78 78) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2160 u58 58),Z5785,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,Z7047,Z3351,Z3351⟩⟩,⟨⟨Z581,(R Z4472 u100 100),Z7776,Z581⟩,⟨(R Z1577 u32 32),Z5150,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u43 Z2402 43),Z6734,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3570,Z7158,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7308,(R u65 Z29 65)⟩,⟨Z864,Z4757,Z864,Z864⟩,⟨Z1837,(R Z5430 u93 93),Z1837,Z1837⟩,⟨Z2758,(R Z6866 u111 111),Z2758,Z2758⟩⟩,⟨⟨Z267,Z4022,Z7494,Z267⟩,⟨Z1032,Z4888,Z1032,Z1032⟩,⟨Z2031,(R Z5656 u100 100),Z2031,Z2031⟩,⟨(R u121 Z2955 121),Z6953,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R Z4228 u86 86),Z7622,Z436⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5039 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u43 Z2200 43),Z5871,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3390,Z7067,Z3390,Z3390⟩⟩,⟨⟨Z620,Z4524,Z7803,Z620⟩,⟨Z1659,Z5190,Z1659,Z1659⟩,⟨Z2463,Z6756,Z2463,Z2463⟩,⟨Z3611,Z7190,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,Z7375,(R u65 Z64 65)⟩,⟨Z938,(R Z4781 u86 86),Z938,Z938⟩,⟨Z1900,Z5469,Z1900,Z1900⟩,⟨(R u62 Z2792 62),Z6885,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4067 u78 78) u93 93),Z7539,(R u71 Z321 71)⟩,⟨Z1088,(R Z4919 u78 78),Z1088,Z1088⟩,⟨Z2055,(R Z5689 u100 100),Z2055,Z2055⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6988,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4338,Z7668,(R (R Z492 u78 78) u90 90)⟩,⟨Z1381,(R Z5071 u86 86),Z1381,Z1381⟩,⟨(R u43 Z2251 43),Z6375,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3456,Z7087,Z3456,Z3456⟩⟩,⟨⟨Z705,Z4584,Z7826,Z705⟩,⟨Z1717,(R (R Z5227 u86 86) u93 93),Z1717,Z1717⟩,⟨(R u50 Z2579 50),Z6786,(R u50 Z2579 50),(R u50 Z2579 50)⟩,⟨Z3677,Z7222,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,Z7404,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),(R Z4818 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1945 u46 46),Z5506,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2860,Z6902,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z338 7),(R Z4116 u78 78),Z7562,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z4962 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5737,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7025,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4384 u93 93),Z7714,(R u28 Z552 28)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5112 u93 93),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6695,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3522,Z7138,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),Z4666,(R Z7849 u111 111),(R u71 Z748 71)⟩,⟨Z1766,(R Z5264 u86 86),Z1766,Z1766⟩,⟨(R u51 (R u50 Z2667 50) 51),Z6811,(R u51 (R u50 Z2667 50) 51),(R u51 (R u50 Z2667 50) 51)⟩,⟨Z3721,Z7265,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z7290 u111 111),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4740 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z5309 u86 86),Z1824,Z1824⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6852,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3994 u93 93),(R Z7471 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1009,Z4861,Z1009,Z1009⟩,⟨(R u7 Z1995 7),(R Z5550 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2911,Z6932,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4199 u86 86) u93 93),Z7607,(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),(R Z5010 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2166,Z5820,Z2166,Z2166⟩,⟨Z3357,Z7051,Z3357,Z3357⟩⟩,⟨⟨Z590,(R Z4485 u100 100),Z7783,Z590⟩,⟨(R u96 Z1585 96),Z5156,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u43 Z2406 43),Z6742,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3583,(R Z7167 u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,Z7318,(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z879 26) 50),Z4764,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1842,(R Z5447 u100 100),Z1842,Z1842⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6871 u111 111),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z286,Z4036,Z7499,Z286⟩,⟨Z1049,Z4902,Z1049,Z1049⟩,⟨Z2036,(R Z5662 u100 100),Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z6959,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,(R Z4247 u86 86),(R Z7630 u111 111),Z453⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5054 u78 78),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6011,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3424,Z7071,Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4544,(R Z7809 u111 111),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1680 u49 49),(R (R Z5210 u86 86) u100 100),(R Z1680 u49 49),(R Z1680 u49 49)⟩,⟨(R Z2479 u64 64),Z6760,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3632,(R Z7199 u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7381,(R u65 Z68 65)⟩,⟨(R Z966 u115 115),(R Z4801 u100 100),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1911,Z5481,Z1911,Z1911⟩,⟨(R u51 Z2830 51),Z6889,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4082 u78 78),(R Z7543 u111 111),(R u71 Z326 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4925 u78 78) u86 86) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2070,(R Z5702 u100 100),Z2070,Z2070⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7010,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z522,Z4354,(R Z7675 u111 111),Z522⟩,⟨Z1387,Z5091,Z1387,Z1387⟩,⟨Z2256,Z6471,Z2256,Z2256⟩,⟨Z3471,(R Z7092 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4636,(R Z7830 u111 111),(R u7 Z714 7)⟩,⟨(R u50 Z1728 50),(R (R Z5233 u86 86) u93 93),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R (R u50 (R Z2585 u49 49) 50) u58 58),Z6791,(R (R u50 (R Z2585 u49 49) 50) u58 58),(R (R u50 (R Z2585 u49 49) 50) u58 58)⟩,⟨Z3691,Z7226,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,Z3886,Z7412,Z162⟩,⟨Z982,(R Z4824 u93 93),Z982,Z982⟩,⟨Z1954,(R (R Z5522 u93 93) u100 100),Z1954,Z1954⟩,⟨(R Z2873 u115 115),Z6909,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 Z342 7),Z4130,Z7569,(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z5752,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R Z7031 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z557,(R Z4396 u93 93),(R Z7720 u111 111),Z557⟩,⟨Z1461,(R Z5128 u100 100),Z1461,Z1461⟩,⟨(R Z2294 u100 100),Z6715,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3531,Z7145,Z3531,Z3531⟩⟩,⟨⟨Z773,Z4671,Z773,Z773⟩,⟨(R u51 Z1771 51),(R Z5269 u86 86),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 Z2671 51),(R Z6815 u111 111),(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3737,Z7270,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,Z7295,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4747 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R (R Z5419 u93 93) u100 100),Z1828,Z1828⟩,⟨Z2719,Z6858,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4004 u100 100),(R Z7476 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1018 u92 92),Z4867,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2007 71),(R Z5570 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6938,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4208 u86 86) u100 100),Z7612,(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),(R Z5018 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2186 u122 122),Z5836,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨(R Z597 u92 92),(R Z4500 u100 100),Z7787,(R Z597 u92 92)⟩,⟨Z1597,Z5171,Z1597,Z1597⟩,⟨(R u43 Z2413 43),Z6746,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3593,Z7173,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,Z7334,(R u1 Z37 1)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z4769 u86 86),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1876,(R Z5453 u100 100),Z1876,Z1876⟩,⟨(R u62 (R u50 Z2777 50) 62),Z6877,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4046,(R Z7509 u111 111),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4907 u78 78) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2044,(R Z5669 u100 100),Z2044,Z2044⟩,⟨(R u121 Z3048 121),(R Z6968 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z462,(R Z4316 u93 93),Z7639,Z462⟩,⟨(R u28 Z1344 28),(R (R Z5059 u86 86) u93 93),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u43 Z2243 43),Z6083,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3441,Z7076,Z3441,Z3441⟩⟩,⟨⟨Z653,Z4558,(R Z7815 u111 111),Z653⟩,⟨(R u65 Z1695 65),(R Z5215 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6764,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3656,Z7204,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z87,Z3874,Z7386,Z87⟩,⟨Z970,Z4806,Z970,Z970⟩,⟨Z1922,Z5487,Z1922,Z1922⟩,⟨(R u51 Z2836 51),Z6894,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4092 u78 78),Z7548,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z4934 u78 78) u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),(R Z5706 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7016,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),Z4362,(R Z7682 u111 111),(R Z543 u107 107)⟩,⟨(R Z1391 u92 92),Z5099,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2260,Z6611,Z2260,Z2260⟩,⟨Z3500,Z7103,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R Z7834 u111 111),(R u7 Z722 7)⟩,⟨Z1756,(R (R Z5250 u86 86) u100 100),Z1756,Z1756⟩,⟨(R u51 Z2623 51),Z6798,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3708,Z7232,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z166,Z3947,Z7428,Z166⟩,⟨Z986,(R Z4841 u100 100),Z986,Z986⟩,⟨(R Z1973 u118 118),(R (R Z5529 u93 93) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2878,(R Z6914 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4143 u100 100),(R Z7575 u111 111),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z4977 u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7038,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z563 28),(R Z4412 u93 93),(R Z7727 u111 111),(R u28 Z563 28)⟩,⟨(R Z1472 u30 30),(R Z5136 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2318 u46 46),Z6720,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3547,(R Z7149 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R Z783 u32 32),Z4720,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u51 (R u43 Z1779 43) 51),(R Z5275 u86 86),(R u51 (R u43 Z1779 43) 51),(R u51 (R u43 Z1779 43) 51)⟩,⟨(R u51 Z2676 51),Z6823,(R u51 Z2676 51),(R u51 Z2676 51)⟩,⟨Z3754,Z7274,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,Z7301,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4751 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5424 u93 93),Z1833,Z1833⟩,⟨(R Z2741 u49 49),Z6862,(R Z2741 u49 49),(R Z2741 u49 49)⟩⟩,⟨⟨Z262,Z4012,(R Z7487 u111 111),Z262⟩,⟨(R Z1022 u92 92),Z4882,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2019 71),(R Z5584 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),Z6944,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4215 u86 86),Z7618,(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5032 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u43 Z2193 43),Z5850,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3384,Z7062,Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4508 u100 100),Z7799,Z605⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5177,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2425,Z6750,Z2425,Z2425⟩,⟨Z3606,Z7182,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,Z7364,(R u1 Z41 1)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4774 u86 86),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1894,Z5462,Z1894,Z1894⟩,⟨(R u62 Z2786 62),(R Z6881 u111 111),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4055 u78 78) u86 86),(R Z7519 u111 111),(R u7 Z317 7)⟩,⟨Z1080,(R Z4913 u78 78),Z1080,Z1080⟩,⟨Z2050,(R Z5683 u100 100),Z2050,Z2050⟩,⟨(R u28 Z3091 28),Z6978,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z488 u78 78),Z4328,Z7662,(R Z488 u78 78)⟩,⟨Z1358,(R Z5065 u86 86),Z1358,Z1358⟩,⟨(R u43 Z2247 43),Z6215,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3447,Z7080,Z3447,Z3447⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4564,Z7821,(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5221 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6779,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7209,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R Z7396 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z4812,Z974,Z974⟩,⟨Z1927,Z5493,Z1927,Z1927⟩,⟨Z2853,(R Z6898 u111 111),Z2853,Z2853⟩⟩,⟨⟨Z334,(R Z4108 u78 78),(R Z7558 u111 111),Z334⟩,⟨(R u7 Z1143 7),(R (R Z4954 u78 78) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),Z5715,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7021,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4374 u93 93) u100 100),Z7706,Z547⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5105 u93 93),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2281,Z6647,Z2281,Z2281⟩,⟨Z3506,Z7121,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),Z4659,Z7844,(R u71 Z736 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5256 u86 86) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R u51 (R Z2637 u49 49) 51) u59 59),(R Z6803 u111 111),(R (R u51 (R Z2637 u49 49) 51) u59 59),(R (R u51 (R Z2637 u49 49) 51) u59 59)⟩,⟨Z3715,Z7261,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z188,(R Z3976 u78 78),Z7455,Z188⟩,⟨(R u28 Z990 28),(R Z4847 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1977,(R Z5539 u93 93),Z1977,Z1977⟩,⟨Z2888,Z6921,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),Z4152,Z7586,(R u71 Z366 71)⟩,⟨Z1195,(R (R Z4994 u78 78) u100 100),Z1195,Z1195⟩,⟨Z2145,Z5772,Z2145,Z2145⟩,⟨Z3327,Z7042,Z3327,Z3327⟩⟩,⟨⟨Z574,(R Z4418 u93 93),Z7769,Z574⟩,⟨Z1566,Z5145,Z1566,Z1566⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6726,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3564,Z7154,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z794 96),Z4728,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5289 u86 86),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u50 Z2680 50),Z6833,(R u50 Z2680 50),(R u50 Z2680 50)⟩,⟨Z3760,Z7278,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7286,(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R Z4736 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1821,(R Z5297 u86 86),Z1821,Z1821⟩,⟨Z2710,Z6849,Z2710,Z2710⟩⟩,⟨⟨Z194,(R Z3984 u86 86),Z7468,Z194⟩,⟨Z1003,Z4857,Z1003,Z1003⟩,⟨(R u7 Z1990 7),(R Z5547 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2902 u64 64),Z6927,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z386,Z4184,Z7604,Z386⟩,⟨(R Z1208 u32 32),(R (R Z5001 u78 78) u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5786,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z7048,Z3352,Z3352⟩⟩,⟨⟨Z583,(R Z4474 u100 100),Z7777,Z583⟩,⟨(R Z1578 u32 32),Z5153,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2403,Z6739,Z2403,Z2403⟩,⟨Z3572,Z7161,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7309,(R u65 Z30 65)⟩,⟨(R u50 (R u26 Z873 26) 50),Z4758,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1838,(R Z5443 u100 100),Z1838,Z1838⟩,⟨Z2761,Z6867,Z2761,Z2761⟩⟩,⟨⟨Z268,Z4023,Z7495,Z268⟩,⟨Z1044,Z4899,Z1044,Z1044⟩,⟨Z2032,(R Z5659 u100 100),Z2032,Z2032⟩,⟨(R u121 Z2956 121),Z6955,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4240 u86 86),Z7623,Z440⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5040 u78 78),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u43 Z2202 43),Z5872,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3413,Z7068,Z3413,Z3413⟩⟩,⟨⟨Z621,Z4528,Z7804,Z621⟩,⟨(R u1 Z1663 1),Z5191,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6757,Z2472,Z2472⟩,⟨Z3613,Z7195,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7377,(R u65 Z65 65)⟩,⟨Z945,(R Z4782 u86 86),Z945,Z945⟩,⟨Z1902,Z5470,Z1902,Z1902⟩,⟨Z2825,Z6886,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4068 u78 78) u93 93),Z7540,(R u71 Z322 71)⟩,⟨Z1092,(R Z4920 u78 78),Z1092,Z1092⟩,⟨Z2058,(R Z5690 u100 100),Z2058,Z2058⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6990,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z493,Z4340,Z7669,Z493⟩,⟨Z1384,(R Z5072 u86 86),Z1384,Z1384⟩,⟨(R u43 Z2252 43),Z6383,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3458,Z7088,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),Z4586,(R Z7827 u111 111),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5228 u86 86) u93 93),Z1723,Z1723⟩,⟨(R (R u50 (R Z2581 u49 49) 50) u58 58),Z6787,(R (R u50 (R Z2581 u49 49) 50) u58 58),(R (R u50 (R Z2581 u49 49) 50) u58 58)⟩,⟨Z3682,Z7223,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,Z7405,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),(R Z4819 u93 93),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1948 u46 46),Z5507,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2865,Z6903,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z339 7),(R Z4118 u78 78),(R Z7564 u111 111),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z4963 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z5747,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7026,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4391 u93 93),(R Z7715 u111 111),(R u28 Z554 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5113 u93 93),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2291 u107 107),(R Z6703 u111 111),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3524,Z7139,Z3524,Z3524⟩⟩,⟨⟨Z758,Z4667,(R Z7850 u111 111),Z758⟩,⟨(R u43 Z1767 43),(R Z5265 u86 86),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u51 (R u50 Z2668 50) 51),Z6812,(R u51 (R u50 Z2668 50) 51),(R u51 (R u50 Z2668 50) 51)⟩,⟨Z3722,Z7266,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7291 u111 111),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4741 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z5310 u86 86),Z1825,Z1825⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z6853 u111 111),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3995 u93 93),Z7472,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1012,Z4864,Z1012,Z1012⟩,⟨(R u7 Z1996 7),(R Z5564 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z6933,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4200 u86 86) u93 93),Z7608,(R u1 Z398 1)⟩,⟨(R u96 Z1225 96),(R Z5013 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2177,Z5821,Z2177,Z2177⟩,⟨Z3359,Z7052,Z3359,Z3359⟩⟩,⟨⟨(R Z593 u92 92),(R Z4486 u100 100),(R Z7784 u111 111),(R Z593 u92 92)⟩,⟨(R u96 Z1586 96),Z5168,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u43 Z2407 43),Z6743,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3585,Z7168,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7320,(R u65 Z34 65)⟩,⟨(R u50 (R u26 Z882 26) 50),Z4765,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1843,(R Z5450 u100 100),Z1843,Z1843⟩,⟨(R (R Z2770 u118 118) u125 125),Z6874,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4038,Z7504,(R (R Z294 u78 78) u86 86)⟩,⟨Z1062,Z4903,Z1062,Z1062⟩,⟨Z2038,(R Z5664 u100 100),Z2038,Z2038⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4248 u86 86),(R Z7631 u111 111),(R u26 Z456 26)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5055 u78 78),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6031,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3425,Z7073,Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4545,Z7810,(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),(R Z5211 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6761 u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3639,Z7200,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z7383,(R u65 Z69 65)⟩,⟨(R Z967 u115 115),Z4802,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1919,Z5484,Z1919,Z1919⟩,⟨(R u51 Z2831 51),Z6890,(R u51 Z2831 51),(R u51 Z2831 51)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4084 u78 78),Z7544,(R u71 Z327 71)⟩,⟨(R Z1102 u30 30),(R (R Z4927 u78 78) u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2071,(R Z5703 u100 100),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7011,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z525,Z4356,Z7676,Z525⟩,⟨(R Z1388 u92 92),Z5092,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2257,Z6511,Z2257,Z2257⟩,⟨Z3472,Z7095,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),Z4640,(R Z7831 u111 111),(R u7 Z716 7)⟩,⟨(R u50 Z1729 50),(R (R Z5234 u86 86) u93 93),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R u50 Z2586 50) u58 58),Z6793,(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩,⟨Z3694,Z7227,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z163,Z3914,Z7416,Z163⟩,⟨Z983,(R Z4825 u93 93),Z983,Z983⟩,⟨Z1957,(R (R Z5524 u93 93) u100 100),Z1957,Z1957⟩,⟨(R Z2874 u115 115),Z6910,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4136 u93 93),Z7571,(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z4969 u78 78) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7034 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u28 Z558 28),(R Z4407 u93 93),Z7721,(R u28 Z558 28)⟩,⟨Z1464,(R Z5130 u100 100),Z1464,Z1464⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨Z3534,Z7146,Z3534,Z3534⟩⟩,⟨⟨(R Z779 u32 32),Z4672,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u51 (R u43 Z1773 43) 51),(R Z5270 u86 86),(R u51 (R u43 Z1773 43) 51),(R u51 (R u43 Z1773 43) 51)⟩,⟨(R u51 Z2672 51),Z6816,(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3739,Z7271,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7298,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4748 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z5420 u93 93),Z1829,Z1829⟩,⟨Z2729,Z6859,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4008,Z7478,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1019,Z4876,Z1019,Z1019⟩,⟨(R u71 Z2010 71),(R Z5571 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2927 u118 118),Z6939,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4209 u86 86),Z7613,(R u65 Z421 65)⟩,⟨(R Z1231 u86 86),(R Z5019 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5837,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3376,Z7059,Z3376,Z3376⟩⟩,⟨⟨(R Z598 u92 92),(R Z4502 u100 100),(R Z7791 u111 111),(R Z598 u92 92)⟩,⟨Z1598,Z5174,Z1598,Z1598⟩,⟨Z2415,Z6747,Z2415,Z2415⟩,⟨Z3594,Z7176,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z7337,(R u1 Z38 1)⟩,⟨(R (R Z913 u86 86) u114 114),(R (R Z4770 u86 86) u93 93),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1879,Z5454,Z1879,Z1879⟩,⟨(R u62 Z2780 62),(R Z6878 u111 111),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4048,Z7510,(R u7 Z302 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4909 u78 78) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2047,(R Z5670 u100 100),Z2047,Z2047⟩,⟨(R u121 Z3057 121),Z6969,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z470,(R Z4321 u100 100),Z7641,Z470⟩,⟨(R u28 Z1346 28),(R (R Z5061 u86 86) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u43 Z2244 43),Z6095,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3443,Z7077,Z3443,Z3443⟩⟩,⟨⟨Z654,Z4559,Z7817,Z654⟩,⟨(R u65 Z1698 65),(R Z5218 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6773,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3658,Z7206,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7387,Z88⟩,⟨Z971,Z4809,Z971,Z971⟩,⟨Z1923,Z5490,Z1923,Z1923⟩,⟨(R u51 Z2842 51),Z6895,(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4093 u78 78),(R Z7549 u111 111),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z4935 u78 78) u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R Z5707 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3211,Z7017,Z3211,Z3211⟩⟩,⟨⟨(R Z544 u107 107),Z4364,Z7687,(R Z544 u107 107)⟩,⟨(R Z1392 u92 92),Z5100,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2261,Z6615,Z2261,Z2261⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),Z4645,Z7836,(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5251 u86 86) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u51 Z2632 51),Z6799,(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3710,Z7241,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z178,(R Z3973 u78 78),(R Z7431 u111 111),Z178⟩,⟨(R u28 Z987 28),(R Z4842 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5530 u93 93) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2881,Z6918,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z363 71),(R Z4144 u100 100),Z7582,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R Z4978 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5767,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7039,Z3323,Z3323⟩⟩,⟨⟨(R u28 Z565 28),(R Z4414 u93 93),(R Z7730 u111 111),(R u28 Z565 28)⟩,⟨Z1473,(R Z5137 u100 100),Z1473,Z1473⟩,⟨(R Z2320 u46 46),Z6723,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3550,Z7150,Z3550,Z3550⟩⟩,⟨⟨(R Z784 u32 32),Z4722,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u51 (R u43 Z1782 43) 51),(R Z5276 u86 86),(R u51 (R u43 Z1782 43) 51),(R u51 (R u43 Z1782 43) 51)⟩,⟨(R u50 Z2677 50),Z6824,(R u50 Z2677 50),(R u50 Z2677 50)⟩,⟨Z3756,(R Z7275 u111 111),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,Z7302,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4753,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5427 u93 93),Z1834,Z1834⟩,⟨(R Z2744 u49 49),Z6863,(R Z2744 u49 49),(R Z2744 u49 49)⟩⟩,⟨⟨Z263,Z4018,Z7488,Z263⟩,⟨Z1023,Z4885,Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z5586 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6947,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4216 u86 86),Z7619,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5033 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2194 43),Z5851,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4510 u100 100),(R Z7800 u111 111),Z609⟩,⟨(R u96 Z1640 96),Z5187,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,⟨Z3608,Z7183,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7367 u111 111),(R u1 Z42 1)⟩,⟨Z917,(R Z4776 u86 86),Z917,Z917⟩,⟨Z1895,Z5463,Z1895,Z1895⟩,⟨(R u62 Z2787 62),(R Z6882 u111 111),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4056 u78 78) u86 86),Z7520,(R u71 Z318 71)⟩,⟨Z1082,(R Z4914 u78 78),Z1082,Z1082⟩,⟨Z2052,(R Z5684 u100 100),Z2052,Z2052⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6980,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4330,Z7663,(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1367 u59 59),(R Z5066 u86 86),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u43 Z2248 43),Z6271,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3451,Z7083,Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4578,Z7823,(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6780,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3672,(R Z7212 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,Z7398,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z4814 u93 93) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,Z5503,Z1928,Z1928⟩,⟨Z2854,Z6899,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z335 7),(R Z4112 u78 78),Z7559,(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z4955 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),Z5716,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7022,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4375 u93 93) u100 100),Z7707,Z548⟩,⟨(R u28 Z1403 28),(R Z5107 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2284,Z6675,Z2284,Z2284⟩,⟨Z3517,Z7122,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),Z4660,Z7845,(R u71 Z739 71)⟩,⟨(R Z1763 u114 114),(R (R Z5257 u86 86) u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u51 Z2638 51) u59 59),Z6804,(R (R u51 Z2638 51) u59 59),(R (R u51 Z2638 51) u59 59)⟩,⟨Z3716,(R Z7262 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3978,(R Z7458 u111 111),(R Z189 u100 100)⟩,⟨Z997,(R Z4848 u100 100),Z997,Z997⟩,⟨(R u7 Z1981 7),(R Z5540 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2890,Z6923,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z367 71),Z4160,Z7599,(R u71 Z367 71)⟩,⟨(R Z1203 u32 32),(R (R Z4995 u78 78) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,Z5773,Z2151,Z2151⟩,⟨Z3328,Z7044,Z3328,Z3328⟩⟩,⟨⟨Z576,(R Z4419 u93 93),Z7770,Z576⟩,⟨Z1568,Z5146,Z1568,Z1568⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6731,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3566,(R Z7155 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z801 96),Z4730,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5290 u86 86),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u50 Z2682 50),(R Z6836 u111 111),(R u50 Z2682 50),(R u50 Z2682 50)⟩,⟨Z3761,Z7279,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z7287 u111 111),(R u1 Z6 1)⟩,⟨Z811,(R (R Z4737 u78 78) u93 93),Z811,Z811⟩,⟨Z1822,(R Z5307 u86 86),Z1822,Z1822⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6850,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3990,Z7469,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1006,Z4858,Z1006,Z1006⟩,⟨(R u7 Z1992 7),(R Z5548 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2904 u64 64),(R Z6929 u111 111),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z387,(R Z4193 u86 86),Z7605,Z387⟩,⟨(R u96 Z1213 96),(R Z5004 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5787,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3353,Z7049,Z3353,Z3353⟩⟩,⟨⟨Z585,(R Z4476 u100 100),Z7778,Z585⟩,⟨Z1579,Z5154,Z1579,Z1579⟩,⟨Z2404,Z6740,Z2404,Z2404⟩,⟨Z3581,(R Z7164 u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7314,(R u65 Z31 65)⟩,⟨(R u26 Z875 26),Z4760,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1839,(R Z5444 u100 100),Z1839,Z1839⟩,⟨(R (R Z2766 u118 118) u125 125),Z6868,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z269,Z4024,Z7496,Z269⟩,⟨Z1046,Z4900,Z1046,Z1046⟩,⟨Z2033,(R Z5660 u100 100),Z2033,Z2033⟩,⟨(R u121 Z2957 121),(R Z6956 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z447,(R Z4244 u86 86),(R Z7624 u111 111),Z447⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5041 u78 78),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u43 Z2207 43),Z5959,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3415,Z7069,Z3415,Z3415⟩⟩,⟨⟨Z623,Z4540,Z7806,Z623⟩,⟨(R u1 Z1666 1),Z5192,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6758,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,Z7196,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,Z7378,(R u65 Z66 65)⟩,⟨Z948,(R Z4783 u86 86),Z948,Z948⟩,⟨Z1903,Z5471,Z1903,Z1903⟩,⟨(R u51 Z2826 51),Z6887,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4074 u78 78) u100 100),Z7541,(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),(R (R Z4922 u78 78) u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2059,(R Z5691 u100 100),Z2059,Z2059⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7003,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u43 Z503 43),Z4342,Z7673,(R u43 Z503 43)⟩,⟨Z1385,(R Z5088 u93 93),Z1385,Z1385⟩,⟨Z2253,Z6395,Z2253,Z2253⟩,⟨Z3469,Z7089,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),Z4623,Z7828,(R u7 Z710 7)⟩,⟨(R u50 Z1724 50),(R (R Z5231 u86 86) u93 93),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R u50 (R Z2582 u49 49) 50) u58 58),Z6788,(R (R u50 (R Z2582 u49 49) 50) u58 58),(R (R u50 (R Z2582 u49 49) 50) u58 58)⟩,⟨Z3689,(R Z7224 u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z7408 u111 111),Z141⟩,⟨Z980,(R Z4822 u93 93),Z980,Z980⟩,⟨(R Z1950 u46 46),Z5508,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2866,Z6905,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z340 7),(R Z4120 u78 78),(R Z7565 u111 111),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z4964 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5748,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7028 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z555,(R Z4392 u93 93),Z7718,Z555⟩,⟨Z1458,(R Z5114 u93 93),Z1458,Z1458⟩,⟨(R (R Z2292 u100 100) u107 107),Z6711,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3527,(R Z7142 u111 111),Z3527,Z3527⟩⟩,⟨⟨Z762,Z4668,(R Z7852 u111 111),Z762⟩,⟨(R u51 Z1768 51),(R Z5266 u86 86),(R u51 Z1768 51),(R u51 Z1768 51)⟩,⟨(R u51 (R u50 Z2669 50) 51),Z6813,(R u51 (R u50 Z2669 50) 51),(R u51 (R u50 Z2669 50) 51)⟩,⟨Z3733,Z7267,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,Z7293,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4743 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R Z5311 u86 86),Z1826,Z1826⟩,⟨(R (R Z2717 u100 100) u115 115),Z6856,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3996 u93 93),Z7474,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1015,Z4865,Z1015,Z1015⟩,⟨(R u7 Z1997 7),(R Z5565 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,Z6934,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4205 u86 86) u100 100),(R Z7609 u111 111),(R u1 Z405 1)⟩,⟨(R u96 Z1226 96),(R Z5014 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5833,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3372,Z7054,Z3372,Z3372⟩⟩,⟨⟨(R Z595 u92 92),(R Z4487 u100 100),Z7785,(R Z595 u92 92)⟩,⟨(R u96 Z1588 96),Z5169,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u43 Z2408 43),Z6744,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3589,(R Z7170 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3831,Z7326,Z35⟩,⟨(R u50 (R u26 Z884 26) 50),Z4766,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1844,(R Z5451 u100 100),Z1844,Z1844⟩,⟨(R Z2771 u125 125),(R Z6875 u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z295 u78 78),Z4042,Z7506,(R Z295 u78 78)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4904 u78 78) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2041,(R Z5665 u100 100),Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6965,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z458,(R Z4252 u86 86),Z7632,Z458⟩,⟨Z1341,(R Z5056 u78 78),Z1341,Z1341⟩,⟨(R (R u43 Z2215 43) u59 59),Z6047,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨Z3427,Z7074,Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4548,Z7813,(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5212 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6762,Z2498,Z2498⟩,⟨Z3652,Z7202,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7384,(R u65 Z70 65)⟩,⟨(R Z968 u115 115),Z4803,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1920,Z5485,Z1920,Z1920⟩,⟨(R u51 Z2832 51),Z6892,(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4089 u78 78),Z7546,(R u71 Z328 71)⟩,⟨Z1129,(R (R Z4930 u78 78) u86 86),Z1129,Z1129⟩,⟨Z2072,(R Z5704 u100 100),Z2072,Z2072⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7012,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z540,Z4358,Z7677,Z540⟩,⟨(R Z1389 u92 92),Z5094,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,Z6579,Z2258,Z2258⟩,⟨Z3473,Z7100,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),Z4642,Z7832,(R u7 Z719 7)⟩,⟨Z1734,(R (R Z5247 u86 86) u100 100),Z1734,Z1734⟩,⟨(R u51 Z2619 51),Z6794,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3696,Z7229,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z164,(R Z3927 u100 100),Z7417,Z164⟩,⟨(R u28 Z984 28),(R Z4838 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,(R (R Z5525 u93 93) u100 100),Z1963,Z1963⟩,⟨(R Z2876 u115 115),Z6911,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4141 u100 100),Z7572,(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R Z4972 u78 78) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5764,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z560 28),(R Z4408 u93 93),Z7722,(R u28 Z560 28)⟩,⟨(R Z1469 u30 30),(R Z5131 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,⟨Z3545,Z7147,Z3545,Z3545⟩⟩,⟨⟨Z780,Z4712,Z780,Z780⟩,⟨(R u43 Z1776 43),(R Z5273 u86 86),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u51 Z2673 51),Z6818,(R u51 Z2673 51),(R u51 Z2673 51)⟩,⟨Z3741,Z7272,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,Z7299,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4749 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z5421 u93 93),Z1830,Z1830⟩,⟨Z2735,(R Z6860 u111 111),Z2735,Z2735⟩⟩,⟨⟨Z247,Z4010,(R Z7480 u111 111),Z247⟩,⟨(R Z1020 u92 92),Z4880,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2013 71),(R Z5582 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6940,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4211 u86 86),Z7614,(R u65 Z422 65)⟩,⟨Z1235,(R Z5020 u78 78),Z1235,Z1235⟩,⟨(R (R Z2188 u110 110) u122 122),Z5848,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3378,Z7060,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4504 u100 100),Z7796,Z599⟩,⟨(R Z1605 u93 93),Z5175,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u43 Z2418 43),Z6748,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3595,Z7179,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R Z7340 u111 111),(R u1 Z39 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z4772 u86 86) u100 100),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1885,Z5457,Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z6879,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4052 u78 78),Z7516,(R u7 Z305 7)⟩,⟨Z1077,(R Z4910 u78 78),Z1077,Z1077⟩,⟨Z2048,(R Z5671 u100 100),Z2048,Z2048⟩,⟨(R (R Z3069 u107 107) u115 115),Z6975,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨Z481,(R Z4322 u100 100),Z7654,Z481⟩,⟨(R u28 Z1347 28),(R Z5062 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u43 Z2245 43),Z6115,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩,⟨⟨Z657,Z4560,Z7818,Z657⟩,⟨(R u65 Z1700 65),(R Z5219 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6774,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3661,Z7207,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R Z7389 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z972 28),Z4810,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z5491,Z1924,Z1924⟩,⟨(R u51 Z2843 51),Z6896,(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4095 u78 78),Z7550,(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z4936 u78 78) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u100 100),Z5710,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3231,Z7018,Z3231,Z3231⟩⟩,⟨⟨(R Z545 u107 107),Z4366,Z7699,(R Z545 u107 107)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5101,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2262,Z6635,Z2262,Z2262⟩,⟨Z3503,Z7114,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),Z4646,Z7842,(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),(R (R Z5254 u86 86) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u51 (R Z2634 u49 49) 51) u59 59),Z6800,(R (R u51 (R Z2634 u49 49) 51) u59 59),(R (R u51 (R Z2634 u49 49) 51) u59 59)⟩,⟨Z3712,Z7242,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z181,(R Z3974 u78 78),Z7437,Z181⟩,⟨(R u28 Z988 28),(R Z4845 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5531 u93 93) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2884,Z6919,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z364 71),Z4148,Z7583,(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R (R Z4991 u78 78) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z5770,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3325,Z7040,Z3325,Z3325⟩⟩,⟨⟨(R u28 Z566 28),(R Z4415 u93 93),(R Z7731 u111 111),(R u28 Z566 28)⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,⟨Z3551,Z7152,Z3551,Z3551⟩⟩,⟨⟨(R u96 Z790 96),Z4724,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5285 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u50 Z2678 50),(R Z6826 u111 111),(R u50 Z2678 50),(R u50 Z2678 50)⟩,⟨Z3758,Z7276,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R Z7304 u111 111),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4754 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5428 u93 93),Z1835,Z1835⟩,⟨(R Z2745 u49 49),Z6864,(R Z2745 u49 49),(R Z2745 u49 49)⟩⟩,⟨⟨Z264,Z4019,Z7490,Z264⟩,⟨Z1025,Z4886,Z1025,Z1025⟩,⟨(R Z2024 u111 111),(R Z5653 u100 100),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2947 57),Z6951,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4224 u86 86),(R Z7620 u111 111),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5034 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2196 43),Z5852,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3386,(R Z7065 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z611,(R Z4512 u100 100),Z7801,Z611⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5188,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2459,Z6752,Z2459,Z2459⟩,⟨Z3609,(R Z7185 u111 111),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7371,(R u65 Z62 65)⟩,⟨(R u51 Z926 51),(R Z4777 u86 86),(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1897,Z5465,Z1897,Z1897⟩,⟨(R u62 (R u50 Z2789 50) 62),Z6883,(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4062 u78 78),Z7533,(R u71 Z319 71)⟩,⟨Z1083,(R Z4917 u78 78),Z1083,Z1083⟩,⟨Z2053,(R Z5685 u100 100),Z2053,Z2053⟩,⟨Z3105,Z6986,Z3105,Z3105⟩⟩,⟨⟨(R Z490 u90 90),Z4331,Z7665,(R Z490 u90 90)⟩,⟨Z1378,(R Z5069 u86 86),Z1378,Z1378⟩,⟨(R u43 Z2249 43),Z6327,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3452,Z7084,Z3452,Z3452⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4581,(R Z7824 u111 111),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,(R (R Z5224 u86 86) u93 93),Z1706,Z1706⟩,⟨(R (R Z2556 u114 114) u115 115),Z6782,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3674,Z7220,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,Z7399,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z4815 u93 93),Z976,Z976⟩,⟨Z1931,Z5504,Z1931,Z1931⟩,⟨Z2855,Z6900,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z336 7),(R Z4113 u78 78),Z7560,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z4956 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5730,Z2083,Z2083⟩,⟨Z3255,Z7023,Z3255,Z3255⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4376 u93 93) u100 100),Z7708,(R u28 Z549 28)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5108 u93 93),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2287,(R Z6679 u111 111),Z2287,Z2287⟩,⟨Z3519,Z7124,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),Z4662,(R Z7846 u111 111),(R u71 Z742 71)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5258 u86 86),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R u51 (R Z2639 u49 49) 51) u59 59),Z6807,(R (R u51 (R Z2639 u49 49) 51) u59 59),(R (R u51 (R Z2639 u49 49) 51) u59 59)⟩,⟨Z3718,Z7263,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3980,Z7461,(R Z190 u100 100)⟩,⟨Z999,Z4849,Z999,Z999⟩,⟨(R u7 Z1984 7),(R Z5541 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z6924,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),Z4162,Z7601,(R u71 Z368 71)⟩,⟨(R Z1204 u32 32),(R (R Z4998 u78 78) u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5783,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,Z7045,Z3335,Z3335⟩⟩,⟨⟨Z577,(R Z4420 u93 93),Z7771,Z577⟩,⟨Z1569,Z5147,Z1569,Z1569⟩,⟨(R (R Z2346 u110 110) u125 125),Z6732,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,Z7156,Z3568,Z3568⟩⟩,⟨⟨Z802,Z4731,Z802,Z802⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5291 u86 86),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2683,Z6837,Z2683,Z2683⟩,⟨Z3762,Z7283,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7289,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4739 u78 78) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5308 u86 86),Z1823,Z1823⟩,⟨(R (R Z2714 u114 114) u115 115),Z6851,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3992,Z7470,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1008,Z4860,Z1008,Z1008⟩,⟨(R u7 Z1993 7),(R Z5549 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2910,Z6930,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z389 1),(R Z4196 u86 86),Z7606,(R u1 Z389 1)⟩,⟨Z1215,(R Z5005 u78 78),Z1215,Z1215⟩,⟨Z2164,Z5788,Z2164,Z2164⟩,⟨Z3355,(R Z7050 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z587,(R Z4484 u100 100),Z7782,Z587⟩,⟨(R u96 Z1584 96),Z5155,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2405,Z6741,Z2405,Z2405⟩,⟨Z3582,Z7165,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z7317 u111 111),(R u65 Z32 65)⟩,⟨(R u50 Z877 50),Z4761,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1840,(R Z5446 u100 100),Z1840,Z1840⟩,⟨(R (R Z2767 u118 118) u125 125),Z6869,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,Z4035,(R Z7498 u111 111),Z270⟩,⟨Z1047,Z4901,Z1047,Z1047⟩,⟨Z2035,(R Z5661 u100 100),Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z6957,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4245 u86 86),(R Z7627 u111 111),(R u26 Z452 26)⟩,⟨(R u26 Z1296 26),(R Z5052 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6007,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3422,Z7070,Z3422,Z3422⟩⟩,⟨⟨Z625,Z4541,Z7808,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5208 u86 86) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6759,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3627,Z7197,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z7380 u111 111),(R u65 Z67 65)⟩,⟨Z964,(R Z4799 u93 93),Z964,Z964⟩,⟨Z1905,Z5472,Z1905,Z1905⟩,⟨Z2827,Z6888,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4076 u78 78) u100 100),Z7542,(R u71 Z325 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z4923 u78 78) u86 86) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2064,(R Z5692 u100 100),Z2064,Z2064⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7009,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z514,Z4344,Z7674,Z514⟩,⟨Z1386,(R Z5090 u100 100),Z1386,Z1386⟩,⟨Z2254,Z6427,Z2254,Z2254⟩,⟨Z3470,Z7091,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),Z4624,Z7829,(R u7 Z713 7)⟩,⟨(R u50 Z1726 50),(R (R Z5232 u86 86) u93 93),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R u50 (R Z2584 u49 49) 50) u58 58),(R Z6790 u111 111),(R (R u50 (R Z2584 u49 49) 50) u58 58),(R (R u50 (R Z2584 u49 49) 50) u58 58)⟩,⟨Z3690,Z7225,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z156,Z3885,Z7409,Z156⟩,⟨(R u28 Z981 28),(R Z4823 u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,(R (R Z5521 u93 93) u100 100),Z1951,Z1951⟩,⟨(R Z2872 u115 115),Z6906,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4124 u86 86),Z7566,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z4965 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5750,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7029,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4394 u93 93),Z7719,(R u28 Z556 28)⟩,⟨Z1459,(R Z5127 u100 100),Z1459,Z1459⟩,⟨(R (R Z2293 u100 100) u107 107),Z6713,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3530,Z7143,Z3530,Z3530⟩⟩,⟨⟨Z771,Z4670,Z771,Z771⟩,⟨(R u43 Z1770 43),(R Z5267 u86 86),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u51 (R u50 Z2670 50) 51),Z6814,(R u51 (R u50 Z2670 50) 51),(R u51 (R u50 Z2670 50) 51)⟩,⟨Z3735,Z7268,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,Z7294,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4744 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z5312 u86 86),Z1827,Z1827⟩,⟨(R (R Z2718 u100 100) u114 114),Z6857,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u100 100),Z7475,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1017 u92 92),Z4866,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1998,(R Z5569 u93 93),Z1998,Z1998⟩,⟨(R (R Z2925 u118 118) u128 128),Z6937,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4206 u86 86) u100 100),Z7610,(R u65 Z415 65)⟩,⟨Z1227,(R Z5017 u78 78),Z1227,Z1227⟩,⟨(R (R Z2185 u110 110) u122 122),Z5835,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨(R Z596 u92 92),(R Z4488 u100 100),Z7786,(R Z596 u92 92)⟩,⟨(R u96 Z1589 96),Z5170,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u43 Z2412 43),(R Z6745 u111 111),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3591,(R Z7171 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7329 u111 111),(R u1 Z36 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4767,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1871,(R Z5452 u100 100),Z1871,Z1871⟩,⟨(R u62 Z2774 62),Z6876,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4044,Z7508,(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),(R Z4906 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2042,(R Z5668 u100 100),Z2042,Z2042⟩,⟨(R u121 Z3045 121),Z6966,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4314 u93 93),Z7637,(R u26 Z459 26)⟩,⟨(R u28 Z1343 28),(R Z5058 u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2242,Z6079,Z2242,Z2242⟩,⟨Z3428,Z7075,Z3428,Z3428⟩⟩,⟨⟨(R Z651 u93 93),Z4552,Z7814,(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5214 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6763,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3653,Z7203,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7385 u111 111),(R u65 Z71 65)⟩,⟨(R Z969 u115 115),Z4805,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1921,Z5486,Z1921,Z1921⟩,⟨Z2833,Z6893,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z329 71),(R Z4091 u78 78),Z7547,(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z4933 u78 78) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,(R Z5705 u100 100),Z2076,Z2076⟩,⟨(R u62 Z3181 62),Z7014,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z541 u107 107),Z4359,(R Z7679 u111 111),(R Z541 u107 107)⟩,⟨(R Z1390 u92 92),Z5095,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2259,Z6603,Z2259,Z2259⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z4643,Z7833,(R u7 Z720 7)⟩,⟨Z1743,(R (R Z5248 u86 86) u100 100),Z1743,Z1743⟩,⟨(R u51 Z2620 51),Z6795,(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3707,Z7231,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z165,Z3942,(R Z7420 u111 111),Z165⟩,⟨(R u28 Z985 28),(R Z4839 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5528 u93 93) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2877 u115 115),Z6912,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4142 u100 100),Z7573,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z4976 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5765,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z562 28),(R Z4411 u93 93),(R Z7724 u111 111),(R u28 Z562 28)⟩,⟨(R Z1470 u30 30),(R Z5134 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2316 u46 46),Z6719,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩,⟨⟨(R Z782 u32 32),Z4716,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u51 Z1777 51),(R Z5274 u86 86),(R u51 Z1777 51),(R u51 Z1777 51)⟩,⟨(R u51 Z2674 51),Z6822,(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3750,Z7273,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,Z7300,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4750 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5423 u93 93),Z1831,Z1831⟩,⟨(R Z2740 u49 49),Z6861,(R Z2740 u49 49),(R Z2740 u49 49)⟩⟩,⟨⟨Z261,Z4011,(R Z7483 u111 111),Z261⟩,⟨(R Z1021 u92 92),Z4881,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2016 71),(R Z5583 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6941,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4214 u86 86),(R Z7615 u111 111),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5029 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u43 Z2191 43),Z5849,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3382,Z7061,Z3382,Z3382⟩⟩,⟨⟨Z602,(R Z4506 u100 100),Z7798,Z602⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5176,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u43 Z2420 43),Z6749,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3596,Z7180,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,Z7347,(R u1 Z40 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4773 u86 86),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1893,Z5460,Z1893,Z1893⟩,⟨(R u62 (R u50 Z2783 50) 62),Z6880,(R u62 (R u50 Z2783 50) 62),(R u62 (R u50 Z2783 50) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4053 u78 78) u86 86),Z7518,(R u7 Z314 7)⟩,⟨Z1079,(R Z4911 u78 78),Z1079,Z1079⟩,⟨Z2049,(R Z5680 u100 100),Z2049,Z2049⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4323 u100 100),Z7660,(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1349 28),(R Z5063 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u43 Z2246 43),Z6175,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3446,(R Z7079 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z663,Z4562,Z7819,Z663⟩,⟨(R u65 Z1701 65),(R Z5220 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6776 u111 111),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3663,Z7208,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R Z7392 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z4811,Z973,Z973⟩,⟨Z1925,Z5492,Z1925,Z1925⟩,⟨Z2849,Z6897,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z333 71),(R Z4096 u78 78),Z7552,(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R Z4952 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5714,Z2080,Z2080⟩,⟨(R (R Z3232 u59 59) u64 64),Z7020,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z546,Z4368,Z7705,Z546⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R Z5103 u93 93) u100 100),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2280,Z6639,Z2280,Z2280⟩,⟨Z3505,(R Z7115 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),Z4648,(R Z7843 u111 111),(R u71 Z733 71)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5255 u86 86) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R u51 (R Z2635 u49 49) 51) u59 59),Z6801,(R (R u51 (R Z2635 u49 49) 51) u59 59),(R (R u51 (R Z2635 u49 49) 51) u59 59)⟩,⟨Z3713,Z7259,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z184,(R Z3975 u78 78),Z7438,Z184⟩,⟨Z989,(R Z4846 u100 100),Z989,Z989⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5532 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2885,Z6920,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z365 71),Z4150,(R Z7585 u111 111),(R u71 Z365 71)⟩,⟨Z1182,(R (R Z4992 u78 78) u100 100),Z1182,Z1182⟩,⟨Z2136,Z5771,Z2136,Z2136⟩,⟨Z3326,Z7041,Z3326,Z3326⟩⟩,⟨⟨Z573,(R Z4416 u93 93),Z7732,Z573⟩,⟨Z1564,Z5141,Z1564,Z1564⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6725,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3563,Z7153,Z3563,Z3563⟩⟩,⟨⟨Z791,Z4727,Z791,Z791⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5288 u86 86),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u50 Z2679 50),Z6832,(R u50 Z2679 50),(R u50 Z2679 50)⟩,⟨Z3759,Z7277,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7305,(R u65 Z28 65)⟩,⟨Z859,(R Z4756 u100 100),Z859,Z859⟩,⟨Z1836,(R Z5429 u93 93),Z1836,Z1836⟩,⟨Z2757,Z6865,Z2757,Z2757⟩⟩,⟨⟨Z266,Z4020,Z7492,Z266⟩,⟨Z1028,Z4887,Z1028,Z1028⟩,⟨Z2030,(R Z5655 u100 100),Z2030,Z2030⟩,⟨(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59),Z6952,(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4227 u86 86),Z7621,(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5038 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2198 43),Z5869,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3388,Z7066,Z3388,Z3388⟩⟩,⟨⟨Z615,Z4514,Z7802,Z615⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5189,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2461,Z6755,Z2461,Z2461⟩,⟨Z3610,Z7188,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,Z7372,(R u65 Z63 65)⟩,⟨(R u51 Z935 51),(R Z4780 u86 86),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1899,Z5466,Z1899,Z1899⟩,⟨(R u62 (R u50 Z2790 50) 62),Z6884,(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4064 u78 78),(R Z7536 u111 111),(R u71 Z320 71)⟩,⟨Z1086,(R Z4918 u78 78),Z1086,Z1086⟩,⟨Z2054,(R Z5686 u100 100),Z2054,Z2054⟩,⟨(R (R Z3118 u122 122) u128 128),Z6987,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4332,Z7667,(R (R Z491 u78 78) u90 90)⟩,⟨Z1379,(R Z5070 u86 86),Z1379,Z1379⟩,⟨(R u43 Z2250 43),Z6331,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3454,Z7086,Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4582,Z7825,(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R (R Z5225 u86 86) u93 93),Z1712,Z1712⟩,⟨(R u50 Z2576 50),Z6785,(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3675,Z7221,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,Z7400,(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R Z4816 u93 93),Z977,Z977⟩,⟨Z1937,Z5505,Z1937,Z1937⟩,⟨Z2859,Z6901,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z337 7),(R Z4114 u78 78),(R Z7561 u111 111),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z4959 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5736,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7024 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z551,(R Z4383 u93 93),Z7712,Z551⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5111 u93 93),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6683,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3521,(R Z7125 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),Z4663,(R Z7847 u111 111),(R u71 Z745 71)⟩,⟨Z1765,(R Z5261 u86 86),Z1765,Z1765⟩,⟨Z2666,Z6810,Z2666,Z2666⟩,⟨Z3719,Z7264,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3982 u86 86),Z7462,(R Z191 u100 100)⟩,⟨Z1000,Z4852,Z1000,Z1000⟩,⟨(R u7 Z1986 7),(R Z5543 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2899 u64 64),Z6925,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4164,(R Z7602 u111 111),(R u71 Z369 71)⟩,⟨Z1205,(R (R Z4999 u78 78) u100 100),Z1205,Z1205⟩,⟨(R (R Z2159 u46 46) u58 58),Z5784,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z7046,Z3337,Z3337⟩⟩,⟨⟨Z579,(R Z4470 u100 100),Z7772,Z579⟩,⟨(R Z1574 u32 32),Z5149,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6733,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3569,Z7157,Z3569,Z3569⟩⟩,⟨⟨(R u96 Z803 96),(R Z4733 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1819,(R Z5295 u86 86),Z1819,Z1819⟩,⟨Z2685,Z6838,Z2685,Z2685⟩,⟨Z3763,(R Z7284 u111 111),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41121 ok41121)
