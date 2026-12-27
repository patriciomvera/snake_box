import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s41261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 7305658327697637818380) (lf 57349)) (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8486529194683838267446) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 1130494776270176282) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740205138888510980100) (lf 864785690750451723) (lf 792716003695263766) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 13422805064) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1116998268758081600) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 1116998270033264704) (lf 127555698212902) (lf 1187981)) (node (lf 11437512784544503578646) (lf 7822338316140471222316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107603027) (lf 1008922871877861460) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 134703462678598) (lf 3326221) (lf 3326221))) (node (node (lf 828746454143238280) (lf 774702704831594520) (lf 127558248497246) (lf 828746454143238280)) (node (lf 106115691372703) (lf 123151745499188) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 1130534357481406472) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440961) (lf 828759097586614280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204357) (lf 837753097467133963) (lf 127555697999884) (lf 1204357)) (node (lf 1026915284114751620) (lf 13690830900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 8412616119798322495546) (lf 13893181639) (lf 13893181639)) (node (lf 7449960551) (lf 1103475378200330276) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269899) (lf 109960223064116) (lf 127553415872534) (lf 1269899)) (node (lf 3154468903) (lf 15033172058) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 109958277054536) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315284712) (lf 1130514568956166192) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 112157300195339) (lf 127555698245674) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1116987273641672748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134154714497172) (lf 126450951569498) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162395) (lf 134704133767248) (lf 3162395) (lf 3162395))) (node (node (lf 12684845205) (lf 7822239225953552613400) (lf 8781587035567761784900) (lf 12684845205)) (node (lf 106115691389105) (lf 7527109351664846848054) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 855758701897170952) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 425995) (lf 7674584206371291693076) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 102261695660090) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449747505) (lf 1103512761596231716) (lf 7449747505) (lf 7449747505))) (node (node (lf 253963) (lf 954863185889493046) (lf 828755800930730020) (lf 253963)) (node (lf 8781505959783715651750) (lf 15436071014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 954875277229064268) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640382) (lf 134704134553680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108257235077) (lf 9060728922) (lf 1071957878195994672) (lf 117108257235077)) (node (lf 1414164371814629418) (lf 100062672109620) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 1117019159881777254) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 6272523563778688778248) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 864774698452910104) (lf 999913472794493008) (lf 10671579287)) (node (lf 5033746499) (lf 7822320307239519846454) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1130500273425743892) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375461) (lf 5534689831825006821388) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 891794095985967124) (lf 11074183301)) (node (lf 837765199746654346) (lf 116561118134336) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130517866820010022) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 1008908580441292858) (lf 127555698196516) (lf 1695883)) (node (lf 3959857203) (lf 819749697295401004) (lf 3959857203) (lf 3959857203)) (node (lf 6510223433) (lf 9150593979034708475980) (lf 6510223433) (lf 6510223433)) (node (lf 3350935) (lf 138004280098878) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 936853188446388286) (lf 6715326495144419672198)) (node (lf 1548461) (lf 1008916274136809524) (lf 1548461) (lf 1548461)) (node (lf 6107521051) (lf 138001058430984) (lf 6107521051) (lf 6107521051)) (node (lf 3522869) (lf 6493947543058389352456) (lf 3522869) (lf 3522869))) (node (node (lf 1843393) (lf 954846691000483864) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 8412670160794827784246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 1130493676490096662) (lf 131407277777095) (lf 131407277777095)) (node (lf 3441009) (lf 7305586270103599759372) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548869) (lf 3441023) (lf 7010528436916257636364) (lf 548869)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1035927978309894198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080077512) (lf 138001058578458) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 110511187370117) (lf 954857684640038919) (lf 101165136805910) (lf 110511187370117)) (node (lf 130303739076749) (lf 125358016593996) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 918844281186779208) (lf 5167996997) (lf 5167996997)) (node (lf 2040055) (lf 1130525563669954602) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 954873077803057163) (lf 7674737338654227218470) (lf 11879456905)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 1035944469642133588) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 134705745281094) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 774702707247513624) (lf 1044943977952362558) (lf 50031738707987)) (node (lf 864796144299327662) (lf 1026943867054456884) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 7674638242969750470664) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 954846692946640920) (lf 891789697939456012) (lf 1204359)) (node (lf 10847144907794593103878) (lf 15301640244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503843527) (lf 918836584605384762) (lf 15503843527) (lf 15503843527)) (node (lf 8523735119) (lf 134702523777060) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887652990688889487364) (lf 9328869428) (lf 7453250302382673575962) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 16643981402) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 1008916274808094792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105595) (lf 138000521166896) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1026937269984591883) (lf 7674737340853250474026) (lf 12013756563)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 8486529217773582450784) (lf 14967005335) (lf 14967005335)) (node (lf 3293467) (lf 1103512764549021776) (lf 3293467) (lf 3293467))) (node (node (lf 103364428988556) (lf 819738702179123224) (lf 1044946177512521798) (lf 103364428988556)) (node (lf 17248559295) (lf 837769593363054646) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 137998105247756) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 882780299661443080) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 7453277320681902964756) (lf 2483134469)) (node (lf 58827831894059) (lf 105565599039546) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107132035271) (lf 1035930175990972474) (lf 128107132035271) (lf 128107132035271)) (node (lf 24696717360) (lf 1103478676869480486) (lf 24696717360) (lf 24696717360))) (node (node (lf 385031) (lf 100064887128118) (lf 1044928583044513828) (lf 385031)) (node (lf 4362477613) (lf 837764092583641132) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 954875278302806092) (lf 16040730831) (lf 16040730831)) (node (lf 17249018049) (lf 16443572408) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 1117015860944044043) (lf 882802289893998640) (lf 30238650343447)) (node (lf 105015911276699) (lf 954865381221548084) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 1103463281693196296) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391789) (lf 828743704423596040) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 8265042148516679974936) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 900819988146356278) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 1103490770289606676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539301) (lf 6272559594774731063308) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 1106026) (lf 936830092259754004) (lf 1105927)) (node (lf 26941055131685) (lf 126456722931776) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 9150539929242110165056) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 134705745018918) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 1116994971498381370) (lf 936838888352776228) (lf 1433759)) (node (lf 12282388627) (lf 7822257251347178405932) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1026932873683042380) (lf 123709085573321) (lf 123709085573321)) (node (lf 3383707) (lf 1130514570298343492) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 891820490707484740) (lf 48929945346057)) (node (lf 69823350956087) (lf 954875276826345524) (lf 69823350956087) (lf 69823350956087)) (node (lf 745557) (lf 1103490769484300296) (lf 745557) (lf 745557)) (node (lf 3359035) (lf 6493992579054663139336) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880251703440) (lf 1026904284635807768) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125907571876035) (lf 954863185017077814) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 138001058545686) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 6493947545257412608012) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 1105931) (lf 828759097855049740) (lf 286731)) (node (lf 10773132750418740527108) (lf 126455380754476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 1130514567479771162) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 900803497552822404) (lf 94565113888779) (lf 7674737329858134196246) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 13691240524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 954873078205808712) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023607) (lf 134702523875376) (lf 2023607) (lf 2023607))) (node (node (lf 14027202705) (lf 109960223506504) (lf 1044946175365038118) (lf 14027202705)) (node (lf 105015642841255) (lf 8412670155297269645356) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704933445) (lf 1117009264277127252) (lf 5704933445) (lf 5704933445)) (node (lf 3195157) (lf 1103496271471706186) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 918817891967991832) (lf 7674737355146901635140) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1035953265466703924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490641) (lf 1103475376589717516) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162439) (lf 855785093397463048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 1035911486239457304) (lf 909804096448970764) (lf 1335435)) (node (lf 100617059360931) (lf 1032244) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 918836587021303866) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 1103490771363348516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11611021453) (lf 136348502523956) (lf 101165405241370) (lf 11611021453)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (node (lf 2105581) (lf 1103512762401538096) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 123154362794074) (lf 127554758049834) (lf 46732801155093)) (node (lf 136352328261814) (lf 1035922480751755308) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716375) (lf 1035951068054077536) (lf 16577716375) (lf 16577716375)) (node (lf 3211559) (lf 134706147213400) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 8264979098121896673304) (lf 999907975236354118) (lf 6375596059)) (node (lf 12953526449) (lf 7527136373262611120182) (lf 12953526449) (lf 12953526449)) (node (lf 195719848542276) (lf 1130534357749841932) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539285) (lf 891787498916200456) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 13691314252) (lf 891813891221798932) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 12482986042) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 7822320312737077985344) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 1130507971215212582) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 864793392365174842) (lf 7305703376888051138596) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 94565113954348) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 1026932871938129996) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 1130511271360757822) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 1117019160485757030) (lf 1044943977012838448) (lf 10256632915856673923078)) (node (lf 9224227824150619963546) (lf 900825483422728244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426767385) (lf 1103472077786349576) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178801) (lf 666607517547266056) (lf 3178801) (lf 3178801))) (node (node (lf 1843359) (lf 7822338305145354944536) (lf 1843359) (lf 1843359)) (node (lf 14161633475) (lf 8265060179407863906358) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130517865612050452) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 7231790286609372577804) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 16643981323) (lf 999880487445659668) (lf 581639)) (node (lf 1351106279510458404) (lf 112163608428616) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 105560230543424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1103478677137915946) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 900825483422728203) (lf 8191147093527231856678) (lf 1187857)) (node (lf 169328347856932) (lf 7822284272944942678060) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085524113) (lf 1117004866230616140) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 138001863344196) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462613) (lf 126454038577176) (lf 127556637884486) (lf 101715094462613)) (node (lf 96111964126363120197550110) (lf 112157300195380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 696397) (lf 1103496267042521096) (lf 696397) (lf 696397)) (node (lf 3522875) (lf 7305658325498614562824) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 100062672404534) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 1103496267982045206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375481) (lf 8191048000041778364428) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 774702701744422923) (lf 8191147079233580695564) (lf 548899)) (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736542807803314182) (lf 8412580091001303466042) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676909) (lf 138004279803930) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 94566456066059) (lf 1044946174291296278) (lf 221195)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 954873080621727816) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161176) (lf 1130511270421233712) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 112159514902604) (lf 1044931881982099498) (lf 1812127763)) (node (lf 135802505322647) (lf 954857687458938924) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704818709) (lf 1117015860944044122) (lf 5704818709) (lf 5704818709)) (node (lf 3227927) (lf 134705745313866) (lf 3227927) (lf 3227927))) (node (node (lf 1269909) (lf 1026904284635496472) (lf 7674755369545411149892) (lf 1269909)) (node (lf 175926223028272) (lf 136347495776308) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668560) (lf 134702523580428) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293511) (lf 101164197281800) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 11543830572) (lf 7010438369321756573716) (lf 1597603)) (node (lf 819750800901554310) (lf 112162400469046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 954865384040333370) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 1130517866685792292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046280383705464964) (lf 837769595309211702) (lf 6494001601647080685604) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 1035937873914544200) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 134703329247300) (lf 1941693) (lf 1941693))) (node (node (lf 10268876947) (lf 9329000538) (lf 909828291610361904) (lf 10268876947)) (node (lf 136352328261784) (lf 900819985864507444) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254024700054) (lf 1035953265735155812) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326247) (lf 134706148212846) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 7822284261949826400280) (lf 936859779073704010) (lf 1302683)) (node (lf 9445602264933595545776) (lf 8412580088802280210486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425541) (lf 1103473178103300116) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277151) (lf 936823495189987336) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 15033171975) (lf 855765298966937620) (lf 13221568645)) (node (lf 102815948431523) (lf 12483117114) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560226109437932765320) (lf 900825487046672448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2056437) (lf 1130512369261789222) (lf 2056437) (lf 2056437))) (node (node (lf 1433745) (lf 954865384912748602) (lf 8191147092427720228900) (lf 1433745)) (node (lf 105564995960976) (lf 7822239236948668891180) (lf 105564995960976) (lf 105564995960976)) (node (lf 1712209) (lf 112158642487372) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 1130517868430622782) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 136348502573176) (lf 999895880608448560) (lf 12282175639)) (node (lf 12685107373) (lf 1116998268757737524) (lf 12685107373) (lf 12685107373)) (node (lf 6376087635) (lf 1130496974085505032) (lf 6376087635) (lf 6376087635)) (node (lf 3375413) (lf 7231799291609604079624) (lf 3375413) (lf 3375413))) (node (node (lf 1581209) (lf 918817895323631640) (lf 1581209) (lf 1581209)) (node (lf 46734412161093) (lf 9150503894947532996662) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 138004279754772) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309935) (lf 666609716570521612) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 94567328546860) (lf 7674584207470803320854) (lf 1630343)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 927853687049044106) (lf 1008911876761583680) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 1103489672254357546) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 954868683447631936) (lf 909828290939273254) (lf 3288473609)) (node (lf 169328347742228) (lf 900814489514475564) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 116555346821204) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 1130534361507938372) (lf 3195149) (lf 3195149))) (node (node (lf 10268876937) (lf 774702702281457688) (lf 114361558040656) (lf 10268876937)) (node (lf 106115691405495) (lf 1008922871206674484) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451359) (lf 1130525561388253192) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 7231889363602151653384) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 83571340296216) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 8486511180285328752694) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608659657) (lf 134705744887830) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473785) (lf 7674584201973245181964) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 7453232280287582666764) (lf 90117)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 1026920777712959542) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108541542600) (lf 1130496975293464602) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205143286557491204) (lf 900814492534374444) (lf 1044931880639922198) (lf 9740205143286557491204)) (node (lf 103915728511141) (lf 116561923440716) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 105561572851776) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 1130517867088445482) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 105561572507659) (lf 1071957877524906022) (lf 11879456909)) (node (lf 101717107957927) (lf 918828888023990316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 9150593983432754987092) (lf 1745107) (lf 1745107)) (node (lf 3162383) (lf 138001997561926) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8264916047727113371672) (lf 130857454469230) (lf 1269787)) (node (lf 105015911309487) (lf 7114276916) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 1103463281961631756) (lf 15101321423) (lf 15101321423)) (node (lf 3473729) (lf 7231916385199915925512) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335429) (lf 864774695634010123) (lf 855760900920426508) (lf 1335429)) (node (lf 125355869642884) (lf 14227767348) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 8486403096093294919738) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735147) (lf 1130496975964553252) (lf 8523735147) (lf 8523735147))) (node (node (lf 1400971) (lf 109960491499572) (lf 1044957169407737878) (lf 1400971)) (node (lf 4228243499) (lf 15301640282) (lf 4228243499) (lf 4228243499)) (node (lf 1062963875027697860) (lf 1117002666804461640) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153058410315284664) (lf 1103496269726875696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403111059) (lf 112159515033676) (lf 7305793452179133595690) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 94566456442924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 126452293746778) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195163) (lf 138002668650576) (lf 3195163) (lf 3195163))) (node (node (lf 1220749) (lf 819738701105381400) (lf 999906875724726340) (lf 1220749)) (node (lf 12953575609) (lf 837769592289312822) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 1130514566540247052) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 7305793433487435923464) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 1138740) (lf 828753600833699860) (lf 2483101701)) (node (lf 1400875) (lf 12214681654) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 102263037837370) (lf 114912455614661) (lf 114912455614661)) (node (lf 24696963152) (lf 1130534359360454692) (lf 24696963152) (lf 24696963152))) (node (node (lf 385035) (lf 100064886997046) (lf 7010528450110397169700) (lf 385035)) (node (lf 1450033) (lf 16643981418) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8265096220299510841420) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563509310) (lf 138002669437008) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14295408773) (lf 9329164378) (lf 1044939578966261808) (lf 14295408773)) (node (lf 1414164371814629402) (lf 1116992771199516724) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332377) (lf 136347898544234) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309867) (lf 6493884492663606050824) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 864774699795087384) (lf 127557308186704) (lf 12819095707)) (node (lf 13356277955) (lf 900819987072614454) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 134702523645972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391845) (lf 5682263784414951669772) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 8191246162823429537812) (lf 13221666949)) (node (lf 837764100167843978) (lf 12885639232) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50033081294923) (lf 954868680159297600) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 134701315194918) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 7305793448880598712356) (lf 1302663)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1008918475173527628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3449251) (lf 1130534361105285182) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 105563317338136) (lf 104465953390654) (lf 1253401)) (node (lf 1564735) (lf 1026930672914726964) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1130507969201946632) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359031) (lf 7305604282303086018568) (lf 3359031) (lf 3359031))) (node (node (lf 12953264273) (lf 9150539907251877609496) (lf 12953264273) (lf 12953264273)) (node (lf 97926681079912863791333380) (lf 8486457137089800208438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 1130494776001740822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457393) (lf 1044917586317459468) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155655) (lf 3473791) (lf 7453250294686092181516) (lf 155655)) (node (lf 29140078338083) (lf 11543461932) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670170696942895236) (lf 1116992771199942710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 1130507970409906202) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 684626317392527492) (lf 954857688062918700) (lf 1071957876451164182) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 126457528238156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 134705745051690) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 1008916276754251848) (lf 891803991590617126) (lf 14026940553)) (node (lf 101717107859607) (lf 918828890439909420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 1035944470984310868) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 138004280164422) (lf 3293455) (lf 3293455))) (node (node (lf 10404224882845061103626) (lf 819738698689445912) (lf 1044946176975650878) (lf 10404224882845061103626)) (node (lf 864796144299327646) (lf 123152416636980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338137) (lf 1103472078054785036) (lf 6510338137) (lf 6510338137)) (node (lf 3195205) (lf 792708307113869320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 83572212580376) (lf 8191246158425383026700) (lf 1335431)) (node (lf 10847144912192639614982) (lf 15435874356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 138001058660388) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797105876965343236) (lf 123154362794036) (lf 7305703371390492999706) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 1032282) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027648652) (lf 9150593976835685220424) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 1130525564072607792) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 116555346771979) (lf 1044943976610185258) (lf 14161240211)) (node (lf 136901614297241) (lf 1008900882987483180) (lf 136901614297241) (lf 136901614297241)) (node (lf 14161600663) (lf 1026943867457142880) (lf 14161600663) (lf 14161600663)) (node (lf 3326235) (lf 1130534362313244752) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 7527109335172172431384) (lf 936857580050448454) (lf 1302559)) (node (lf 106115557171377) (lf 9150422830154240180278) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1130525561656688652) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 8781532959386884407304) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 7674638249566820237332) (lf 4630618117)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614601) (lf 1035930177333149754) (lf 114912455614601) (lf 114912455614601)) (node (lf 974947) (lf 1130500274633703462) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 1116992772475125814) (lf 828759099465662500) (lf 385055)) (node (lf 4362477585) (lf 954857684640104492) (lf 4362477585) (lf 4362477585)) (node (lf 13893198023) (lf 9150539935839179931724) (lf 13893198023) (lf 13893198023)) (node (lf 17248821441) (lf 16846225592) (lf 17248821441) (lf 17248821441))) (node (node (lf 84022336846697872777953286) (lf 125351439925259) (lf 7674737344151785357360) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 1026922976333217844) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 1130484879457419272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440941) (lf 7010429355525432049672) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 900803495471939608) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 9150485880549023481910) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1130512368053829652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359079) (lf 6493920523659648335884) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 868363) (lf 8191291198819703324692) (lf 73735)) (node (lf 26941055131661) (lf 12885770304) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 954868682575216704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 138004279902246) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 102263642112058) (lf 127554355396644) (lf 1695903)) (node (lf 12550824099) (lf 837764094731173932) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1035940071595622476) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178761) (lf 1103496271069052996) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 10201284632) (lf 107764488273988) (lf 48929945329673)) (node (lf 69823216705591) (lf 112156226453556) (lf 69823216705591) (lf 69823216705591)) (node (lf 745549) (lf 1130512367248523272) (lf 745549) (lf 745549)) (node (lf 3391803) (lf 7305649318299359805448) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 83569997987864) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1008906378532306998) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1130507970141470742) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391859) (lf 7010456379322219577356) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 100064618266635) (lf 7010555458514021908492) (lf 548875)) (node (lf 10773348923200854310916) (lf 11543593004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 7527136375461634375738) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545428901930) (lf 1130517866014703642) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 900803498022609030) (lf 94567328989228) (lf 891795195497594902) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 14227816532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 8265096218100487585864) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 138001058758704) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 954875276826345483) (lf 936839987864404006) (lf 1204243)) (node (lf 105015642841239) (lf 8486457131592242069548) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385285) (lf 1026943867054456922) (lf 5973385285) (lf 5973385285)) (node (lf 3227925) (lf 1130517869235929162) (lf 3227925) (lf 3227925))) (node (node (lf 12550660251) (lf 954846689523826712) (lf 891820484265033796) (lf 12550660251)) (node (lf 1581121) (lf 125352782102580) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130496974353940492) (lf 15101321425) (lf 15101321425)) (node (lf 3211591) (lf 882806691161735176) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 1116976279532273688) (lf 1044946173620207628) (lf 1597579)) (node (lf 127005338427555) (lf 102266795671606) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 954865381624414266) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361574202983892762670) (lf 1130512369127571492) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11610988677) (lf 136348770959412) (lf 127555698114586) (lf 11610988677)) (node (lf 16040468655) (lf 15033417824) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 1026930674659786824) (lf 6376005711) (lf 6376005711)) (node (lf 2105533) (lf 1130534360165761072) (lf 2105533) (lf 2105533))) (node (node (lf 10182836929063844724740) (lf 123154631229530) (lf 855785096081817648) (lf 10182836929063844724740)) (node (lf 1116998273120780440) (lf 1116987273641803820) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135254830104774) (lf 1117015860944126048) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227943) (lf 138004682096728) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 837753100688637976) (lf 127556637098054) (lf 4228112407)) (node (lf 141300197695665) (lf 7822284278442500816950) (lf 141300197695665) (lf 141300197695665)) (node (lf 195719848542244) (lf 1130485979774369812) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178841) (lf 8191246156226359771144) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 13690830859) (lf 101165002588180) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 123157785346106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595131529) (lf 900825484630753344) (lf 128106595131529) (lf 128106595131529)) (node (lf 679987) (lf 1103489671985922086) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 918836583665713163) (lf 7453277329477995986980) (lf 1187979)) (node (lf 864788446912544912) (lf 1116987273641361452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 1035940071327088716) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 1130512370872401982) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 126452293746699) (lf 909823887658270768) (lf 10256632915856606773254)) (node (lf 9224218816401005428890) (lf 954868679756480564) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987481672) (lf 1130493675550572552) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211569) (lf 8191020976244990836744) (lf 3211569) (lf 3211569))) (node (node (lf 12953313433) (lf 918817892907712536) (lf 12953313433) (lf 12953313433)) (node (lf 15235375299) (lf 8412634131997808754742) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 134700107235348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7305577262904345001996) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 1106046) (lf 127553281654804) (lf 1122439)) (node (lf 1351106279510458380) (lf 116561655005256) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113813212455107) (lf 1116998268757950528) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 1130500274902138922) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 918839882200645643) (lf 855785095410728998) (lf 1140957193)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322191048) (lf 1008922871206723668) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293449) (lf 1130525565414785092) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 10201415704) (lf 1071965575314260038) (lf 10268893321)) (node (lf 96114251527134608856825886) (lf 1117004865827602484) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1826911) (lf 1130517864806744072) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 7674593206973476683784) (lf 3211583) (lf 3211583))) (node (node (lf 3422904355) (lf 9150593950447406153752) (lf 3422904355) (lf 3422904355)) (node (lf 125907840344261) (lf 1116992771199811638) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1130517865746268182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408249) (lf 8781343810401557757964) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702708119928856) (lf 1044931879968833548) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 12482723892) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736546106405347334) (lf 864793390150582330) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906480301) (lf 1130534358689366042) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 100064618266676) (lf 936831191771381782) (lf 352267)) (node (lf 3288719399) (lf 14227947604) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 1008916274136957000) (lf 130306155323589) (lf 130306155323589)) (node (lf 25233924184) (lf 1103490772168654896) (lf 25233924184) (lf 25233924184))) (node (node (lf 10134659219) (lf 1008918475777507404) (lf 855785095679164458) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1008900880974168108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544182333624451366932) (lf 123153758814298) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277079) (lf 138004280197194) (lf 3277079) (lf 3277079))) (node (node (lf 1269901) (lf 83569997676568) (lf 909834882774548548) (lf 1269901)) (node (lf 21475369008) (lf 8456585268) (lf 21475369008) (lf 21475369008)) (node (lf 6913040483) (lf 138001058463756) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 127555697967112) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 1044917586854330388) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 116560447045686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 1008908577555562554) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040706222) (lf 134701180977188) (lf 16040706222) (lf 16040706222))) (node (node (lf 139275) (lf 837769595577647158) (lf 828753601907441700) (lf 139275)) (node (lf 12819226791) (lf 15301853284) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1117002666804592712) (lf 7449731147) (lf 7449731147)) (node (lf 1153058959936815292) (lf 134703463465030) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 117108257235091) (lf 136347495645195) (lf 936849889374634032) (lf 117108257235091)) (node (lf 1531963) (lf 954863182198259764) (lf 1531963) (lf 1531963)) (node (lf 135254830006422) (lf 1035953267077333092) (lf 135254830006422) (lf 135254830006422)) (node (lf 3162411) (lf 138004683096174) (lf 3162411) (lf 3162411))) (node (node (lf 1302679) (lf 864774697379168280) (lf 1044949476315889738) (lf 1302679)) (node (lf 1597507) (lf 864791191127326774) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 1130494775867523092) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293535) (lf 1044949471886704648) (lf 3293535) (lf 3293535)))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 1044939577087213588) (lf 10000375941)) (node (lf 102816082649251) (lf 12483280954) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044945627757707400) (lf 7822338327135587500096) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007267) (lf 1103492970520854566) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 102263641817146) (lf 1044931881579446308) (lf 1695889)) (node (lf 105564995944592) (lf 819749696221659180) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523156041) (lf 8412724216084984234060) (lf 44535523156041) (lf 44535523156041)) (node (lf 3260675) (lf 138001460691006) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 94568200896536) (lf 127555160703024) (lf 100615985488019)) (node (lf 1548475) (lf 918844280247222324) (lf 1548475) (lf 1548475)) (node (lf 6376087627) (lf 1103478674856214536) (lf 6376087627) (lf 6376087627)) (node (lf 3391797) (lf 7305586267904576503816) (lf 3391797) (lf 3391797))) (node (node (lf 1843353) (lf 954846689926742040) (lf 1843353) (lf 1843353)) (node (lf 55530505183301) (lf 918834387998048310) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 1103512760522489876) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342703) (lf 8191020978444014092300) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122313) (lf 819749699509993516) (lf 828753600967917590) (lf 1122313)) (node (lf 97318390292621) (lf 126457259802696) (lf 97318390292621) (lf 97318390292621)) (node (lf 113263389532298) (lf 8486529200181396406336) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007253) (lf 1130511270018580522) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 1008911878976176192) (lf 936849888703545382) (lf 5435957257)) (node (lf 1499191) (lf 900814490588217388) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 1117009263874228308) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 1130514570432561222) (lf 3244301) (lf 3244301))) (node (node (lf 12416393365) (lf 7379472332187444281368) (lf 127557308973136) (lf 12416393365)) (node (lf 106115691405487) (lf 116555346772020) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 134705744773128) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 7305676339897124077576) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 1116976278928293912) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1008906379203444790) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 138004279771158) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539321) (lf 738667310608580620) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7674593209172499939340) (lf 155653)) (node (lf 15235113123) (lf 109962706092076) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 1026920779055136822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 1130500273828397082) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205143287027277830) (lf 900814492802809900) (lf 855785094336987158) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 13690945612) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 1116998269160849472) (lf 5436448843) (lf 5436448843)) (node (lf 8523800631) (lf 134701583630378) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 918844280247222283) (lf 7674728331454972461094) (lf 14026940557)) (node (lf 101717107957911) (lf 8265060173910305767468) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 1008922873220038740) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 1103503967784779846) (lf 3211535) (lf 3211535))) (node (node (lf 50029859659795) (lf 774702705905336344) (lf 7674728344649111994430) (lf 50029859659795)) (node (lf 105015911309471) (lf 136347495645236) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 1130484879725854732) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 7305703361494888349704) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597573) (lf 900803497418096664) (lf 7453376395475658784780) (lf 1597573)) (node (lf 1368103) (lf 737332) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 900822188511789114) (lf 15503794375) (lf 15503794375)) (node (lf 7449960527) (lf 1103478676735262756) (lf 7449960527) (lf 7449960527))) (node (node (lf 1663115) (lf 112159514787892) (lf 6493992588950267789338) (lf 1663115)) (node (lf 7449468971) (lf 15435874394) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 109959619231816) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1121531563521933496) (lf 1130517867491098672) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 1117004867103031372) (lf 7674728333653995716650) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8412724198492798189612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134154714382484) (lf 8456585306) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244315) (lf 1130525566220091472) (lf 3244315) (lf 3244315))) (node (node (lf 1548437) (lf 8264961083723387158552) (lf 127556502880324) (lf 1548437)) (node (lf 12953575601) (lf 8264979114614571089974) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 1103496267310956556) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 7453367386077380771848) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 7674593213570546450452) (lf 4630585349)) (node (lf 58827026571307) (lf 136351656640566) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595147973) (lf 1008908579568877626) (lf 128106595147973) (lf 128106595147973)) (node (lf 24696963120) (lf 1103475378334548006) (lf 24696963120) (lf 24696963120))) (node (node (lf 647179) (lf 1008906381149601846) (lf 7674611236765148987428) (lf 647179)) (node (lf 4362477615) (lf 1032298) (lf 4362477615) (lf 4362477615)) (node (lf 14027448519) (lf 8412670172889455689804) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884026638398) (lf 16443179096) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 954846693886673028) (lf 1026943869403299936) (lf 7305793455477668479024) (lf 954846693886673028)) (node (lf 1414162721943142426) (lf 100064014286900) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 1103458883646619656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326251) (lf 7305541231908302716936) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 7527172385566955733016) (lf 1071971067906162768) (lf 14966579355)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 138001058529300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424613) (lf 6051198665889813790732) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 15435874315) (lf 1044943975133790228) (lf 13221798021)) (node (lf 837765199679471754) (lf 123158187999296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979623499) (lf 8486457142587358347328) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 137999850078246) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 102263910383674) (lf 7674737337554715590692) (lf 1433735)) (node (lf 12550856883) (lf 7379535393577343860780) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1026932872340865100) (lf 114912858317001) (lf 114912858317001)) (node (lf 3482023) (lf 1103490773510832196) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 109961363914776) (lf 127556101013566) (lf 13745439023113)) (node (lf 35738356244535) (lf 109958276907060) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1103489669972656136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 693629115311538184) (lf 3424567) (lf 3424567))) (node (node (lf 15101075609) (lf 954846692342661144) (lf 15101075609) (lf 15101075609)) (node (lf 97926681115941660810297348) (lf 954863183674900534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 1130496975025029142) (lf 135805324288199) (lf 135805324288199)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3539327) (lf 765688908372852748) (lf 548871)) (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 100064014712886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 1130511268944838682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7379382255801213173892) (lf 954857684640038923) (lf 855766398478565398) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 13691076684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448837) (lf 9150503904843137646664) (lf 5436448837) (lf 5436448837)) (node (lf 2023655) (lf 138004279935018) (lf 2023655) (lf 2023655))) (node (node (lf 1450129) (lf 1008916277022687304) (lf 8191246172719034187814) (lf 1450129)) (node (lf 135802102669479) (lf 954857685043019820) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 1103512763877933126) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 864774695634239512) (lf 936853182003937342) (lf 10404368998033136959498)) (node (lf 864796144299262110) (lf 1117015860944044084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338129) (lf 1130493675819008012) (lf 6510338129) (lf 6510338129)) (node (lf 3227973) (lf 8191147077034557440008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 1008889888743620632) (lf 1044943974596919308) (lf 1597575)) (node (lf 10847144912193109417990) (lf 868404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 8486421110491804434490) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1130507971080994852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 123154631229492) (lf 792718202718519322) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1008916276150272072) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 134705745100848) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 116557561544788) (lf 1044946175633473578) (lf 7748434236364146507923)) (node (lf 136902151184537) (lf 1026915281496997932) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577716423) (lf 9150612004428334268512) (lf 16577716423) (lf 16577716423)) (node (lf 3195173) (lf 138003608223832) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 7822257240352062128152) (lf 8191291226307494019142) (lf 2080595991)) (node (lf 12953559225) (lf 837769594705231926) (lf 12953559225) (lf 12953559225)) (node (lf 1035953273856082082) (lf 134705744805900) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 7453376393276635529224) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 13422911560) (lf 792714904183635988) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 112162668904506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 102263037968442) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 134702523793446) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 100064618856502) (lf 7010555471708161441828) (lf 647199)) (node (lf 11215908654132681342992) (lf 94564040212524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 954875279644983372) (lf 14966972619) (lf 14966972619)) (node (lf 141303889002688) (lf 134706147819630) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256524826167014998022) (lf 1117018061242564708) (lf 891809489148756016) (lf 10256524826167014998022)) (node (lf 9224227824150620029098) (lf 1035930175722176564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287234073) (lf 1130485978969063432) (lf 53332287234073) (lf 53332287234073)) (node (lf 3457325) (lf 7305577260705321746440) (lf 3457325) (lf 3457325))) (node (node (lf 1302681) (lf 9150485864056349065240) (lf 1302681) (lf 1302681)) (node (lf 14161600707) (lf 900819989488533558) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1130514567077117972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 828743704692031500) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 1138794) (lf 1044949472692011028) (lf 188423)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1008911876090445888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1103512761730449446) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 102263910547514) (lf 828755801064947750) (lf 1695919)) (node (lf 12550824083) (lf 837764095804915756) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 1035940072937799756) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 1130517868833275972) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 123155503644696) (lf 936857586492899398) (lf 10268893333)) (node (lf 69823216672815) (lf 1008918473160097844) (lf 69823216672815) (lf 69823216672815)) (node (lf 794709) (lf 1103492968507588616) (lf 794709) (lf 794709)) (node (lf 3440955) (lf 828753600028393480) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1116976278525394968) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1026920777310224438) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1130512368188047382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539315) (lf 7305604284502109274124) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 7305703363693911605260) (lf 286739)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027628456416746422278) (lf 7822284280641524072506) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630361895557480490) (lf 137999044771866) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1138699) (lf 1116987274648551468) (lf 8191246163922941165590) (lf 1138699)) (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 954873079279550536) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 1130507971886301232) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 112156226453511) (lf 828759099868315690) (lf 1543675923)) (node (lf 100617327796375) (lf 954857686116761644) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385237) (lf 1035951066443415642) (lf 5973385237) (lf 5973385237)) (node (lf 3162391) (lf 138002265997386) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 83568923934744) (lf 8191246189211708604484) (lf 12550627475)) (node (lf 175926223028272) (lf 126450951569460) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 1103478675124649996) (lf 17248821471) (lf 17248821471)) (node (lf 3227975) (lf 891813890416492552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 83571944439832) (lf 8781559983183671934988) (lf 1335443)) (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 8265096210403906191418) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 1130514568150859812) (lf 16040902862) (lf 16040902862))) (node (node (lf 13758472325) (lf 9329164340) (lf 855768597501820954) (lf 13758472325)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 1035937872572366920) (lf 7449747535) (lf 7449747535)) (node (lf 2007277) (lf 134702926594110) (lf 2007277) (lf 2007277))) (node (node (lf 10182981044251920580612) (lf 126452897726554) (lf 882806693846089776) (lf 10182981044251920580612)) (node (lf 136351858475160) (lf 94566456573996) (lf 136351858475160) (lf 136351858475160)) (node (lf 122059885166742) (lf 123153758896224) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260711) (lf 134705745477726) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 7379562404179991855128) (lf 1044957172628963398) (lf 6375596055)) (node (lf 17248559289) (lf 864791190053584950) (lf 17248559289) (lf 17248559289)) (node (lf 1603336999258325028) (lf 1130488178797658132) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 1044943974328483848) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 13691347020) (lf 127555698065428) (lf 10000343173)) (node (lf 96218878664867) (lf 125356808634426) (lf 96218878664867) (lf 96218878664867)) (node (lf 128107132035209) (lf 8412616123096857378880) (lf 128107132035209) (lf 128107132035209)) (node (lf 1666396739890462770) (lf 1130511269750145062) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 918836587893719098) (lf 7674638258362913259556) (lf 1187975)) (node (lf 105564995961004) (lf 94566456131628) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845519) (lf 112157300310092) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 1130514569895690302) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834835) (lf 136348770959466) (lf 1044946176036126768) (lf 100615582834835)) (node (lf 9224227823600260169882) (lf 1026926274868150324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210304249880) (lf 1103473177297993736) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244337) (lf 828744803935240200) (lf 3244337) (lf 3244337))) (node (node (lf 15101075615) (lf 8265060162915189489688) (lf 15101075615) (lf 15101075615)) (node (lf 8338874188302428700867) (lf 8486421108292781178934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 1130525562193559572) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 7453151215494289850380) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 1032203) (lf 6493992586751244533782) (lf 1237127)) (node (lf 1351104630041640972) (lf 13422510152) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263389532354) (lf 105561572720704) (lf 113263389532354) (lf 113263389532354)) (node (lf 9224480056518695862450) (lf 138001058709546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 954868683179196480) (lf 882806693175001126) (lf 3288473613)) (node (lf 1387137825643986964) (lf 7527172396562072010796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265082710607389065360) (lf 1026937269984641108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326217) (lf 134705745264708) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 136349643374616) (lf 127556906319946) (lf 12416393367)) (node (lf 96114251527134608588390430) (lf 112158642372660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701915) (lf 134699301928968) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 747672310840082440) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 1008889887871205400) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 100064014581814) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 137998776336406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 828752500785184780) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 83572212269080) (lf 909828289194442764) (lf 1106053)) (node (lf 1026915284114751620) (lf 12885426228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106338197510) (lf 9150449853951027707962) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307430383788) (lf 1103473179177041956) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 614411) (lf 102263909990452) (lf 1044949472826228758) (lf 614411)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 1026930672914874440) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775456441) (lf 1130512369932877872) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 1008918476045942860) (lf 909828291207708714) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1026915279752085548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 125351439925338) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 1103512764146368586) (lf 3293463) (lf 3293463))) (node (node (lf 1548443) (lf 83571339853848) (lf 936856480538820676) (lf 1548443)) (node (lf 106115691421873) (lf 136347898544180) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 1130507969470382092) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 7231979435594699227144) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1044919785877618708) (lf 1089541)) (node (lf 1035927981061849222) (lf 12214550582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1026922976333479994) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 1130525563267301412) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 900819990092513334) (lf 7305658340891777351716) (lf 253969)) (node (lf 16040452263) (lf 15435907174) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 109959619362888) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 138001998348358) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408787) (lf 136348770959450) (lf 101166881636400) (lf 14295408787)) (node (lf 34638576115755) (lf 100061598367796) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108007568218308758) (lf 1117019159479009382) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195179) (lf 5460866824533992112136) (lf 3195179) (lf 3195179))) (node (node (lf 1564831) (lf 8412580072309605793816) (lf 127556905533514) (lf 1564831)) (node (lf 4765294659) (lf 9150449851752004452406) (lf 4765294659) (lf 4765294659)) (node (lf 130307497681093) (lf 1130496974890811412) (lf 130307497681093) (lf 130307497681093)) (node (lf 3318163) (lf 8781587002582412951560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 7674728321559367811092) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 109964048269376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249747592) (lf 918839883140268096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007251) (lf 1130514568285077542) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 102260621656075) (lf 855785095276511268) (lf 1302667)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 8486511192379956658252) (lf 5436448841) (lf 5436448841)) (node (lf 3285391) (lf 1130525565012131902) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 10200973336) (lf 891817192172601406) (lf 12282159251)) (node (lf 12953559213) (lf 954873077803057204) (lf 12953559213) (lf 12953559213)) (node (lf 6376087579) (lf 1130500272620437512) (lf 6376087579) (lf 6376087579)) (node (lf 3424565) (lf 7674521149379438624776) (lf 3424565) (lf 3424565))) (node (node (lf 1581201) (lf 8265096191712208519192) (lf 1581201) (lf 1581201)) (node (lf 55531042054213) (lf 954863182601158710) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1130534358286712852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375473) (lf 1044916486805815308) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 837764092583575559) (lf 1044928582104989718) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 13422641224) (lf 130304007577771) (lf 130304007577771)) (node (lf 112163810721930) (lf 1026926275271098432) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523817079) (lf 1103490771766001706) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 1026926274868150283) (lf 101166210547750) (lf 5436219409)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229187940496) (lf 116556688998484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260685) (lf 1103496271203270726) (lf 3260685) (lf 3260685))) (node (node (lf 101715094446217) (lf 7527046284777389129752) (lf 15570763864) (lf 101715094446217)) (node (lf 106115691405471) (lf 1117009263874179124) (lf 106115691405471) (lf 106115691405471)) (node (lf 105785658228184424664121374) (lf 138004279656456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375425) (lf 7674611221371986198536) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 9150593966940080570422) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 1130534358420930582) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 1044925282898968588) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 828755799320117260) (lf 286725)) (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1035927976967716918) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080093896) (lf 134702523695130) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 110510650499205) (lf 918828887084204043) (lf 936849887629803542) (lf 110510650499205)) (node (lf 130304007577741) (lf 123158993305676) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 7822338331533634011208) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 138000118513706) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 954873081225707592) (lf 882796792335859750) (lf 1187977)) (node (lf 105015777091751) (lf 918828889097732140) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 1026937271729553492) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 1130525565549002822) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 9150359763266782461976) (lf 882809986475393086) (lf 50031738740763)) (node (lf 7084410014100092207262) (lf 8456454196) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123160269275294) (lf 1130485979237498892) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 7453277314084833198088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 900803497686532120) (lf 7674737324360576057356) (lf 1138823)) (node (lf 10846928735012479320070) (lf 15033172020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777987) (lf 7822338323837052616762) (lf 15503777987) (lf 15503777987)) (node (lf 8523735143) (lf 1130500274499485732) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 9060433972) (lf 828753601236353050) (lf 1155085)) (node (lf 4228243495) (lf 868442) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027697804) (lf 8412724213885960978504) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056379) (lf 134701986283568) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 116554273030155) (lf 882798991359115306) (lf 14161207443)) (node (lf 106115288719513) (lf 1008900881645305900) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967005383) (lf 136347898544218) (lf 14967005383) (lf 14967005383)) (node (lf 3277083) (lf 134705745363024) (lf 3277083) (lf 3277083))) (node (node (lf 1548429) (lf 8412535036313332006936) (lf 1071964470836396100) (lf 1548429)) (node (lf 141300197744817) (lf 8412553067204515938358) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 1130517865075179532) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 7674728314962298044424) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1044928581970771988) (lf 1409392645)) (node (lf 58827831877675) (lf 12214845494) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 1026922978078392378) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317522141232) (lf 1130496976098770982) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 253959) (lf 1008906381418037302) (lf 765702102512386084) (lf 253959)) (node (lf 35737416605713) (lf 16644030584) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966989007) (lf 8486457149184428113996) (lf 14966989007) (lf 14966989007)) (node (lf 17249018081) (lf 138003608961118) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 1026943869671735392) (lf 7674728336952530599984) (lf 1237015)) (node (lf 105016045559979) (lf 864793387331960884) (lf 105016045559979) (lf 105016045559979)) (node (lf 48933972287513) (lf 1130480481410842632) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375405) (lf 630578720528236552) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 7822320290746845429784) (lf 1071984268622544976) (lf 12819095703)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1130507970007253012) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457381) (lf 6124985642184786214924) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7231862348606289805445) (lf 15436177510) (lf 7674755343157132083220) (lf 7231862348606289805445)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 954868681233039424) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 891802892078989348) (lf 1695879)) (node (lf 12282388643) (lf 7527109346167288709164) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 9150611993433217990732) (lf 123709085573325) (lf 123709085573325)) (node (lf 3547567) (lf 1130512371275055172) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 112160387203096) (lf 1071961177267748926) (lf 48929945346069)) (node (lf 69823350956091) (lf 109959619084340) (lf 69823350956091) (lf 69823350956091)) (node (lf 794715) (lf 1130511267736879112) (lf 794715) (lf 794715)) (node (lf 3522871) (lf 6272631650169745866760) (lf 3522871) (lf 3522871))) (node (node (lf 15101075601) (lf 1008889885857890328) (lf 15101075601) (lf 15101075601)) (node (lf 117111478853827) (lf 9150539923744552026166) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 1130500273559961622) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539313) (lf 6272586616372495335436) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155659) (lf 83571943604235) (lf 1044928581433901068) (lf 155659)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1116992771602710582) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 1130512368456482842) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 900799099506311300) (lf 1026915279751708683) (lf 7674728322658879438870) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 136353133035596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 918844283602698312) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 1130534359763107882) (lf 16577781943) (lf 16577781943))) (node (node (lf 1712273) (lf 1117002667811340360) (lf 1044943976341749798) (lf 1712273)) (node (lf 135802102669463) (lf 8265096202707324796972) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385299) (lf 116556689129556) (lf 5973385299) (lf 5973385299)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426501148682) (lf 900803493190074392) (lf 1044949475510583358) (lf 10404369013426501148682)) (node (lf 864796144030826654) (lf 123153758814260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018385) (lf 1130494775330652172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 1044931879700398088) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 1026904286984699928) (lf 7674755338759085572108) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 16643981364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 918836585679126586) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 1103489671851704356) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797121270128132100) (lf 9329000500) (lf 909828290133966874) (lf 9887797121270128132100)) (node (lf 11879702695) (lf 15033253984) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 1026930673317609544) (lf 5436465227) (lf 5436465227)) (node (lf 2105589) (lf 138004279984176) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 116556688949259) (lf 936842186887659562) (lf 1220629)) (node (lf 105565532897432) (lf 1035922479409578028) (lf 105565532897432) (lf 105565532897432)) (node (lf 14966907031) (lf 1026943868799320160) (lf 14966907031) (lf 14966907031)) (node (lf 3162407) (lf 16443572312) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 837753099614896152) (lf 1044949476047454278) (lf 4228112411)) (node (lf 12953559217) (lf 7379562420672666271798) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 1103512759985618956) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 7674737322161552801800) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 13690830855) (lf 1044931880505704468) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 1116994970625966138) (lf 128107132035269) (lf 128107132035269)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 864793387331960843) (lf 7231916400593078714404) (lf 647215)) (node (lf 106114751783085) (lf 1035922479140732972) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 1008918473160212556) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 138004682702958) (lf 3162371) (lf 3162371))) (node (node (lf 10256632912558071889926) (lf 125352782102539) (lf 8191246178216592326704) (lf 10256632912558071889926)) (node (lf 9224227824150620029082) (lf 102263037575220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769369) (lf 1130488177992351752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522861) (lf 7674512142180183867400) (lf 3522861) (lf 3522861))) (node (node (lf 1581215) (lf 900803496814116888) (lf 1581215) (lf 1581215)) (node (lf 15235342531) (lf 918834385582129206) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041038983332) (lf 1103496267847827476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359083) (lf 7010429357724455305228) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 16644104312) (lf 8781587009179482718228) (lf 319495)) (node (lf 26941055082509) (lf 12885934144) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 1026926274868363328) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 900825483422728199) (lf 828759099599880230) (lf 7600842271574581133446)) (node (lf 837769598262853778) (lf 837764097147093036) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 1117004865827848268) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 134703328460868) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 125354526933016) (lf 108863999901766) (lf 84122774184073)) (node (lf 69823216672799) (lf 1026932871938015284) (lf 69823216672799) (lf 69823216672799)) (node (lf 794701) (lf 1130514566271811592) (lf 794701) (lf 794701)) (node (lf 3473723) (lf 7231871349203642138632) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 83571340165144) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1035927976699183158) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 1130514567211335702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 7453277316283856453644) (lf 548883)) (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 864793389076840506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 1130525562596212762) (lf 15906676941) (lf 15906676941))) (node (node (lf 106507) (lf 1116987274916986924) (lf 1044943975268007958) (lf 106507)) (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9150539933640156676168) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 1103489672657010736) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 112159246467148) (lf 7010555475006696325162) (lf 1812111379)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 123152416637018) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 1130525565817438282) (lf 3211543) (lf 3211543))) (node (node (lf 837756402512576650) (lf 1008889885857579032) (lf 1044943978355015748) (lf 837756402512576650)) (node (lf 21475369022) (lf 126452293746740) (lf 21475369022) (lf 21475369022)) (node (lf 17248821457) (lf 1130500272888872972) (lf 17248821457) (lf 17248821457)) (node (lf 3260743) (lf 936849886690279432) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 11543085063) (lf 828744804740546580) (lf 1597587)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 954865382698156090) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902830) (lf 1103496268921569316) (lf 16040902830) (lf 16040902830))) (node (node (lf 13758734477) (lf 837769590141796359) (lf 1044943975536443418) (lf 13758734477)) (node (lf 12819226795) (lf 15301689444) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 9150620998433449492552) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 138001461477438) (lf 2007229) (lf 2007229))) (node (node (lf 10182981059645284720644) (lf 9060565082) (lf 891813893100847152) (lf 10182981059645284720644)) (node (lf 1116998273120780440) (lf 1116987274044571692) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135254830104726) (lf 1117015861346893920) (lf 135254830104726) (lf 135254830104726)) (node (lf 3309863) (lf 1130534363252768862) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 7527136356769936703512) (lf 1071984267951456326) (lf 6375858207)) (node (lf 17248559281) (lf 8265006136212335362102) (lf 17248559281) (lf 17248559281)) (node (lf 195719848296484) (lf 1103472078591655956) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211615) (lf 909801897425715208) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 1138778) (lf 7674701299961603538964) (lf 11074084997)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (node (lf 936859236700815496) (lf 900825485704495168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023669) (lf 1103490771497566246) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 954865381221548043) (lf 792723700276658212) (lf 1302673)) (node (lf 97318457409680) (lf 7379517379178834346028) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781650092566125297862) (lf 1117004865827717196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227907) (lf 1103496270666399806) (lf 3227907) (lf 3227907))) (node (node (lf 10268893331) (lf 9329164394) (lf 936845485422542896) (lf 10268893331)) (node (lf 12953559227) (lf 105560230330420) (lf 12953559227) (lf 12953559227)) (node (lf 12691900403601361141784) (lf 1130494775062216712) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3309873) (lf 7010438362724686807048) (lf 3309873) (lf 3309873))) (node (node (lf 1253521) (lf 8412634115505134338072) (lf 1253521) (lf 1253521)) (node (lf 1613893) (lf 918834386655871030) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 134705744871444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 94561490010123) (lf 7305649325995941199894) (lf 1368199)) (node (lf 1351106279510409228) (lf 123158724870216) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 927853687049044106) (lf 8412724209487914467392) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 1130507971483648042) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 954868679756480523) (lf 891813892429758502) (lf 5435957261)) (node (lf 1387137825643986964) (lf 7822320301741961707564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 1035944469373599828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 1103512763743715396) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 10201579544) (lf 1071967774337515594) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 116554273030196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 137997836812296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 6494019600652427411464) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 1026904286380720152) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 8412724203990356328502) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 1130525562327777302) (lf 136904835916005) (lf 136904835916005)) (node (lf 3449251) (lf 7010501415318493364236) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 819738704125280280) (lf 101164465717260) (lf 1138821)) (node (lf 125355399856260) (lf 13422362676) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512067) (lf 900822186095870010) (lf 13490512067) (lf 13490512067)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 105562444922932) (lf 999881586957287446) (lf 1155211)) (node (lf 7449485359) (lf 14228111444) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 1035937872303833160) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956185273) (lf 1103492971191943216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 1026932871938015243) (lf 101166478983210) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 94565114265644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134154714497220) (lf 125352782102618) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326231) (lf 1130534361910591562) (lf 3326231) (lf 3326231))) (node (node (lf 10403094669) (lf 7527091320773662916632) (lf 8191291225207982391364) (lf 10403094669)) (node (lf 12953575613) (lf 7379535399074901999670) (lf 12953575613) (lf 12953575613)) (node (lf 6778806307) (lf 1103490769752735756) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 7305766411889671651336) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 1105972) (lf 6493992585651732906004) (lf 872488965)) (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 1035930175722438714) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 134705745002532) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 918834388870463542) (lf 7674593222366639472676) (lf 647185)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1117002667207360584) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640414) (lf 138002266783818) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14295441557) (lf 8456454151) (lf 127555698294832) (lf 14295441557)) (node (lf 34638576050203) (lf 1008906378532012084) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 126452293779558) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 6051162634893771505672) (lf 3244331) (lf 3244331))) (node (node (lf 1826975) (lf 8486367048604578218008) (lf 1071984268219891786) (lf 1826975)) (node (lf 5033730115) (lf 7527172402059630149686) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1103478675661520916) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342687) (lf 127552476348424) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 783720904639398026) (lf 112163071557696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1044949476249731208) (lf 8265060184905422045248) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007219) (lf 1103496269055787046) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 102263910252602) (lf 101166076330020) (lf 1433739)) (node (lf 3691421747) (lf 8486322023603420708908) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1008918473831350348) (lf 6510223437) (lf 6510223437)) (node (lf 3318163) (lf 134705745215550) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 100065759117336) (lf 909831590682116158) (lf 12282224791)) (node (lf 1581245) (lf 109957203165236) (lf 1581245) (lf 1581245)) (node (lf 6107586635) (lf 134702523547656) (lf 6107586635) (lf 6107586635)) (node (lf 3473717) (lf 675614716802023432) (lf 3473717) (lf 3473717))) (node (node (lf 1843345) (lf 8412670144302153367576) (lf 1843345) (lf 1843345)) (node (lf 55531042086981) (lf 8265096208204882935862) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1130488178931875862) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408241) (lf 8781316788803793485836) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 837764092583575563) (lf 828759098526138390) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 136352864600136) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263322349706) (lf 1026926276613275712) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 1130512369530224682) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 1026926277485690944) (lf 999900283486847014) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 900814491930394668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 1130517868967493702) (lf 3293453) (lf 3293453))) (node (node (lf 12416393353) (lf 7822194189957278826520) (lf 130854232637528) (lf 12416393353)) (node (lf 106115691372719) (lf 116556688949300) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357932668928030) (lf 1103512759717183496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408193) (lf 765686709349597192) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1008906380545622070) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020816129425608) (lf 1130493676758532122) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p41261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac13f8e8f05321a9c57e838d0576068c7378ddd24e2010439786d10dd601f47678165061237f296ed2d500ba485476752db8bf2087a91cc2cd2472089a96cc7fd0e5d4b5e039808aa5ab088c969d2b9259d4b463ff8722a59f1ab435586a705220a5405182b725954b3614a92cb83ee0992964c7fd0f214b1e258807103624b16068870725871b64960c79508294afe06892bd8e464aee3ff8704a57306f435382b1074a0e32111c2231d9d4a26336866100ea01dc19092888447088c95bc6a7037a0e8c1c652b581a24ace38392b18db21c640a652af838649e2111c6a704461b72955c11b02c1088e90e8e8f04460ac475982691c8609ac6d882bb1cde03a417d83091bfa017410c803524f2068c95552ad8e361f5c39a52ab9c3604640d6806f1bba48546c08165008203e4954c14b00fa1c54953c7fd0dd54a963ff8710a543023494dc44b0a654a66240846aa43b1a9c41dc0a325311ba624a847a8dab029490e42498dbe1cda111c66b0cc2282c11182490396070c79b8e1b0aca3c7c125d23b0a7909261118a130d4e280441e929b1d1e092412586e9141e167441b88391076282c50b86d50cda19841b18afd07120e3417d80d905760ac473783211d66089c39986d90e0e4a8406880f501f236c46c092a382fe014c04552a1a51a119c362860f253f201c3e8c8010fa14a7639b80d10dbe1c2a94ac6a725294a6e3539299856e098236ac6d51c3606b46fe8223a52e3b3a10dc21b0046088a94bc6a706121b761d183888dab030405e8199033637746d8804701521be436a87530356032c05e86a70dba0e341c983a5059a3aca063c0cb018e49c60f882268dbb06ac06580c70d4e037c07682bb056e4a5c7378e8f1e6e07c42c381e107120bec11387350dba1c6c9388e1b032e044c091811d1bfa37740a781671e6549c60d692711bf94a5e35381b5036237f470d92958246065a949c2cd01a21d44948c7fd0e054a3e07e82cd0ea21b4438180d1095e12c4945528d897a12e4945cf0f24763c7a944c6a701c603941c852878d4e0e440e581c7240719ac901528581ae03641c8528380ee0aec93fc1f504711ba6374927b8d4e0e2457ec3a31d9d024603980908fc701dc15d81f504751b9637287e28f9719f493186c08dd33cec3e58afd0dd22cca57ec7cb24f61aa433086590d4617dc1848a051e662bf4795843508763c3c77c8079078649d257ecf330d5619a432c8afd1e1e01e48fc92750b9a2c26012803904312bf621c84311b023be444ac05923ed1ba63e58b21166e0d8c93d866b0cc2225432187dd0dd21f3c40186c50d8215cc325860f0a6e15940e3815d24f2386a44ac89515fa3ccc35584d9086a10ec22084dd1e1e3be46c08b092476016425380ff011d49ee93d927f0bfa2c5c940c569164149fe35586a90cd2198432c85c70d420fcc1f48b331642225c584847d08ca3c7a3e5d2710f9549ee335865924f549f6083808aa4f70fdc28f52798d4e49de05081968f970d8c79d866b0cc2476459a927715fe17e459885a10cfe1a5c3f886e90f9617542088538a4ef3ccc2a885451312495c58c51d98cfa476293ac66b0cc210ac2688536a4e70f0c35491f9085613442cc527186123b3a929c67d0d2d0e2e33586610a710e261c580e907111d9e33d83f10a3d1b9e37387668ed3494c3b4526f8cf61a8a936c1ff040219d2935c6770bf61a82931d263100549a60ac83208d8719f436152678fe64996400875aa4c71ba43f88698a4c304bc179525f8d1619dc36483290d45497633e8698a4b7488401d52598d0a1b0a3bec39706021df43b1c8050ec5495e33d8503027e148292ac80324a720143ac525185be0bca3b2c06104391b8e371876506011d763fb875ca49f00d401b85aca49b19a432d91e6a4970ad412f52498c2e0ff425144fd8d7e190c40188050fb913ce27980db09f9491e33c851ea48b008401b8406a48707e40fb9236a4830d3c91b80a303ee0adc12f523f8a5e149c096523d80e604240454477879611da91dc0a509960f2c23f52398e5e1ff43a843538d4e0d641a952378d4e0d4a91ac6890d4948ce1ae86baa46310d47da522f80f21a34215522d80e6041c0bc808c800300240028001096210d420a814d24571e5c914c7d70e35489e21592258bb6179433a522381c2039c01d522183f207ec33a45358d1a14d403c84cb0855487e0528d79243b133423f521b8d121a8290cc4d501dd485e331866f0a6d48560838073242705fc045521180e61154047520f8b26483626384faa4171a9c626520980e6114c0475207821a0ec416c5205856618f223bc0a5099611da901c6610a6d14ee29d86650a6948062cb86baa3ff131c27d80d70b0d47f66b785651af147ee29b85350d1a47e28f7c0a5078a47ba8fcc4c500f2110c1e1842aa3db13148f651f780e6042c228808ea3eb06fc2c984c70b0d47ce03984c5089610aa8f8c0730216114404651ef8922130c23b51ed889613ea8f5c61b0cd619748f4c3610d75479e1af86baa3cb0ae413051e383fa09728f0c6970b66477e3f987c390021f0a8eec61b0d7513c627484f101dd476e33e85f50c3e476634b86c123af1fc48eac8051005474e33786650be617bc15e8238a3a31a0434c45078a0a141c01d51cf859219228e6c2e306ca0d028e5c2c904e1472626e84e119c1) (q (ReplayFast.packedGroup 6 0x29625ddc3930d4e2eec9ea920aa7af47d49824c83874238225ddcbbb06ca0dac6414bbb981a0d9c5dd53d586d22ea29e9c2530e7e1fbc39993d1a6664f3e2e88634a79b0b8417853cb9daa12ec77153c781421a9c9e353c983860e429e3c26304c200d407492789d97070476553c5807e01046ce819f1b8d4f0e171836b06854f061a182e114594dee15f8803899218ea361c80510061b0a388c7110ffe1bb241bc83726f54efe701860d1c214eb60838173011547f68fe8d4e906f48740de86610cda0afc3538391275a4efc1908ecb25f24ee41c68393142e280450588370c7612b426784c909aa4f0494980fd1e4a3c4c2b28e12a783061c2bc8e16a77f1a9c15f81bd07220c5c31b86610cd617b429e93bd89aa18ea9ddc4c901dd4ee614c829b1c8d4ede1e0801aa76b4eac1c853b38d4e071c1848390a7630afc31d53af823a4aba9d6d37b057e4ada972c075038e4b929d5c0eb0c754ea69a59214a5cb0c240b0527d82fe49f2318d2e500de1c2439a80d10c6208ba9bdca1726f6088a314c09b0c4618a49b7c24f01a24aec39e473b8ffa1cea711ce2326de364a9d3c66b0a714e9607f808aa5d7190478952dd9d0248ec73f46d980de0a7c06887070db21ccc0f8933325ba174497492eaa7472af43118ac0a743028c15b86a704c2099413381eb25b94e7e3068aa6a73b3c4c8fa8f16a73711ec9bb8481007e02aa9ccc1f10ba608ba9cbc06f24e208b42e98e7ea72b03449c9d30924e14e463f78732a71f37946de8d59271b05940a5538b81f203d46a3537b8c46284a711c26f04d6388a9b5c17701151bbe3f786eea65b35bc91d8d6aa54701bc9b55297a52e0f5499692a30446378c9bd81b51cce47d49c4c6411cc14cb635380950132026c7008e4703864cb2951c0f101f2355c03992a2a6f70f546f1937b04464e0c14f86a707460e2417d930ea70f01b40a653858c1a39729c1c4bb097e4e0672e923b1cb14c3e036930ea54703e407a8d572546363a9bdc11302324dea9bfc0fd01a14df607c80f5250e1ba46a3537ba55e38029bcc0eb07214dde052923b08f6368424a8efea6eb0bc49b9d2670d2d4dc627581e8a6df09a46c6522d80aa48b29b6cc0d0c4e301a9b5c04100f91d6e3ad82f0a6d31a9c3368661037a4adc1908390a6cf39742e98efaa6cb1ffc37c536385f649c29b0ce011c22174c91d8e0ea6bf47543e0535d9dfe14bc792535b9b4214bc6d553598c4e4d5e3108d24a6ab026c03781f12666093c9a9c73126a31ffc39e5309a6121cca9a7c06f26654d3638187fd0ded312e3538c4b0c4631229a5c6ad00a601540d446d1807e1b7c04082290dd600643688791082d2cc63118b308dd3130c37452ff897612fc77d46e18f360344370870c8dbf1cbc39b86d10dbe1bac3cc92fea6931b649a3c70701a14d163208e82a687034438187070da21b64375879525ff4bfc040534181a2105c383933f8fde1e5299ec7370f7a1e6299dc06f00e2396299cc29f0c82398477f9333097e1cdc36f879908354cde0f58264a66b4a5c763533383e208a2998c5d3265d1ba604f86e8a65f0f0420e532da4f20adc995c03504c94ca603786a7044e49c40f58e73264f0adc13253238d4e0bec9918388a64b07842c3532387463a4a94acea124763a72765c0a12529366e91d8f0687ab0f54967921d1d96366c73a531d8e32052a98bce0f247638426cdd31704460f5476592cf05761a9c0de838d07220bec18b931d1b354c7e03e80050295484602b9210a63b37a413582a5013601dc98e81ad023201b407a826b054a026c98f932301de12b49875323821e4c863208ec2a63f0294449860d1d7d4c761c98e0924f2008401a82191c5603d4024931b81520b3437c93198ffe1d4a98bcecb1d254bb605284c301dd3b2e15d92b687ab0aec03b83d503ea4bb40de8ecaa62b4c3406852fda5fa0342989c7ef0e314c463118976a61b1c64984c7ef0e0d4bf638492e5a452052a765c2bb02020f540fa805d013e4b9403b82230d4e0e4407782fb062e066c97c823b261238247498ecb053e12b40fa80770bce4bf46f4806d02324c3407c930f81a21c1c36c871902a54c3633586612616131c29e530b8c8235ca3abc6df0ead4c266f481ad1c114c1e3208df2a60b19047095303a602385c0da8ddea60306b40d88df6a5ff002420b52fda5b6023a97cc0990136380a943c0fd01f235ca1eac2bb013e4b9403b82230d5a1aac353866d0cd60a3494381bd071a0e441c98307062e0404077819b034604b497c8e751bd23a4c70482a5035a0264256809f0cd619a4036929301fa03e47618d6100a6130c26280b9244612741ea52fb9c0a06b46f352f99d2638ac1348e74a5ef1ff438a52f58c1a159455352f382c6022a978c07d25df0344948d2910dd54bb61838238a5cf1f5c39352878d5a1aac15d809f25ca0a341119287060e08d497392ed25d239d2976cabd25d7189c56252e98d4e091c52d862d14ad4b9e5098a170c5a2842943c2bb250d4b9635381fd04c94b8e35383a125c30c1c1c452df82ee14e257ec2fb072648e2111c22325723aca111cafd04461ab435582c3051a0adc95b8ecea5bb0a6c03786a701a24a4c38383930db20e2439992d585f6089a57ec1bd15f94a9e953872ea4f706b40a54afda4f60bec96a8223050a3acc96e8d8101f2) (ReplayFast.packedGroup 6 0x52be00b8414a93f15940d88099258e53ec9dbd4eb25b94b1e3538f131d0212cc05193f504ca53a40f594f88313061c0c492c7293e0afc9db8edca93f4edc76e92b71d8d4b1e0c3809900d652bc96384d92a120a5c15982bf0572527c73b94971d2a03cc01f826b287202a2a7ac02d01dd4b1ea5780990d5653d405284cf08f611fc1dd83c50956029ca848297057e527c96394c6aa13540ca7a550784d220daa7ad4af0aca3b5415f92b71d7d52be2b286a7067e53d40158027005a03940738265295d4ece9d98ec6a72b3c9404c84af2a0e3a241509394aa0f3c9425780992742541695c8eaaa76f0264353833f1d12028c9fa82b929f609947338f1703d607dc1538e3d00864edc4018f24a76f01ac07d84af253a03442e887050c7e1ffc26986d3276e3c1aa81c4cf0c7553fe76a82bf29fd540608080eea9ff4ecc75f54f58aca061c04c86a7067e53d4a6280a327ea0ae413281eb29f63beca7c84c50c7553f60828294a9f71a9c05182b904ca00e4267847ea9f301ac77d8f131cba134c07d84b3054e18fca7bc5d1253953d619f8565030e0264901806b097a53ac26c810f099253c474094df014a11ec079803f01de12040558297287153ae25e85650132480c35594e9014a133c23d847f00720eec1e284ab29d60404a7680ef05723a0aa74c06b0d4e3a0478980a327ea0ae407d94e8a9e70a5c31d54f1899253be15c863aa9db0264963c0fb086e4b1aa75c6a7052e0a740778265020639caa74c265086e39740fb82a71c6a539e068804329cb1c1c3778080a9c736ac3748f24a9c336c43748f2aa93f3b7476c8d9d0aca527aa6fce891b263a0c2b286e91d0153766fe8ee30232536e19f8190a9b337ac6f794d7a95611c2a6ad2e31ce9518e35e94628e1b1c3406854d39bee15946f754d19e6e159494554cf9bfa12ec6f754c9a85a39fca3294c8a99b533415182a51da6519477154cda85a39dc73f946528bd532e3f786d6a9934b7425d8e8ea987517ca6154c79da63b7491d85651da9531696e85651d11530e73b82a51dc5160635e8580a983120423d54bf82ca0532a5ec0d701d20b5aa5dc23f05a60bec1c98370a973482c9df8e1a88e31834238545f8546517aa5bc573296b1044a59c6610cd614f2a58c2fb047152be23f8e80a95b4b8c76354ab85460cfc00b8019032211a4129534380d64d0aa54c6e108354fc61dd83c527e21052a53c26915dd529691d8f16a9471584620531d8fde4c7297fd2ff1e1e12dc78f54a18e060342a4fc6e91da95276a33829d1ced526e97c8e03293307c494e5317897212f498b5497897212f476a9495a4763b4aa49d49305520aac72854939cde0a9c7714d9b9b363c5aa42c6eb2909524635e85650b01523e73b8e810d7a1594691548b8c1a522aa46c60d1881480e0dd81bf24054a7694e8228a91711c4a44c0170319521e3068e76a90b10ac21680808fd720043f58654a9071cdc3de871d02a51bfe05486ff0e6d28ce1b38a32a90307c419f8267049951fe0df8e16a8b31a9ca2c836506d2310a5dac6a7176a31d41b58c16a8fb01ac021807ca8f718945f85479867e0dc2a3bc0eb01d218eaa3ac6ef0ea951ce130826728dd4bbe9778084a8e310fc76d52b183164ac4392546f807e02a2a36c5d10c7d51ae747942b1c8551a60548d8e84971984335809b013a092c740546785460a6474a54658bda18faa31c60d1e2d518601f80411b1e067c6dd545f85563a3a1bac1ab01ae03a435e837528bb0e4c16c545b8bc618fa954c06b263e1ef439b8227002a001c954531f80d61bcc38e931ea51b13049465309a61208b2a2cc6a717ea0d9c5d154578fae1ddaa2ac0d701d20b62a29ce9505fa379aa28c6a705624f22a27cbbb18354aee00d80d125761b4aa26c70b049a512e3de8742a5971a9c7138e7301464b2aa23d4471c3550ae0fb942aa89303b427d5447867e3a3a3c6c7ef0f1951160fb8290a8870ab4723544182364b92a1fc77b0f3550f604f86a704f60982a1dc2b30c7550e69a680d0a86f017413f943583ee0862a19c70501a150c619f92bd81a24af40c5542f9ce60cfc74a52e18d4e4b82a16c0a327e950ae35380a304f2098aa14c17b0671509e03580f3284d37160b28dc4a84f02a403f94258dde1beaa11c33f0499506e086941aa83f1a9ca0f542180ee49faa0fc1c3283b0ac41c6541b9d9619b433092b927fe0c92a0cc09b04991d6e400875aa82f05ac0b48db2a82b0ec49ff541386ce0e52a08c6ad0d561a9c14a8293281f0ab413253f58d4e4fd2a06c7850d361e1c3fd476b90021daaa05c7d70e81499e06b82d885ef499c17b540987620c72a03c10d05b150163bd8700a8071d0c37fc7bd0dfd5006081828505a54ffe15782d8a7fb4ae470253fb8fea1e029fcc16b1c294fde03986ad03524d2c9d253f583fa0ad413253f380ba06a29f8c4331c194fbe2c384d10a714fb61578238a7d719843358532a5230344948807ea7d30b8417987610f0e1fec92953e78566200a93fc2af24fd4f9695c92af033600d401092cf04314a5e94b8e4aa7c7112427b520b8d4e29649f18a6b158a0d9c1cb920b0efd4f8e55381e10ace2aba3fac7f70fe94f8638580d0a7bf382c7658deaa7bb4dcc17953db9bd24f667658e08a41720043b5920aa7ab0b8417953c185c20d0a905c6a72782))) (q (ReplayFast.packedGroup 6 0x4340774e338e061ff437b80991c66368402180a89b1b026403580d10e061ff437b8d8d008651a4a37c06b29c5363638187fd0dee0264a378d8ca6630aac04c81af00d6034438387ef0f2a3a0472393311cfe14bca91533180d64cc2a9bc1852a0a3c7ca9b84af2a7347d479555379d1e028c9fa8e6f06c6524c0d7809900d6034438387ef0f2a54cc787852f266a37f2a99c3c12a6654d621c8f32aa6701ac20a55318e0e1fbc39987030ffa1bac74780a327ea39bc1b19493240601ac353946b055a07b4a3e8265044e058c015803505f60bf40b08dfcaa0b1354a82952b857a18eaa82c4d5035e537ca9395052a5614bca778e471d0e3794a97c1692a5b0bf4954552baa523bec73f84af29e23bfaa94c4b709623a04a788f12aa4f0a741538e4aaa0b13540d7809900d6034438387ef0f2a1ccca8295251cfe547415c946caa4b13540d780990a5e53bc7239523a66a3792a8ec06b0d4e396473f80a3057209940f58228aa0b135403594e90782107420a85d1087218fc15c8e86a9d33a04a7894e8a9bf1354a1d533582320dde17e930e830b06142ae951d24763c1ca6f837706e63b74a569335260152b679b94ad054a12fc04c806b03e2538e2e9929c86e70ddc04c81af067e0dca1bbc0f301f6538a1b9cf37054a48ec78384bf014a01ac06887030ffa1bdc1b98eab0c823c9437484c3298236aa1b9d23b2a463cdc78384bf054a01ac06887070fde1e54a8280770e121f5c3bb87050ffe1cf490182af29ea3c941b993b30ba208ec11f81eb05f6094c316837686e70abc15280a50776006423f825301b6188c1b955059e6e3c1c25f806b1cce174c20d54df830a157479b951d24763c1c25f80a501323a249fa8e670552174ca6f95051dba06bca9254df8aba3a24a8e80f929be0ab47555525aa4648ec9a18f06aa4748ec7838433086e3bcc8f78f24aa4317d4a8fc5d3189150f6156943caa3b15742b08f16a95b399ca5683d4aa0b480c03586a701464fd415b921d1cce09941c8838d04ce0aa40f582fb0726089c39787fd0ea20b34a82551b8ba61072a60c26b2981546631094f8a9835304a845297a52e393aa8bced3071a0e8475e5515a4061a9ca85ce512a160e32a89c2fb072153d605294f4aa230f14a87c103095553d6261811129ea11faa86c391062e14f2a85c3a11c9d3b8e1118ee2a8bb01ac7878ef9008a10cc0404373a85a517ca2e8372a9bf029490186a701e203e407980fb29be099401580ef09863a94a1e8da6aa1300fc056549f81f2527aa7ec3b11d7d53b626293eaa90b036c16c53b78c823a823bac06b0d4e028c9fa82651cba00ac01c81eb03ee0aa471a80d100861c0c94e87fd0ba252149b3418980d649c20c2c09900d606243ba8185014a48ec26794fb08fe3c1c74483c51de6011421993b71e4a1ba46d580f32a060a5c15982bd1d56399c13581f1049a02049e9c6ef0e7d4ede04c806b01f612c431d8297057e3b740d794e4830b1dd40c4809900d63c5c0c284c9276e0a5c15982bd057e0ae47558e671dba3a2407c81f1035e53b423393d2a9db1324a4cc06b29d54ede40181858eea3c5c04c806b1e4a03ec257818501da0a5c15e82bf0572399c76e8e8903e206bca754185830a18ea71ec4af00d60f0471e53b380d638f621b8416830b1dd478b8f2501c2134c78383c1086e526476e81851d1238f49d99300a72b49c49a486de9c7b10dc3ba8f17078212bc03593b71e2e12bc07d809900d61e543f7870701a20a64a824185a4061a9c1c882fb1e4a03ec04c806b27ea099473381eb03ee38f402180810dd61ff4367801b030a4e52a4cc77509a63c1c21b83c101c212bc07d809900d606bc95e8e890546034438387ef0f2a4ede20b93498ba218da95ec06b0d4e4fd41328e6703ee0a9ca738e3c8eeb02640d88565257a037c076829705660af415f82b9276e1dd473b94c71daa3a5423d849108fe03e41dd93cf26911dd69db84d9257a0ae415e82b3052e03b406f85650362062404c9499247611ec374849108fe0eeca7694ff00d618d42e893491cb21dd474e534980d612f49a494fca9ff03e40798d96a9fb01ac3ca8733082e10cc9998e54a9db15940d8809900d6537c96e8e7b01e600fc25e94fea9330ae415e82b3052e03b40358e811d42397407c877583e218d42e88229253a1ccc2bb87ef0e7e1dd412682c906e54ede95e82bf052e03b406f8565276e531c76a8ed908fe0eeca7653b7a57a0af4159829701da037c2b281b101324edca7e923b08fe0eec1e293cf293153fe21994e5a9ca0342a4cc1b1013252647528eff1dda03e425e8433268552660d8809900d603ec25994ed29323962a7ec06b1e26397407d84b303e253ae9e7929ca76f4af415c80e50aca06c49db52bd8c764af42b286610cd6134c26794ff0a79527e95c8ea0a57b200c95e52c78d4e028c132802b29f94af6a8192c7054653ac2b281b10312026403594d31e26046407d84b325794b1e2b281b101324b1ca4f80a5099e00b423f54eb900653aaa7ec6ad0d561a9c051826104ca03bc0fb94fca9d701d40c4949f0546540c2b281b1013201ac78980fb0966034438387ef0f2a53ac31f85d12a123bec2f08f1aaa1312cca7cc06b086e106aa75c0990aca3c4c07d81b100d612cc06887070fde1e5438287ff0e46134c77d84370316) (q (ReplayFast.packedGroup 6 0x161c2c4809900d60f0420a87910f2a1ff43f787a70e0e138c2328c31189b061c068829705525452618c6a718990946367818509a213547718251184630c49dbc6411d3930c690180ed0d4e1b3c0c284d12a2e0946367818509aa3b8c26884c70cd219841288ed918620f5473085f50ba64e8a618d20301da1a9c3678185098e094476c838d07423b0a128c6cf030a1354771825118624ce61ea92e38c823a52618c18509aa131c12886cf1dc630c41528437099a1344256809900d619a433086a70bea4b8c30692c301a2061c626cc4b0c4e3132971c06b1d424d9c99c52c38e0e1fbc3ca873f886e01aca6a42518d9e061426693b704a23b549718ebe84a3542c9db86cf030a13547718c31054a10dc25680db01da039c04c806b07821834128823b03d6094c961873e84a3174471e879305ae1ffc133873d04a1542e0c284cd0d9e542ca89d2b91da9542e25680990d9e061426a8ee318620a94035818729c3034438387ef0f2a10dca6ac3c108294ede36781851862133407692030d4e4edca6a8ed5071a0e8475f54d5830a135433084d10cd217d43678ee301da480c353860d1892174ca8553b78d9e061426a8ee318620a9426684ad01da0264901806b0d4e061c06887070fde1e54399951503e2174c71e822f2a263b52618c18509aa1b3c61893b7285a0f5473b53b7830a135461886cf1dc6133426884ad0cd219842fa9345030e4d7662585d30c82392a9a2ce552a364eda72ac29f0552392a6c6d3451ce530c63678c31285a535473b4c318d9e061426a8ee3099a134426386690cc217d46c6954d185a30c4a1e92b91ced30c636792b91b3930b635580a7090e129c3538c2f186218b46164d8d8d9e12b4076809924061a9c0c38e5513663634a1e8e77071a0e8473a4d8d8d9e061426a8ee3095a364c6c68d8e9cab1b3c0c284d51dc613342568e811cba36361548d8c936700fc1e0848701561bec3f787952a6d1b3e0c292030d9e03c407c80f301f65544aa5833f2aba027c4d98c232abe4ddc8fa8c2306c615cc33686610d4e3c4c9ae95591cc20c9417e943b175218347954c23898e134477f49b3830a1b3c07980fb2aba027c07c95512a960cfc078920300f619a433086a708223954aaf943b136653842fa86e908f6398424b85d31de2115c611555f80ee0abc0774e55830a133472a555da3ea369a4d9d43b23ea3c4c795860d136555468fa8ea4aa9747d4a90cda7287a3a0a958ce8f287a36c272ac6cf01f6061426385611e2526ce20886690cc21a9ca908e608d9f26cc3678e549ddb12d4a95928a9cab02940c284cd08fe0f1491d8ee7077611ec240953d008a01ac21e80810dda1ffc3c5856907c11b3e95881851366133472a84bf0962552ca9580a5099a11fc1e283bb006e00b48fa82a30132480c0358e611dda07c4022843301021bac3fe86cf0e5e006c938811702320bec6e88df302c205c4761554baa720612a87c43d09c54e6e052847f078a00b423d86ab055e53d4a8780eea56326cc0528185099a11fc1e2923b2406161c23d8481077639541518099035e01ac06887030ffa1e9c38387ef0f2a4ac437b858927363c0c22084e2a56301ac20a8ef1887210cc77849b39caa0cfc0d78185013201acaa8954b13663bec2978def1e2a04640b492b0a8cb1c643f7872503153c8e15e94649367061472a95512a9612b419f84bb095e119c4d9952b2a7126ce90184ad0b0e0d8c2b9866d0cc21a9ca9e852f064a2eec60d81e523ea26ccaac81691e45552e25b84b12a95554672a82a3035e061404c806b01a21c1c3f787192aa2158477d852f1bde04640a681691e29555e0359557023205340b48f32aab70abc31d5559a6ba37caa7bc06b29ed555e787852f1bf94cd60d780992669555626884d51e1d554672a82a3013206bc03580d10e0e1fbc3ca87050ffe0cfc2b095532aa21052aa9c4391e2955463918099002e062aaa7c0db01da0b5aaa6d3671895551626a952aaa8701aca9f8415083a10e42e8863f1e6554fe26384d51e5554de03595429cab06bc0c280990d4e54dc23080a52476133423d847f090200e41e28e552a7653ec1328263055a099caa2953f2515551691d84bf09623be4a70945d008a5094056553b88c24b7425891f51d05395626680a508fe0f141dd803924760d8c03586a72a764fd4a7d826529260ab406887030e0e1ff43f786eb0f2a5174a9f806b082a107421985d31ca954ee26680a508fe0eec230806b25ba55143ca87ef0e0e034414b950328bd54de0c295372a7612d425d954ba3ea3c4aa9dd537055606bc0c2809900d6034438387ef0f2a1c64a9d942d1d02551caa4ce7f0a5e379408c814d02d23a1aaa3d42d07825516035841508723a1aaa1c437082954eea9b82ab013206bc03580d10e0e1fbc38c81852a7655042b08efb0a5e4cd46f7554180d639642978de3023205340b48e64a8a701aca298ea91bce05a40a8553f9d3a1904a9ed1f51dfd54ee1558099035e01ac06887070fde1ccc3ca84112a3639749b3822900321072a8dc09900d6034438387ef0f2a0f04719951b0829548e05187030ffa1bac03586a704ca07dc70f80430102546e21c8e649c670f0403580d10e0e1fbc3ca951a9b1b028c04c806b01a2061490186a7055a50aca1e826104ca099c01581eb1b1a38cca71c4d128d3) (ReplayFast.packedGroup 6 0x3b8c76a85d3078238f4ab7879329131ffc3cf473f8e7e3b9e25684b1096a12bca1d928a8e7f06bc36781850132480c035873f2876524c06887050e0e1ffc3f787230e7a1e7c3ca87190eea3b9caab954100f248ec297933529b24cc40868f0381460ab40774ee7a40650ec04c81af00d6034438387ef0f2a1dd438287ff0f3e1c0c3fe87a70dd6161c2c48f0f1e06110427184811dce3beca40c0a508f53b9e0c280992952121c2388da1287a39fa3bac06b086e255a39fc1af0d9e026403584d109aa1334a4980d10e0e1fbc3ca87751cb21cfc72e4775813206bc03580d10e0a1ffc3cf873d0e061ff437b84cd09a203b407081850d4e1dd421b95551df63b9c237846b0c1a0024a404775813206bc03580d10e0a1ffc3cf873d0e061ff437584d509a213340c287751df63b9ca54846a8eeb02640d7806b01a21c1c3f787950e0a1ffc39181850eea0cfc95ed4af03211dd604c81af00d60344a9885d326851b3e0c2809900d61b3c95e955d0eea3b7476981b124763b54a1d94931dc6034438287ff0e461e7ca44956eaabb12cc2578d9a8eeb4af436781852876524c9ab8099035e01ac06887050ffe1c8c0d7818501325594ab3923b0e121f5c3dc87050ffe1e7c0d78185013254c4aae86bd0afa163c74382ad0eea137c23553578cd219847838f0f0bea1af49ab8d22aae301ac06887030ffa1bac040800725394af63678185013201ac07080ed095a4af476e8ed3036248ec2698ed529263b8c06887030e0a1ff43ff86f70f3e55bc00495711cee55ce306848508dd55c6353943d04c236741338487015955be238846b1cee121ca1e8d9caabb3c5c744846b287a121c6d552bd8d9e01ac0c2955d095a02640d7949301a255acab187090fae1ee495e8441035e12b42c08f2caadb399c2c08e6ea57b559495e556b8e0a1ffc39181af030a0264ab4d5312acf0cfc0c752bda4761c243eb87b90e0a1ffc3cf81850d4e4af4a98833f0842307a95ec1af095a03b407081850132160495e8f1708e23a22ab2c7050ffe1c8c0d79489830a0264a445563830a3c1c78795618d7a2aaaaaec1af095a03b407080990d4e133c2698efb1cb20a9c06887030e0a1ff43ff86f70e461cf43cf8ee708d60024a5594819cfe50f41308da104ce02b2773c2a701b6038404c84810906121c7738da1287a017c73f9481017152a6035800901011b3e04c806b096210dc367943b2926557476e81b129515576367943b292610dc258809900d606bca54c0d10e0e1fbc3ca8956a80b391ca1e8d8e92af104420a841b07760f04a8593671e3d1b3e21b84b1013201ac3678edd1ca206c44ab8ee32926174ca54495781da12c40c2809900d6133c76a83c112ae4bbe9a48e3c92af1e4c3ca87ff0fde1e7c383846b01a2121c150879b9b3a50f473b46cf8962026403581af0d9e524c06887070fde1e5438287ff0e4606bc21b84b1030a0264035948908291b3e26781af01da038421b84b1013201ac353847501a20a8c15394e91c8e0f04a1e8261082a363c133879b090e5014a84447580d61c1438387ff0fde1c8c3ca841504a306bc0c28099002e0f040c8833f29d106160c286cf04a203e407d933925725542128c18504a2558497782bb277a0f52128c95708ea06142b982512aba55848fa80991cc23a9477f9559247606b478984bb0db24e84741556192ae06143679514aabb094430f84750d9e3b4caae923b2795094612886cf1dc64ec49775323a7623b8a977c1850d9e4ce44abc2510d9e255ca958ee3096a4c8c1ea8e95053e4bba991c957055e4ae4367825108ea255ca958ee3096a5334977495788ea061436789571dc612d4aae92b91caa4edc29786410132060c97d8de702324c8c987555da9264bbe23a81850d9e02640358c4b9da614bc6f58edb023206b40b492b492af0944a7986cf04a211d49d88ed312ae48ec2578ed492af11d40c286cf013201ac769852f1bd63b6c0d6816908824bba23ac18504a21b3c4ab8475189654ac1ea9338a6bb002420a4c4b88ea255c12886cf030a0264035935d1dc612fc7328e550f2a1fbc38380d1030e47d433084110cd217d473085d318954d7623a82510d9e061431d82bf267347d476c447592ae094436784752a564ce47714475886e12c44ab8185240609442c385890d9e026403595371dc639549ae818701a24b0c23a535d8cc2104433485f526b954de21b84b100d618ec14b82bf057239dc72881f12a3610541dd83c12a163b52a8dc7990f7a1cdc9e7822892af061436789572a29544e18b8390989b50b433086a70cd639dc1c883170a71255e626920304a24e6c36795130d9e01ac12881852406161c2c48c4d055e10dc31d8ee30962026435383c1082a1e443ca87fd0fde1e9c38384e3090e11944ab80d1030e2394086955e92af50b4152862b1b26255ca8bc1032abd31363678185189a54568fa92b91db1399625f841100d639941dd83c12a164d9caa9841aaa17029423f5289a51203ba732c4bf00d6105420e84390ba63992626c6cf04a250ec7718c4d0ba64ae47284c4d80d609440c292030b0e1624367841128763b8c21b950b08ea12fc33086690bea02646268c4a88eb12fc20887030e0e1ff43f787a70f2a138c20a841b09020eec23a9366aa1710dc367841104a250ec77184bf0cc219a42fa81852406)))) (q (q (ReplayFast.packedGroup 6 0x39dc74186bd0222250c0774c23984631349d99415290e51cca4654879db2131476954738d4e0cfc35e8c42a82b313479584c51e1d4ece74184c51cfd313626484d31dfd26ce36782af0132480c353841113660d8c1c882fb276650ec111948702323134152930ea76726cc3679203055e1a9c1c883170eee50b40c2809900d64ecc11194b7282a131c2668e831e260a94a39548793661b3c90182af0d4e0e4418b8777285a061404c806b1be63794a7a82a51bde51ce06894ad29121c129d9c4110cc219ac9d949b38eee1b3c157942d030a0264901806b136618eca6180d10e0a1c1c3ff87ef0f3e1e54a39948729b60dcc9cd94a52aa60f04a569542a90f026403586cf285a0abc3bb89b30c76530c0688077030a480c3539487292b0cfc62188df0d7a03bc0888f2a93671ddc367942d013201ac4d98c4b29860344a4a8ed9098e3b72a4ac7050ffe1e7c3bb8c4b0d9e50b40c28099295e0dcc26384cd2a7e52b47894c4b89aa132479249b38eee1b3c157942d030a0264901806b1366530c06887050ffe1e7c62594739cee3b6477194f5295a3b52625c09900d603442b98777030a1a9ca43833f18861af462549b38132132476c94731d051dde36782af00ee02649018777292a06bc0d692b9021a518c6f580ef0a5e027c0528ed31b3a26cc76a5495a5721ddc36782af00ee061404c920300d6533ca6680d10e0e1fbc38c94952a5654c47718edd1da648eca719383a7063b52a98c2af285a01dc0c292030d4e5234aab939b29b20cfc62088df0c1a538c77d54d980d65522a46c6a71e0e3a2479b923b067e523478b5495813201ac3bb86cf055e533ca6680d10e0a1ffc3cf942d030a5364a989494a99f1ddc367942d030a0264901806b086e533ca6180d10e0a1ffc3cf94db1cee3b8ca56939b1da9536e38387ef0f2a1c143ff87230d9e061404c920300d64e6c20a94a5002e536a1b9c18501323cdc7448373295a3c5aa98c7770d9e0abca168077030a060c90186a7021a03bc46f89430d7a511aa6cc777299f556c36754bb890e24623bbd2b90eed3af62698ebca95b0f042385415a95a3a229d9c4d50a791dde3bb93b3035e518c2688ed2a7671ddc367942d282a530c0c2809900d6034438287ff0f3e4ecca4ace771da63b8c91d95731da94ece367942d282a530c04c806b01a21c243eb87b90eee0614353956b0b024ecc19f947b9882188c62153b39d12134473f4777a82a1b3c0c2809900d610dc3bb81af035a518c7718deb099a3b541e0956f0f421fbc3ca947a8eef1b3ca1694152986061404c806b01a2525438287ff0f3e1ddc76e8ee3099a3b541e0956e8eef1b3ca1694152986026403580d10e121f5c3bb87070fde1e5438287ff0e7a1c8ca4a80db055e01dc0c294af067e064400b8015276609342e88267297552bea168e89099a529638387ef0f2a50b4aa38e80a92b10dca0a86cf013201ac06887070fde1e54a4a94b728f751ec75b5495813201ac06887050ffe1c8c0c29567290f1c243eb87b9030a1604a98547b855e01dc185823f0ba2106aa0ac6cf285a061404c806b09aa134ca3194151da639fca39c33f0546034438287ff0e46063aa31c1af03623b72a0ac09900d6518c068941528e60a8c75b54738d9e50b4a0a8e74a8c75054267843708ea3adaa0ac0db282a1b3a99bd34926131c1c3f787950e0a1ffc3918e3d2766094476a46cfa5721b3a60fd30901a11cfe15092708d9f061439f86cf095a50ec9e5933729291b3e367873f183e510e99c8edc983f1b3c39f8ed90222061404c920300d606c460f943b29263b8c06887050ffe1c8c3cf93371da601e491d8ed5270603bc156948b1ced4e0e051948712714cde77195651ca1307e367873f1db239440c286690cc213142648ed30bea255e7738ee28e7f1b3c0c2866d0cc21cfc25689572876307ca9e923b0a5e0c94a67953927060bf4a3d4c1f895a480c2c3818503061a9c20884bf25fe3cac052847b29ea47bc27582ad1de2511c60f495792ae4a3479b84bf097652949ab4957895a50ea39fc1af0d9e0264035873f266e50eca4980d10e0e1fbc3ca871912ae3994aa0873f0d9e4cdc0d7809900d650eca4980d10e0e1fbc3ca871912ae39942b9933523ea55624abc06b2aae54d44ab5337830a19a433084c709a21354a9f8c2329b2398239fc6cf030a480c353873f28764cdc7338e611cde1af40888c431282250c077833f28854cde0d7809900d61b3c39f943b2926034438487d70f7206143539337247651cca57833f1882518c62154af80f2480ca57956d9e4a3a24ab4c1111e0552be0d794a9830a1602a39c1af013201ac06887050ffe1c8c0c29568a66f061433486610bea4d5cab58ee78ba652ba39fc1af0d9e061404c806b0d4e0384076873f2926034438187fd0dee3b9cab184c51e4a3cac35e8c43067e3a0ca3995209dcf06bc04c806b01a21c243eb87b9030a19a433084110bea55b40d7809900d6034438387ef0e6603b407081850d4e312c2e98c3f1a460cfc1b586bd1d124cdc1174c4ba9da3caa39fc0ed035e1b3c04c806b099e13242698f131cc23bfc1e082a701a21c1c3f7879526921072367cee70e7e39443678185013201aca54943b29263b8c62595658cd2198420894d98ba617d4a57cd230c463482a54c1850132134426a84cd1da6) (q (ReplayFast.packedGroup 6 0x1aca9380d10e0a1ffc39194ef285e063a4d9ce73252e10e47544189830a19b433086a7031212b425884b5095e55749458eed2762363491d852f1daa39744d995049b1b12d425884af251655740c286a71da63beca7d93372a7526ce1928def0eeb0cfc17e8ba283131dd44d982230c820624317877513660f5411193b71b1a02640c1806b1c96387c06881b125f614bc7554e1fa40601ac35387050e0e1ffc3f7879f0e66387c73980a3056e09941c881eb25a9387e91d8ea1030a0264306847108de0efc26e8e991d5e111465049b3936619043ba8ebd285a530c04c806b030a06244d98e55035e034438287ff0f3e1cf439187030ffa1bac0c18e1e9d7b26cc3ba81891d7a4ca40d781ad2586518a994c9b30c821dd4a49809900d6034438187fd0dd64c2404084411e654c2604c806b01a21c143ff8723030a00140c65301813201ac06887070fde1ccc0c29293044e0beca2c4e1fa5163a3ca2394ab1c3e13742354ebd8c823c3a4d9c62f0eea06240c2809900d63a5474e8eb3136606bc15580a327ea034472587070fde1c649718ebd1d554b8e29794529d7b06bc04c806b0556034438487d70f7252a23bac18924061a9c3ba82bf07224b8ca9583071d794b8e31787772762480c35382bf07220bec04c806b09aa134c72c8f07053606c49d080d1272639fa3bbce9d09a64ec23bac1890c5e061404c806b0eea1ddca16952b293a135426784d328c63bec7698e7f01a21c143ff87230e7a1e7ca55848508d51dde0c48777035e06b4a318ed3258714bc6f5477783121dd43bb809925863944a77829b08ea39da961c09900d606243ba829d01a21c143ff879f0e461c0c3fe86eb0eee061431a92c3067e387c0c88017002a1374a7b846b27014b0e0c487770c6a174431d82b9013201ac06887070fde1ccca8e85e11d191dde04c806b01da135426994631cb23b4c15380d10e0e1fbc39993491cb201ac999951c8eeb18bc04c8e951d3a06bc26994ef1e4639cc725952708eb07c4a4c41898c5e06143348661082211d40c483d5044617d43208ee71c9506263178475030a0624a1689b3258611d40c4942d030a18bc3bb41898c5e11d40c4809900d6524c3ba80d1035e4b8c77147758e0e1fbc3ca8774a5df104433086690bea3a547258eb31d564b2e35e85d31a4511d60c493b1031254ac23a81af2a6d11d621b862f013201ac23a9467257b034438187070ffa1fbc375879526ba020294bc09900d618bca3380d10e0e1fbc3ca87050ffe1c8c1218185285e4af223ac62f08ea4a5ca93829b1ca14a5e0c48437013201ac06886cf29f60ae4a3693088d9f026472393cf2ae111d63178e951ce653ec36741898c5e06140c4942d08ea0f544d99297258706bc72a5297830a18bc0c4942d08ea0f543bbc9b3298610dc04c806b01a21c0c38287fd0ffe1bac39187771c3e0cfc72ac6411dc5387e0c2809900d60644002808093671a9ca17947b1d651dde73986411d1d11d60c480ed24061a9c26a847528c6544c980447589aa0624076841124061984353866b2a1a133c317809900d61ddca3380d10e0e1fbc3ca843700d611d4a6a8ed48eef133c0c4942d086e1dda0c4c4370c5e06246c689b3035e3b8c3208e9500d6392c99485d30dbd26ce31781891b1a03b404c920300d61a9c06889b30e0e1fbc3998e1f0722088c17d9399252d387e31781891b1a26cc121809900d6034420886610cd217d421b8e551c3e399c7288e6f099a0cfc961954c9cab090c3178d8d030a387c72894731cdd387e04c806b01a21c143ff87230e061ff43758185030655c404085d3000a3b8ca2381909b1b524c72a822293671aac356862f01da038435384d903123634130826503ee0a5401c809900d6034438187070ffa1fbc37587951366387c9a295331e3d387e208847d092e1904a2e4d8d9b1a3a3a4d9ce4b25963acc0f6946e831303b421b862f240601ac35384d50312032c0d894631cce3aac1c6839107260bec3c893951d111e4607680e10d4e099413081eb04ce48e20c4c62f0f22090c0c493b90542392a0c4c791240603b435389b307220bec267809900d6034438387ef0e66387c0c48e5c9c3f026403594e08f231a9c07689b3099e038421b862f013201ac9cd826503ee5254a64829b1cba387c02180810dd61ff43c892eea99303b4317806b1d424b2c1e08043296f0204a57c6eb0ffa1e4420a549581da0384353843724060e341c9939b04c2099c03580d10e0e1fbc39992932653480c07686a707220bec07093291c954e6e7398e4705364d24ab85337867e29424d9c4cf01da038421b862f013201ac3539337136609940fb86cf1ca23a54716829b29cd1b3e21b862f013201aca9386cea66f133c076862f013201aca33933701a126ce26787778c5e02640358e731cee0a74367c47501a118be0c292030d9e01dca1682af0eee12b44d9939b299218eca4a8ee309764e0c08880ef128618bc49c5495a51a061490186a7291a0cfca9e88df29c54e6e4d984ad055e104425b938329ea50ec97f5383a7363c4a4d9c4ad096212d4257928b1e464e6c77d47778eee26cc0d792b92a2a518a4d9d2b913661ddc36782af285a01dc0c28099240601ac611863b299a034438387ef0e324e0ca98949529494e0e76c8ee3022253d49c180eea92b1a9ca4a54a59d1e) (ReplayFast.packedGroup 6 0x1dca1682af1d1253b4a524791831203cca0280fb2a960dcc9589203030a1e4446d935700f25584ab648db8cd2198420885d30bea24d469186bd2ad91e469018185031203e407980fb06e61b3c3348661098a17d477395628d9f19a433086a71d4a3b647959521067e51cc6208c431e4a18343168f13187e48ec26693830be90dce0c480fb01f2061490186a70d9e1324a1d8373266e3a52367c18901f603cc07c80f1030a480c3538ea51db2369ca9082b3067e027c46d80ef031f135426993ea831306140c486cf0312063c25693b08313063c0c48791292e510a3c8c791067e1a9c0c28a50936709ac575479fa8b22ed23c8c18f0f224a343cf8957097e12ec8fa8d9a92af47d479b479f831e4a340c48f2b1e4a12fc25d953d24763c4a3c8c18f0ea239dc3c892dd08c212e4a828e888f2312f4a94953b1d111d4625694ee86e73a9473982b9258d063e0c2818f06e61b3e1118aab0c462a9a238c06b0f21094674182b704a10dce0c782bf0312480c353839113660dcc14c847110060bec04c8e61062e37cc317c119035a4c3a238c9b306e60a64901818f0d4e0afc1c882fb0312026403592710e6e1ef438580d10362312c31d4373936606240c782bf26f6094690186a707220bec1c6839300d63a0c05193f5243a0994730826703d60a6c91c418f936606243178185013201ac73d818f285a527406887050ffe1c8c3cf825106e61b3c2388ee31da648eca458ed488e339ec23846cf86e609440c48e7b013201ac4d9862f031e50b4a4e80d10e0a1ffc3cf87030ffa1bdc0c286cf1db23b8ca568ed5014a1ba426194c11b391b3e1b981891cf6026403589b30c5e063ca16949d1d5d0dce12881891cf6026403589b30c5e063ca16949d01a21c243eb87b90e0e1fbc38c8e7706e63a3c0c294d90b0252321b9c18f285a06247418e7704a23a3c73d809900d626cc317949d01a21c243eb87b90e0a1ffc3cf818523ea16041b94251831239ec04c806b136618bc0c7942d293a034438287ff0e460af412886cf1db2132431f85e31dc11b3e0c284718132559a128c2bd285a3a0c264863f0bc63a320c7c1891cf626cc0c2809900d60944a4980d10e061c1438387fd0ffe1fbc37587230e7a1e7c399818f0d9e1d4476c8ed31ca23b8c91d8ed5266611c42e883bf23f23b423a8c1850312090c61194931cf60264353833f1882064400a824d04d64ddc3a88943a70a39ba3a8c1891cf602640c2833f0322001408986a711b6310c901806b24e24ccc03e82fb0c4e058c0b094dc8d9f063c0c48e7b013201ac128949301a21c0c3fe86eb0c5e061490186cf1db23b4ca438e511cee48ec9638ed501b21d448fc8ed1008a51c4040475181a21c143ff879f0cd219842e885f1253a112494b46cf831e062473d809900d60944a4980d10e121f5c3dc87070fde1c640c286cf1cde550462646cf831e062473d809900d60944a4989b3030a1b3c3a884750ba24d6404c806b01a21c0c3fe86eb1e1e4c248fc80811df210fc7994751831e09440c4862f030a480c1608e8f25ba39fc611846100f24cc4a4686bd1286043c07746cf9d063cac9ac84758146034438187fd0ea21a9c60f929d05f607aca2c826304ce0b320c7c1891cf6026403582512926034438387ef0e661c143ff872308ea063c19f8e511dc6174c999418f830a02640c744758cc2094433484110bea061423a89571ca111d60c482511cf60264035949301a21c1c3f7879508ea39bc72386cf1cc931362c08e668d9f03b4a914475830a18bc0c4825108ea198433484110bea39ec04c806b2926034438387ef0e66480c3678c4d258e03643308669082217d40c28ee7030a062423a8411013201ac06887050ffe1e7c38187fd0dd651748f78f1f1e760f04227928a989b10443538e8f272e174c61f836b1a451b3e0c2818904a211d43308669082217d473d809900d6524c06887050ffe1e7c4d986a701c203b426384c30d9e09946c682608d9f3a3c1b985d3291d11d63308669082217d47308ee71e5509460c48e7b0c5e02641288c4d0d9e519c94c84751ca14a6604c806b1d5f034438287ff0e460614ab346cf831239ec1288c4d0d9e53bc73b46cf9d5e062473d8251189a26cc14e94ef25ba391c367842d013201ac06887050ffe1e7c0c48c4d030a18ec31a80d929ee4a5e27b8019253139ee0d7933928c509461288e7b0c5e519c0c2809900d6034438287ff0e464a5cab38e50a52f1c1c3f78733099201ac9e84e7b8312061435393371db109460c2809900d63abc26494f129e639dc0d780d10d9e1c1421684330ffe39ec391879f23de094431d94e901b24a2e2358ebd890213da757c9b303121a9c7308e831db20a9c05182b904ca09840d78d8d83d6099c98049b3831218bc0c292031d4a26cc6c68eb31c3e3a7494a8e55898a39549cf8e729cab0adc9634e1f87aa392cab28eb29b1b26cc1b181890c5e3a9430f84c9264526ce3178185013201ac74a81af1b1a3acc15580d10e0a1c1c38487ff0fde1f5c391873d0f3e1c643dc89b31d3a4a5470f942d29ae39ca70fce951d6606bc0c28e4b25c6160475549b38c5e3a540d7809900d6363475982ab01a21c1c3f787950312061470f942d1365387e7598ea525de131c7324d8d8c5e062475284c92a5606243178ea509923a540d781850132))) (q (ReplayFast.packedGroup 6 0x1040b281f11cca3ccc38a871b0ffa1f5c3878735026a08bc28b85d11df210ac2228f3a9d5f1a9c0509203032e04740898ecb030a482c035809d097618347238dbd1bca059417e814b0e361f5c38480d101e63a360cd8d929cab0614905920300d6383c70d8e011c220ddc03c809d0976028ca15943d055a538c6ff8d890d9e07b407986212539348e1b9949303120614901806b0d4e348c23080a508fe00e401b83bb24f2386c7009361097e10743cc87bd0e6e503c0c2806b2666380a691c41106e6524c330866b1a463b2c29c4d2388224bfc0c2806b1c36380470883770ba60f04a15841d1bfe1e640f687bd0e6e08a2611c6a71a450dde0c294b8831306241bb80ed01ce0dcca1684d71d961a9c0709203032e00d4336866127da308c18f4d8d81364c3a611c0ed240d135e0c2920b2406384c70d94f5277d0dde0c2818909ae1b3c07680e106e6482c90186a729260ddca0a8c231d96065c01a8113023a09949d9860d1b1a48eca7a8efe9b1b1b4469084c51df5308e70984c51c1d135e07680e1030a482c90186a7098e54fc2668e131e26065c306803504ca3a0a1bbc661082206240768185240619ac26b94f506ed135e0c286cf06e6524c07680e12416480c33686610d4e135c7658197064a00d4089811d04ca1b4407986311caa18340cd8da28c63198433484110bea3a246cd8d8c89af12b407680e1030a482c3538e1b1c0238449df809d287a09946c481eb01e651ba0c4c4ad01da039c0708373030a480c03586a701f6062461186cf1d5e50b4a2f86311d96065c01a8113023a08ec26b846124764b746f68dcb0136059406893ed0e0e0bec98e44d7a85a061426c920b09ae179c7468f3b0c1a3c6a757c1850312308c367837329263aba611c0ed01ce03840c2920b24065554a7184cd1846183477d4eaf81f612b407680e1240601ac35386311d96065c01a8113023a0994368846124764b7472c8ded1b96026c17e816525f91b462568185241601ac368809b01a21c1c3f787191cca183472e8def1cf63732732c06b1bfa377473d8e6e8da312b407680e100d601ec46d8e471bca027417e80d1261a4e3a318c0fb095a03b40708185241601ac3538e0f1c3648ec9df8e11285650f4130809d1bfe362413380d10086121c9a680ac831303b407380e106e6061490592030d4e1b447658197006a0474132945f0c6208ec2e88e65099a3a7421b80fb095a03b4070806b0312236c6f78dcd013601040b292909ccb0dcc73286d08c631a9c07680e12406065c01a8265023a044c7658185241619b433083251cca13343188e9d836637f46f789438c1a3792318d45f01f612b40c2920b00d618c46cd809b01a21c1c3f78719128601ac2e98dfd1bba39ee17e938c8c63104433086690bea03ec25680ed01c201ac0c48f1f1cba236c6f78dcd03e2026c3184e659d9652d272ac19b1b6118c617e81650c6230226cdce8f0ba6391a6c6ce8f1c8e379435e82fd18111b4607d84ad030a482c0358e1b05561b44a1692f9277e133436780d10e0e1fbc3ca95188da3061470d82ab086e03ec256920b1c02174c36893bf099a254a368c18500d650f43688d8892a7061470d8e010ba6104433086690bea0aac07d84ad00d61b3c70b86bd12a6310e06887070fde1e54a7c4373830a480c35382b327ce34841b98e0b1db202840cb802928d206149ef8e0b0d4e02849018197023a371c0b293c500d612b426784d31daa3b4c1e08c4286e70acc1b9863a98971aac050809f014a362425394bb1c210dce9f381850cc219ac26a84d318960dcc1bbc3771c25312e0c284d50d9e134c25680e701c24f9c69082b3240601ac3538c231c1e026c1518ecb032e03446f68113023a1c1c6e587ef02ca1c640a58c4b05fa39621b9c18509aa134c26786610cd60dcc70883779d9614f21b9c377285a061426a86cf095a039c07093e71a420acc901806b0d4e0dcc7658197006a044c08e823b0ba238f40c4879705461f5c6f28dbd0e3652fa1b9c377285a061426a86cf095a4f9c69082b31c060a8c1b94377830a135436784cf095a03849f38d210566480c3538d8d1cba236c70882a701360dda6c6c18509aa1b3c25680e10566480c3538d8d032e00d41328d9b0546387e1538e469b370f0404e843727ce348403592c49b1b061426a86cf095a4f9c69082b31c020a9c1b94d238142065c01494689a43061407980fb1b4e066c7094c4da97e3742625c185240601ac3538e0f1d96065c6f68035022604746e5816502960bec9f643779d96065c6f7811306ed11a60c28e031d96379435380a12406065c08e8dbd02ca0104905806b099e134c46d8c2308d2310e21b94af00fd30fe96486ea8dc3061490186a71c1639dc05086e09847061490186a71c1e1b8473f48db830a480c3538e111d021b8699581968d9f06cc0db8df71d96385a1b9d349031301ac04e86e11c7906169018185031203c407c80fb06e61b3ca7f8ea5013e1ba4a4f87910446387c72a8e9c8f230afc26492b725111b3e95c83738f22480c0c2818901f203cc07d83730d9e236c6ce8ee30dd24e7c76a4bb59ca23b8c33486610bea3b4c2e98d20926b1f9c3c387850735236e3538185266e1e460c2818901f203ec1b987912aa23a5475995611d551e469018185031203e407980fb06e61b3caa5879b0f22) (q (ReplayFast.packedGroup 6 0x1ac38387ef0e3252c40a5414d813a061413f93df1c161a9c0509203032e04746e3816503123b9c9e292a30dda1ffc37c814d036a3b7499c819b1b3a121c055414d831209fc0c293df1c161a9c0509203032e04746e381651dce4a8c37587fd0e2a044c035814c84ff06240c2920304fe48ec368942d1a46254c38d86cf099a161c1c58ecb1c0a386c2c993048e3748ec052818524061984353866b0e361cbc707471ba476029490186610d4e19ac6d9871b12ad313603587070fde1c643208c4d1be5255e0c2806b12ad36ce0c2806b1d96255e70292f91c3603e425f80d10e0e1fbc3ca895727e2542a4abc1851c363814261930492a7133ca9546d184fe48ec0c2806b0da202f406686cf099a542c1c583bb078a3b2c7068e0f1de20114a5b46d18312549c13f923b014a11840c292030d4e1b4494a8e0f1cb203e47658197023a372a368c18904fe48ec05292030cc21a9c33586d10e5f3b2c38dc197006e11fc266853c8da3549c23d8461030a01ac70d8e051c024d8425f80f90da2542c1e28e0d086655c436f801104511b460c284c3099a254c709447ba4760614901806b099e53eca858037078a49e47068e051c1e38047018045086603e404086eb0ffa1cbc9e8427f830a482c23d827f285a0ddc7658e9d08f609fca1683770d4e02849018197023a044c0c48ee71d96517c38d806b0da237bc6e68e8102ca026c4ab80d1095a3bb4946939c92af01ac95946d188f609fca1683770d4e02849018197023a044c0c48ee71d96517c035809d0da2255c06846d1830a482ca16894300d61c1c3f787190da218346fa46d18e0e1fbc38c806b1c6509fe38d847b03120614a498db31d9609fc0d986cf1bce37f48fa930684ff062423d871b292636cc35380a12406065c08e8ee71d963ccc23d949303121c6c6d980a11d963b9c3539203032e00d4089811d0da219b433083251b6a09fc4abc4b9097612bc4ab8f2a84ff4f1c04e86a70142480c0cb811d02263b9c765806b01a21c0c38387fd0fde1bac38c8e651bee09fca308de31b76059403e427f813a01ac06887070fde1ccc38187fd0dee099c0c2920b25261884a2c929d045a119400381ed05fa02b46f0827f1b0d37de0358de71b8239ec7254db58d4e02849018197023a044c01b80291d963abc7684db3830a386c1bb8e051c22383c700809d097636cc0d986cf0a5e377a6d9c0f9030a482c03580d10e061c1c38487fd0fde1f5c37587330f7236cc6ef82fd0c42307a6d9c0f9030a14bc70b86bd1b66046c6da93f9254536ce03c80a3030a01ac6d9947d00fa37fc01e804503ee00ec1e18e0c9b670614901852f1c2e01e4035816302c20bec113857f1c2a001c2a680808e3711ec0c4818524161c6ca1683771d963b9c74e945f06ee1a9c0509203032e04740898ecb08224bfc0c2920b00d636cc04e80d10e0e1fbc38c89431bee1834719d4bf1bb937de0358df5a97e36f24a1c9431bf936ce0358e811bde373404d8165256934867508e730c1a3aca38dc18908f6524c38d86611d9610449d346d18d4e03b413286d08e37104497f81851c3638147088e010e364f5c367471b813a061470280f91c6511ee23d952b1caa11ec0c4818524061a9c79d80a11d96065c08e863b05721c6c06081b3036e1b3c6f38db31bca01040cd91f51bea361caac941704d61104a13471b831211ec72a8f3b01423b2c9018ee70d4e065c08e863b0572044ca93806b1bee3be47238de31b76397404d8165029a1c5438d87fd0fae1bac3848d2101a13be623d8ef90c693c565018a0106ce285a77cc47b240637dc0c48e551e7602847658ee70d4e065c08e863b0572044ca93806b0ba248e4999809b03e21cdca7b87bd0de61c746908def05fa054a690c4af23ea34826fbc47b1caa37dc72c86350bc239aa6fbc18908f6395479d80a11d96480c77386a7032e047431d82b92a4e48e431a8df71e29372e6f68ef91b9537de0f8809b00d61744a7b933309721cdc6fb8dd50f7a0bf40b2931ea47336f477c8de49e77549c0c28e051c22383c70080f91e7614bc6ef8e15036654ba79dc18529de380c0f8809d1c0a03e43678e17262e526272ac4111caa3b2c1c54f339cba3c566f78dcd1df30bf40b292a89dcf066ca7f4c238d4e02849018197023a3b2c6de8de51846391a72ac47b030a3844a9583c1096e06240c28e05053a380431d82b91c0607c470a806b08723746a8d84149a47519ca4e8e729a4334847308df31ba2308e0b292a288f7062426a847b1d96198433584d789a614f223dc18509aa1b3c2648d2109a612b40358e051c22384c707829d013a53821b9c3c1258906260c2920b240601ac35383730312382c9ef8ee30142065c9e28037023a371c0b2847b01360a943068ed5247611fc76984ad098613346908ed91dba10dc0da929088f7062437082ad1ced06261b992030d560624691942d055e308c26b837709b2029423d847f2a22557a691c189030a480c3538d231caa029491d847f1c1e00dc0cb4e559a460dcca498189030a482c901806b0d4e39540508ecb032e308c0148037022604741568ed11dce183472e8efb1bde37340f882fd0082059478a814f0e2a1c6c3fe87d70e1e1cd409a822f0a2e1744774842b088a3c6a773cecb1d0237940d98eae9da301ac6fe8ddd1d1e39bc78781b305fa) (ReplayFast.packedGroup 6 0x50f4a1586ad0cda4fac45f86e91187042423d831d02c205bc0d448bf822222ee26380ee916f198433485f5018e355c6c08d6b23fa4b2c6bc418f88d2063c156863a8f2303dc98747778782012424380f7015a006ca6586fa8e2b1aac25386a729a637cc6c38487185233641b58bce8dd3031c2388d6e88f700ac011936a88e3031c6ab8d731aa6351c1538049090e03dca1c80ac88d319a433086a708d211c4a5c81af035a518c76a8e511cee3b8c6f5852f0c1a17d47698bb50ba6061c624447188e2382ca6f86ce88e3537ca314469a5f2031c2348471297211ec37480790e2a358c75b877582121cce0bf872fa696022a38ac66d0cc20c940c286a7067e1c5472e8def1e3e01bc0f8811905fa2eb45d4862d290608ba38ac33f0cda198419286a70e2a158462089430c1a0bf4737471b8e3252343cf947307623b3a38cc56529a60bf47334715867e1a9c45b8ba912860464a3281528dd311a41c5447b88e252e4336866108d20c940c28e771d02391c6f28e8f05fa12ec23d84110dc24cd48fa84d10b0e031c6ac8e8301ee364c0ed81a327ed1b8674494c50c4b1af45fa447b8cd2198473f85f51b3615845f744718cda19842348325018e1aac15993e70c4a482c7058e111a9e38046ef8e1300e6042417e847109a603bc04f847b189518969f382b30cda198423483250d56189423880790822134c31f85e10dc2538c04f84a71dc21a9c19f88bb11da237c47288d506d21194a7e88d08dc34f9c159866d0cc20c9435586d9021203bc04f84a70dc23b54a638ed929763672370c6a7067e22ec46f88e511aa534c23282fd1cb91b663368661064a031c3538d571a9a358c8fe87748c4b4f9c159866d0cc20c9406386ab1ab239dc7408e471bca01cc08482fd08e2134c077809f1192230c23dc4a708ca22fa238c6610cd6537c29e446988e211eca5c846909af031c33486610d4e355c6b18d6f1b020cfc3068c4123fa14bc2fa951f1ad511fe0b08021275911ee0c7943a88e3031c6ac846980ea09469a593ac848b3a0474784bb1c8e01bc38387090fde1f5c3ca87b9048a094474442459d023a3c25d82451c050dde74786690cc239fc2fa8d9b291d09fe0b7808a84a314bc73f83c11b361072122d4911ced062602993a4830b061415182a11ca1061670f8e76829b3afc08ec5651d8d032e15982d8818f047495c80cb018e09fc08e40cb823a031ca1680cb0dc2066c967814d106e4f94711414d818e047437083d52406032c05082bb00ee1a9c1c6839103ba03bc26a83170312379c0da8eaa8197047406392030d4e0aec1c88317285a0624981954506ed031e08e92030d4e031c05280cb1d96065c01b847f01da4da2065c0c7014a05340c480bd019604740c292030d4e380470282451c060adc1c6839104ca0e4c17d803908e211fa122c14d030a3804063923b1c1e11840c480cd017a032c08e920b00d619a43308245044617d49b092e914224ccc96786df0dd210dc7094245823a0afca8140c7823a480c35380c70142065c01a93270d4e031c0509203032e008401a814d023a061490582451a42066c96788370432388a122c11d1d960afc9b440c7829a062405e80cb023a0614901806b0d4e380470280c70146487415b826504ce0e341c881eb15f9031e0c28e110312047490186a706ee380c15f839105f6031c39b863b0c6e1ef426484d30ba21e647098e3d1c1d062608e8189048a0944370827f92a60f52122c245023909460c480a524061a9c1288197006e11fc076827e84a306240a6923b023a061403586690cc238047078e05053611ec11185f5097e174ca4d88652741062608e8189048b189495c8ee6831304740c492030d4e0aec1c88317071a50b403b86d9019e135c05093af0dc20f540cd81dd03b203bc3c88715048a0a646de825108d205944b54245818604740c2920b1b8239cc6cb87771d4a01040b28245086e509a38acde70532379226bc3770c76198433584d509ad1b6608e818924061a9c15d838d00ee01ac36c80a1032e4ebc08981dd01de12b438a80d10136027446d4715823a480c35382bb07220c1c17d806b0e0e1fbc38c87151b8a052a38ac11d24061a9c15d8391060e06149ed46e1a572047236cc11d0312480c35382bb07220c1c0c28e08831304743368661031218947658ee7283e51441d083208c4b03e408e818527f9062608e8189052e189476593688c4b1a9c08e9203052e0e340c28e010536320c7024189831204740c2920b0db2189411146d9831212b49d8811c8313062408e827f056e1b6404d809d1d011b660c2920b029a04740c4827f056e0afc690822300d6034438187fd0dd6308c30686d91cb909fe7659369023906260a6811d06c606147028e111c02062425684bb264506260c28e11013a0474901806b0d4e03449d0870706ee380c3f782bf0e664d8c1c8414d823a0614901866d0cc21a9c158838d07220e849ec8320823b0614901806b0d4e062413f8e0b1d2a4f7c0508ecb032e3b9c01a8037022604740a68ed508fe03b425684cf09861334370826529863b8c76e809b036a3134068414d830a09fc9ef8e0b0d4e02849018197023a371c0b28113005200d40c48ee7241602740a68e51285a39dc691860d1dc60af438a86d1036a551476e46d180d61b440684715895a12dc7918ed28da3))))) (q (q (q (ReplayFast.packedGroup 6 0x4743ba44758572031c6ab91fd250e4d2423a447b818e35744618eaa88c751dc2314467831e119c43e86d915fa1c52233c6ad0d560a443368661064a031c6ac8e731c8e3a246f2856505fa1dd456d879b1c45118e0c79527035e026406384631ade3974740806f03e20cfc2338053242a3afa233ce811d42031c6b786ad0d561a9c1488da304d603d4575824d15de1cf43ff870501a215dc78b91f51e26129c2588ae71df6136c2478ae5088e3ba2231c18f08f647d43a18afd10fa22dc0298957058f014c57e833f23ea549c0d780990d5a1aac35385651cce01bc46887ff0e0a1cc43b9846301a2119c38c82c71d8e49c43cd8369051a2bba38cc073067e043c8fa81af0d4e306ca3c84650e32304c0b993710119119e039810f23ea1ab433086a90cd60ee40bf92a088c747d479686590d4e19ac25b846708c63c1c617844b093a48b477985231baa145c61b48d18132234245bd1f5018e47f419f86a714a121f619f818f2a4e06bc04c86ad0d561a9c14889b3116e09ac07a8aeb10fa2bb42b284671cce03440f8944c9367031c35391fd1366351a57ec33f021e47d406386ad0d561a9c3358d5d1d5601cc2b2877511be05fc3cd828d1c4e2bac1368d9700a602e40d1808d23e21d9c6e08e991d52145c6194743a3ea3a242b287430ee923b602992148e87031c9d48d588e071c24068447b831e11ec3818e47067e1d0c02992151c9d1d0e7258e471cc21ab435586a70522129c6c7848704d62b9a385cafd1ccd1c0e0c7847b2a4e06bc04c806f119213542c3870300a623b419f81f11752099c5d0824d242a1d0c3de870b1d862eb6257937e9753014c04f810700e619a433086ab0172076c251808d08a6111c2f986349743485474948edaa4e06bc04c8e731d063a1c07e8ba08e0713542c385890ae601bca9386ad0d561a9c14884a717520cfc3818ea51b4e09ac5768aeb08ca2b9a381c06f035e026425787031b2e36a407e80d1266a1c1c6c387ef11da4d6a381c4af067e041c0378073035e026435380f7090e034499a8ae70e0609ac13687fd1bce389c3d3817300ae138c216808c9753549c0d780991ce6364c7418e8701ea2e8625780d12a4a1c1c73f87ef11db0f0421a92c0919301bca9381af0e2a232419f8afd1e4a12bc4764afd8e2a014c2b28957a42a1dd2476c0991d5603f406887050ffe234639181a308d23752464c05300e63a24461c5650eea1c6e0bf93a48e2b1ab435586a70522129c38a833f116e1c6c7528f2504d6159457548b78d5a1aac14886a71b2e36ac2b28aeb1c461dd43cdc05724291dd6356866d0cc21aa418e83b90f3d1c6e353848715ce30a413585651d551c5635686ab052219b433086a71ce6364c7448e830aca121c5818c2919b2388c1b58057242a0c745e7447baa4e06bc04c80c71aae35cc6ac8d5d00de03f4257833f03e2034438287ff0e461cf4126826b1a8e068c6a58469822e062a0c7c6610cd6063c234947f0ae611c60dd853688d311a40c7866d0cc206ec19280c71ac63adc0bf83b1065d11a623d818f01d20374063866d0cc21a9c3ba84711ade397423483251bde0bf438a8e8104ca236c78d47159e3e1a9c19f8bad0c462ea2238c18f037e11c2370c60d289d11c6336866108d20c943ba847b0822063c0d580e901ba19a435386e1048650aca1e826104ca099c01c84710c4a236c2f891f28c4b031c6ab8d4d1b0247f46bc82fd0c4911c620880990cd2198423888db0be21c52370c6e1067e1c6c3cd46e19d1e391c6f282fd0dc11e6e3538ba917461834a684775a8ee063a374c6a717522e8c2328ba088f7063c0df94b308d306ec0c7437786ee3a220c7c0c70d4e11a405182ad04ca1ba46a7818f11b638620c7c46901461a9c15682650056031c3748d4f021203bc0c78e1b1c023844705943d0cda19a433086ab0bea383c2e9847b064a377c17e88d11812129c35e84c71c2d11ee37480c71a9e1a9c23480a3055a099423d8e088dd31a9c23480a3055a099406386e91ac61dd446d8ee08eeb11a412186e90f3650ac71680491ca201bc0c793cb1dc63b5404c86a701460ab413281eb1da60f042e987751bd6046400d86d30ffe1e4c99747758cc2031c6b184690d4e028c1568265006a00aca1e86ad0cda230a374c099031e1a9c23480a3055a0994015826104ce50f4a1581af0dd21ddc3ba88b68e2b1aac2538715119223b417e8e6a91db2344310936c919339bc17e88c891b704240158023089a023a464cf2b256253442438bce916f031c2388d6e8eef044426280ee8eeb11a405186a7055a099401586e9004604240778421011d11c60638d810976355c037847088f7042423d46e9835e02640c794930d4e11a405182ad04ca00aca1e866d0cc24bfc3748325119222fc3ba8e5d1bde3c4c6d180f726691dd6355943d094e028ca1582ad0d4e09841338265005602640d788b70cc219a42fa933b03d6090c3bb88db11da1dd472748ed8d56129c17e8df31b0e37b42438c2d0ba60dac67648dba87a090c46888ed280a236c73048d191a22fba476c5d31dfe368446dc48717ae18b45ed48d1980e11945ea4777813237f479592b128d63c3c08c8776919302640d786610cd61ba429e48b7a5fe4cec0638d6f08e222fc45b46e98cc2063c97f933b0d4e11a405182ad04ca00d4015826104ce) (q (ReplayFast.packedGroup 6 0x74c1268251063e05342118ece829b0af43368661063e1e7c9de814c83a711ec083811d03a601dc35686a90e660ee223dc469067e074c08e942d0d4e11ec52880c72a8a47f223dc0c71aba360423d873688d30474a1680771cea031c6ac824d820e1cca0e9c11d285a01dc356866d0cc21aac086824d0c7e1b8436c86e90526014c9d6808b02fe0c7c76781d3084711a475f41d3823a01dca1686e10cda198435686d90d561ba41498053275a0434045817f063e0abc11f808f013e074caaf842307151ba608682af05ad1b8608682af0dc20b6236cc79b0dd1093608e818f00ee1b641268053275a0e2a126c10d055e50b435686ab049a0ec43cd829305a5093608682af285a1ab435586e904991c260dd80ee8e0f00e420646e980ee19b4330805724fe4eb418f46d9818e1b646be46e1818e0ec46b046d9855e178c31b463f823a50b40638d592696031ca168d59021a01dc045817f1ce918960fa821e8afb07d410e44db884a14e226bc0c71af9119e06887090fae1ee42bd424d85260b5a0c7c4d31e4504760c7811d1c22119c12694b91c12031c26d8d4e849b38148fa8e13018e353c0838e0100de01cc04e8e0b2a4e09345d681b31bbe05cc397424da3ea384c2578e0100de0932233c11d1c2202740c78e0b1c02549c2338e091c0a031c6a786ad0d561a9c3cd84db1bfe380c14682691e29119e70586cf1c0a01bc70b9317018e353c03986ad0d520e4c1dc879b1bfe1c6c2338d88849b1c1c3f787950499118e05191e4849b135431a8e190ba217849978e0e823b063c08e8ed51d2a118c771824d0c824ce2231ce511d2a031c6b1824d26723b6c2318e2d0f363ada231c4d5095e0a6c037809903da118c0d68deb0a5e3b4c1e084351ba1118e0f680fd095e0a6c03794ea849b3b742b2824d1d6d0b1e02c91f0849b031c6b1879b09b63a5471686ad0d5639dc14682691415091615c863e831301cc02b808e823b063c08e824523ea062475092eb1e3d062608e818f048a47d412682c708c64c840c7811d048a47d41268189058d11ee8fa847a88c7135c74943778dd20d9c5ed42c7831e047412291f5058e0934336866108c60ddc18e8e7508d31a9c19f86e086ef47d412693a908f50936a9381af01323acc7378f2b00de12bc07e80d10e0a1ffc391873d049a3b3c06384db1b0109360d780991d1e511c0f8824d04d636c40d184691bb90b1e35491f52a4e06bc04c86ad07720b1c1bb818989ae11ec0bf807303121e6c0bf810700e6028c35686ab0d4e1d0a1bbc099035e549c35486ad07720b1c8fa8377271247d423d879b02fe01cc25d8393035e02640c4806f0c82369c38d8e3888f7031c9854377858206fc06386690cc21a9c6ae8d21285e01cc08388e501de30c426885f4858f0e4c8fa81bf018e36047598e6f1e561e6c25780fd1c861b641348e8f03c211ec2c34245823a063c06382451ade3c7c78b86bd058e136c75f42c7818e35bc385879b1d7d09161bb811d031e031c38c8715048a0b1c6bc8ec709b7041c03980a30d4e05fc3cd862501150b1e25d9527035e19b433085650d7a1dd43cf8941064a06ec0ba82510132031c163810103d2068c2c48d4b0afa045c3df818d0ef61caa163c93f08ea4e2c06c80d103d21c242c487d70f7215f2122c18f023a1c541bb87190cda19843538737048a399c74488c9067e183443e84db18822eec3a882c6848b063c08e83770e3219b4330856528e61dd43cf8e47048a1d460dd83248e6f031c6ac91fd28e635e238aceab0e2a159426b87748e33549c0d780c70cda19846c08e6f1e6e041c037928d0aca1dd43cf817f0f360bec1928e43037607b40f482270b121cdc3de87bb0af50dde08e818f2a4e06bc04c80c70d5a1aa41c983b906ee35bc72e8ea11e2e01cc3cd806f251a38d438d84671b451c2e71a8ea10d5a1aac3538e81051a0cfca5343778d52063c35683b9023a031c1bb870b0ea2355c73380730aca1af449f84670e311d46385806f0e3223b406391fd2ac235e238cc4bb09ae028ca9381af01321ab435586a708ea039406c871902fe1e6c3a1c29504c6008c045471b84de03d49494719818e47f46bc938b01a21c243eb87b90b011c2e26b83932a4e06bc04c80c71b023cdc039817f0f364a3438581891b611c2e72180f504de1b6226bc0a3018e1a9c6ae810702fe1e6c26b86258046014ca08826289af031c96b8d5c86ef1aa40c786ad0772047406387150e32073c1228d571c8e399c385887d058e51ca122c18f023a1c5438c84bb0cda19841228377064a23b4312446780a61c6a1bbc4bb048a040404f811d031e0b04353807501de0ddc26b833f0c1a23241638c4086ef031c6ac8377098a2322122c06f031e1c5408e9527035e0264233887d1b2603d412280d08e33031c35686ab0d4e360474794471e6e1e6c2b2828d1c8609a45754715818e35747258e7315fa232236cce6f00de4a4a26dc6a7182e306c2b2860d1e6d11ee03780a30d4e03b4a9f826104ce4a3a23ac0a30d5a1aac35392cd04c1118e3538d21285e528a08ec18f018e1ab435586a708c6028c15c826104ca008c01581f7052a11d408e8d6f0e363afa23ac46305724eaa08ec6ab0d5a063c23180a305721a9c130826503ee0a54080802b0046549c0d780990ea203bc26484d509a64cec23d84750e36) (ReplayFast.packedGroup 6 0xc4c33a4d6b857e48622ddc5bb0ce9359e17083409ac7123c0554d6185f60e1a6aec2f124ca1dfc1ca401ba70e48a400d4d59898a13d25ddc1011775355e01c84089aa711040424d4f8f1612041f14d4d857e18f26a5c5170269351e921821897eb2fd43874d23a4420882690d2a70e7d320e3778080989b1b6c3ac4c4b80ae4b5a624c3bd082d30de1d1832e893f127c05c4c33838e30c608d8160851f06b408c938685170a3c35c828a985f0f0c222840a985b0f0c2054c23a7a6020260fc785072d306e1e483c70ce90a2602e8289094202e2609c69f0661302615f838e97eb4bdc9c34179820e05e402a92d6975303d4024826f17512f6e226818897af4d940544bd58e6a48a40a94bbb89f61be427b4bb58d220c925d8c69106390c8e989815286370c6c3338322975b4cf420b47418232054a1b8c74128ae0dc2368c0770da12ea604b931a823b025c08e4ba180de4a7257ec06f183d2bbe03c92268dbf01c436f45358a6a14da572c09b28452b7e07d950e849715cc125458189821602402c0712731200625c932e8fff025ca1347fd80f249d23fbc07924e51fbe33b92348fdb1a9c920477780f21dda3f4c0972a111f9615093548fb7031c8fe47d9888248c2040c06b010101f6035807c810701ac041407f80d601fa042c06b0109062e04c818a844f01bc11340ad812e02b2057c097015d093e04d824e831b02640c641918132064220cc0710831105e03884168153025c054446d813a11b220ac07108291076038841c883701c420d422b80de08aa117c06f045d08a60378228845b01bc116415380da054a0a7c06d029d05460368150829701b40a5446b813a11aa237c09d08dd02ae04b80aa84a7026c12947d78cee486a128c07504a11f163fb87c48e9320043a446d78fde1b5a389c7ef0e251e763fe94a08f0f1ff43ce47858f0e1e123b8c7870ee11d863c387608e9f1e1c3a747d58fca1f523e6c7e50f991f1e3f287c68db7201436d47cf900a1f3a3bdc77b0fb51efe3bd87be8f5b1dec3d6478f8ef61e3a3dec7bd0fb11ee63eb87b88f6b1f5c3da46d38ffe1b4a3c5c7ff0f151cb63ff872c8cab1fb432a46db8fd2195200dc6db00351b5e36b801a8da71b4c00d473f80de1cfa4d9c11900da49ea4abc0ff00a64b5a4a1c07727d924fe03993ac91a31a1c93548c98d1249ba461c0a3249522de08591ec90fb043c90740b9813e02e22e4c6790b9108e603b823888f3029423c447d814a11f2120c077048108f603b823c847701dc11d423f80ee08fa132c0a304c90976051825c84bf028c12f4261814609823ddc0a323c5098e0518262869f1a9c1a746a18cee1a82290c67b0a4110ae03c842a82c301d40b0408d80e60232049c0730125171e33c85c68b9f19e42e745cb8cf2172a2e6c6790b99149633d85248a3f19ec28f45238cf6148a047c073011d1a9633b86a48d4719dc35143558d4e0d521a8c6a706a10d36353834c829b028c0a647a5818e4cb23cfc17128811e5608592108f23031c6c04779818e35da3bac0c71ae51dce0638d6a8ea3031c6b3474d818e35723a1c0c71ab11cf60638d568e6f031c6a94733818e3532397c0c71a8d1c9e0638d4e8e47031c6b14721857e4eea38dc6170d751c6603a805327591c5603a81bb02ea0582385c1bb00ea05b495547058fca1d3237fc0f925451be624f92008dd301d40dd817302c111fe03a81bb02e611fa370d3190e791b66365835d23b91b3e02980ff00e64bca31fd40b0e4d11ee08784f688d31ef43bc4423a572022a1bbc77b0f4909fe02b923c84a3015413f41978c62022c35382b10742499c1c640d18ffa1c82045c0d11d7e022c0688eb6823b0a6c07a927104d61bfa045c11d1d9603440dc81830cda198418f920b011650b435380a1032e00a401a8239057a11ea045c11d030619b43308ecb01a20c7c90586a901161ab41dc819b0d5619ac1288377094e47d429b424d812e03d4137804901510346045811d0142031c35381b9032e00a4010927d1ade358c04e819903363b2c0638d5d1a9a4e2c6a38d4b053a01b40d98047049a02a437c87ff0e0a2eb40688d73097247d46bc424d818e099c13593c71ab1022e0458077023a3b2c050866d0cc21a9c0dc8197006a4fb418f83b12835074e149818582060b62045c11d01421a9c0dc8197006a022c0a6c6a7281d022e353811d014206e40cb802100520434765866d0cc20c9406381850116074c6b1408b8d4e02840dc8197022600840148035021a066c0c1920b1d96196433486610d560934318808f0116058c0ec82510c7e05348fa91f708aa112c2e384a90be211a410f8423282238d478f8da326ce09b456f414d829a1aac25384231d023c7c6f78f131b46026c0d9814b096a03dc98a463f8d4e02840cb81130052060c9058ecb0d560acc9f380ef094e12b426a86cf06ee3a046f78f131b46026c3c8437786ee1e7a128c2511bd118c60638d60849b04341d892130f3e031c3558d571ade35346ac82fd08ca18341268d8127ce129a23dce750c1a3b3a234c6311cfd108e3cf894308ca093417e8e470c1a39ba1bbc4650499094617e8e4e849b0ddc5d8414d80da01bc6f1411d823a50b40a694b9057a18dc2f18e18829b053475b814d023a031c6b1810700ee1cca0e9c08b02fe3ada0a6c469023a01dc336866108f6))) (q (ReplayFast.packedGroup 6 0xbca207c7af0f621f1c3b0840ea62f0f7498ac59d0b614c36348853685ef4c343e385b30c96194417b8696a61b1d7c3fc82f50c9a1a5a985c1bd1e454b8e2d192e2a6131a442994eab8eba1f1475582f2a60f188c75fc59d1d7e183a982c6210b42183a981c3610c3602dc148530187d20fec01d52ff86d20e5a97dc2c30c894be687690f90c1a440a979c7c50fc14bbe36487d6a5d7168c21285f2a5d31d7417852e38bf2171a803c26f200d4b7626e8642a5ab475436052cd8fe649949ea52cb85e64b1e3b087fb0d314b0e33c86190d754b0604f80a305220a2c30c88e0a57316cc95bc7c70ebd4ad604f80a10351136e34684daa5670b7c9ba52b18eba4f32955c36b23b1404e1368269202543363f9926527993fde7fb826b21994aa63fa869690bb078442b856710b94a8e2ce85b2a543027c017801f014205140d4529d803e00c410c5299807e01f288dc2d9051517662ec8674a1631b9432149558faa1dba480c29111f7037c06982d891f3168c33a48e1803e00c410f46e38dc62022373c3010dce1fea46cc4fb094d232e01f807f284a1fa2460c8d9005e03740b0814702ea232c460802f01ba058406f81d9070d23060ec88c0918f027c05086b911c12306480925711821df447c854103b623ea460d257118215040ed88c69203028c05090b1223e0cfc8b1477d8d020b8c1b2877c919700bc06e816102ea236406f92990d660d841af838701464a5c4658901112e0d9488d824712a94a6604f80a111c31c2c0d448d9805e03740b0925711b2076c2b688e0a52f1a24351529581be034c16b52918d121b24351528f856a07f411d528d855e49d2945c05f01714a2654b8a8307b629ca943c1590a06147c29b853909a236aa93fc203040a19d293ec675040a48da93dc09b05324f8293ac1f5047549ce1b08eb29b570f0c6d55271821a0ec4169526f89760f042e9841ca4cf174c20d524b813a12e43ce524381f203ec86a457f8b1e15fa920c6830d8148f608681bd01dd48e61d882d4a46b0434918c1bf01dd489e15682d6a437131427b5127a24e0ab48a45219820e312a909c05701191b0e36187f0a42316dc907d1df0d2d4826284852d079e19d2902c41f00753cee03a8f3aa40716742da51fd890e120c7e851e5a3ca0cda8fbce470c2147ce32291f18dca1fe28f2c689037a47928f6cfd902d23f028f2c1e90d8e4772840c16502d642028f1c68923bb0cbc3514f3b80f214ea79bc10f02023f5a706c4b1086e383420d4f1387460bec789832e9e6700fc24380aa9e5b15942354e2d84d638b2795c061028938b605494032831003625d860d054a03dc24380ab0dee1cec3c3846d08de003400c8e2d030e094a792d3650155365e079803f0b26365c27a4d4b809e352a791c0a3056e03ba78fc2bb04713c6e21f85170aa91c4621f85170e2201fa78bc11502323f0a78ac2b1071d1c4638881349e2705d40de86670ce614e429b84d103b6161a787cbd70dd93c1e03692b49dff01942e1821e9df7019401d4ef98b521a3c33a46e185320b3437094189de70a640f78269049d3bc607680db0476008c0474ec389963b0a776c1c306960adc1c34ee98c220b6e1b1824306990b5616d80d905a93b9e3ae87809dc70de4172834c9dc313549024edd8b3616ca76dc6230d813b661f885249dab1b1c3eb4ed38a3e19bc2e34ed1856e0e3a763c10509f13b0e1e5842a9d7f16c475bc7c50fa5103e17a86510b6910162028025081d3ace08280b89d5f017c24b83c5080d3aae32885b09d53025c04d82729d4b1a4429e4ea18d220c7a74ec3f70a493a6636585989d2b0b7c1b483009d27140c29047478f9e1d1a747c3fd0b991db63b6875d27a9184e31186129d0f1a440ac85369d07169c01d4e7f87e612aa73dc2b7071939de3f986989ceb19e438d4e679cce0bca739c3d70b6139be0a185229cd7169c2d2803a9ccf193434c4e6586b21aea730d3fb072d39760ef81d101dd396609f852084e70b241394e5587ee147a1a2c2e1068939460fb825e9c97027404d8e389c8f1fd43e94e398b3a185271ac2b706964f22719c06f0f324cfc1249347002208a2716c09d09761e72711c09f2a01387e01082189c335204a8583c50955385e030821e9c2b4d943c94e13882e383661f8080917706fc08788ba900301b4400922b02a5382e33c821e9c1301142198417187e01fa702d0350ba64092374c1230dd137fe30d84a89bfb036c06c863a9bef04246fac059241137ce0b881609bdf06cc17e814a9bdb14842064deb81ee012c24780ac9bd303b427b4de783760e940f44de3837a07a26f0c11105ad377e02180809bbb16b433a4dd5879e0f3433a4dd1a87e10526e6c09b054650c26e5c2b1074236c26e3cc1b080d37066e08dc5876e0ebc35d4dc1834e480416c82db01da02dc27c4dbd898a10aa24fc5030a3d0a1e143849e9b770ac46dac10d074a0b4a6d9c1ed28fa4a9c1134db182220b626d5c445085536a603a81c701dd0eae1d586ba9b4f00fc21e848f1b4301fc6ced4250155366e0e481609b030e341c7835b1b011c2603a87089b2f12040554d8f874a362615894069b0f0a949a343a7874e1aea6c0c2e5246d35f61be80ee917f0ac40e588be9ad7072c6b54d798a061d9a6bbc3bd08291c860e380750e4135ce60d840a9adf13546a643198632) (q (ReplayFast.packedGroup 6 0x2b4133826f27a641da5ddd3c501ce00745dd849d24e53d1602780791ec63d127b5c2c907353d8e9e793a89eb710b403c8f51229e3ed27a2cf45088210fc8c84f45a32610f48d54eaf87624d9a6f7c1b3275d2fd67a8849d1f69222e0d386ba8767143409a404f80f201cc2c88f95009e3ec2144c5951e75013e216804f0a1a00b400e807900e6145c7d184070902439c03a8f5b02ce045409780e505123d1402383b31ec606a40d68361270e1c5c9b280ab01ea49c21d9c07300f235a43b9819d0d764e5c03c80731f6616549bf4289885a00b400e840721ce01dc03c80731ee201d47ad8d690ee63abc24e8fad1f5e027425783b31f0a0a6c07e8f07035a0a22027c07300f201d47ad816717ea3d14027828983363d8a027c42d00e601e403a8f5b02ce04540d693870e2e4a945fa8f45025e04d4027804d1f463dac06a828900e601e46b4877301ca00b400e81a70d760ed4a008f851d26425420380b711152fd6039807900ea3d6c08a8def1ec606b45fa93e69bdf011c039807900ea3d6c08a80771ee20394071802924ee04d4387871325ee1bec6f793871f3e02f41a580a91ef6099c1359271a4e23e129f3c04702694f963378522a7bf47c432153db8d1a14f29ecc26f01594f5e3fc869a8f7f15ec3df871e87674d9c1d5c3b307554f4e2e1821ca7971fec34d53bf83da089a8b4c2472399175631385d49f273e4c7ca843f22d13e4e21c84311f2516462c893978ae63cea9c1c07927a6465e8cb8439269f10dc8bc5197a2de45b6220916c9e9b01cc7828f4d086a3eea7dad197087e46ca782c4391e093d360398fbe9e0b10dc8e145919e9a4dfc7da8f05034a1642943c1f11741470610782f923634adc2db4591885a10cc21c92870b2247048d85287a78a3bba8e0c4390866031c21686bb229e164c8d151b1887210cc21b80c7085a470c790919d0d7617049e590e69e0b3d349bf8fb50b2201e403a8f05236211048b6909102d205ec40a51b180f23d44063842d22de46ac780843d27ae464a8d6c2a1269d3c169bf8f4d1f6a164c782519581ce035427b514f81ce03549cb510d8d224a1a85ec2c9108d425616488f4a00303e403c8077217a4004021826f0fd2509403e4f058b22031c21680e701aa01e48d88f05087e11048ca91ad034a4efa2c8c0e500f21b2c84a910d238216446d8914ea38301e49b3914b08824532886c6cb01ca10dc21c910d0b224d9c8ab510da706470284ad095086e10e42ca85972381425603c8077212a44342c89060a12b0a6c84a80f900f24f640b493db036654b29edc6c710e61b0c437509580f201d484990950882164484853d98b2a46c27dad37f1e9a10b403c80731e760e2c9e893d327b23ec47d78fb508763e8c2ca807300f235a49eb53d9a7a601cc79d838b085a4f646ba8fb91f7e10bc7d4859527ad4f669e980731e760e2c216843508623eec7d3859527b11b0e3619252a7b301cc6b893d782f64ddc0d286bb0b824f2a9e9c07900e63e547cc84351f2d4f469bf93cf8b263cea3a9c72d0ea50e2e03c807507154dce9b99250a7974eb49c685fea78b00b400e867b0cf2102a9dfc6bb272f126c27b52c7aa0e1d0a885c2e5069d442696393d4a1cf00b400e840b0c2e101a872c42d0c1141c63f99063a4ca4942830c07900ee442c9cb91089ea7439c22090e49ea346bc22091b29e9b3d4403c80731e9a3d4c82f844120c13d4e03c8f5120c6164c9d44f51a77e216c7a88439086e41c42c990689ea301cc7a993c5085a4d747a853c580e64f129e4c6db0fe14f162c98f519ea210d47a753bf8b124dfa9dec5a30b914ee633786630a714ede30486070b4617329d9c59b0b614ebe153952ca71f08a417d938ea75b1a349c553aba4ca0be29d4c42d26b94d862e19360a74f19f435f53a58c3602dc25553a1878211aa9cfc75b0fe54b36966869aa73b083c2db48c589c223129cdc019000e384a9ccc6eb2592105270ace150155357616f8d5c9c130ef4704539780f201dc039843508823dc29cac07900ea14e2626cc4d05e13b7676e9393a56e0bc29c7c0e300f201d484d91ab05fa174c8c68c0923894e36344938b80f201d49c4c5030a714e162e98862a70736c48ac53818f160f829bfcf3b01ce038c2c34bd597aa08ba9bbc029003a05129bac0e301aa0d7c0f44e658d4e39929b8c6270d7d4db61b4925926d70e549b4c78510194d9e07280d505b14d8e00c841ca6c30074015821ea6bb039c06a84faa6b74b5c0118238a6b31bc43cb8437082a002403f535785362e8236fc6df04514d563378673040d4d361ac834ea6970ef42188414a69307b49a2c2a904514cee28f8144819f105c06782289907138c64187aaa673014c07f808ca66f12bc241846b07c24cd63c687a0a667488c215533189a610aa716c5e724e9062e1e28478800b0cfc13593310316001400a8e2ca6631ca4973944b0dfa2b9400380a8a65f0d6c35d532d8aca0642716c2991c591d060d68740a65701b40da93e087a714241e98674a6530a8411753278366054a991c0ff011d4c8620180610b994c7e2cc8f3b09e13b8e1ab8ee2907f083c41f531d80ee08ec01880eea6371fcc3e185b0a6331a9c1ab86baa46719fc34a47b18a061a4433a47af8d9648ca327c0550121146e34586030d41103e1ee840f0a36193c32985b5256e) (ReplayFast.packedGroup 6 0x99401c950aa43f487c40453c58cde198c29953a987e64b8a9cdc36916814e5e08784faa55319f495487d2a71f159c5c2538587a6542a9c1c7d126eb1f7c321537189c2190a9b0c68326e14d7634485329a13189c684535b8eba0be29acd40d07354d5e01d82ed262f142c33a4eb78b3a3adc98b53458c5a1f2a99bcee707354cbe012821ea65b195c35d53298b3a4782991c2d105294c6e07481e89d6f3adc30a4d0b8c42342a95dc623076549ee072803aa4e713ac2cc52718c461f2a933c3f50955498e3b082f2a0e341c48e8524b9cc2474291ec2170b99487e3fa9252a3cb189c9205197880212aa450c04f1141465633e91e0a29f0ab416c4e479c8e184a483c04f120d44a60fe82b504c9444e22485f50c01443e33e86811689439e92e91d11689320e07d8c82800b0a74002509f8d4e4cba6e6c1af1b990476037811c8bab1a0c2ea509581f64d62809c3bf266d3fde8098ff68aff12cc2bf4e0d81f63832400c1b51001379e0868de6a12701249ec5091855e4d6a840c1b126591ec633d87b0a0ef12fc9334d6381ee358a7dbc11124353dc6158923c9b4f03dc6d34ae585462b92125c147049516060db8580900b0a9440247ff807e1ffa70dc1ff1ee111ae257846a9c230acc9034e0f86d24962604c1cb18110a1e08282868fd303cc3f44e03818e487a700c099013a384491d8e0f0136380ca168e0129f6386c33486611f6d41863639296a057014c9915029865a4a423ddc2b50f753df6894912508663df280ac0ed08f140062e986de9fc3026404d83449f77135415c80ee9f6f174c2fa88649f6b083c13a4fb38bee1a827cfc1f504713dfe172831c9ef74c243854f75855e08fa7b9c0350042087a7b8c30304793d960fa823c9ec719248f8869a9ebf03e436f4f5d8ce60c827adc3a323c910661de8418848b133c12246dfa7361b7a7a9c1cb0b0d32e60f89328996b32d465c8621197932d6313862319693d4634785a30bdd3c1608482d88fdb48dc13c87ec8fb33c147dd87d91f7d3c167828f509e9b0f7c1ee8a709ac300fc6b04f4783da0a9c1134f4583ee0872757c675183637ce2d5803a876719f41d9446b877e120c2354db38bc24cc26cbc10b08aa0232461c1fd118535860798f0f00f9304e09192e4977700941e2933a918b046c1828df28c6f1a342f746358c6a03b431b4815855e08ea409c43b091e012c07b84b1077a4d2c3c9933f0f161eac1f0854309c5203e04c8119035a4aea37fc05908a60232317c67f0b364c6c34b4591a7921a5a034c5d32689013e03a842d009e01a42c88439086e426c9ae807500d2013c2c88439086e426c9cb8593213d164603a80731ebe10d49e88f5c8767498c35f428983da4d5a0d3c12f1d25052ea0c944b24f501a62c8804f00ee01a421c8433086e05949bf93d11e9a444c8ce814b03ca4d9c8ab80f90dfe0a6c37592d926c243a46d981ed271d052e034859102ca2052034d37f009e01a4218843500e64f447d38f4d0b22059c097842d0296069c03b80731ee6039c072802d003a3a4c20585f70c7a4e147de41a783b620ca0a5c0690b22059c09785451d26076c4144069834e304c0278591085a01cc7b18fb9085e12c47d488130c5e203c144811500e601a40a592fd0e2e025c04e8003254a3d1c7db84970765203e03980e501fa203a144c42d00e6013c7b18fb9085e3ea44628591025e06b47b2819d051118be07182fb1826164408a81a700e63d8c7dc804f096218bc07280771eea0bf41c78fa0918b3d8c0398fb909c2216a409c07700e63dd4072829b101f481c7c5462f80ee01cc7ba806907620e8c7c58fa1053603f417e81b325fa203c1938812834f01cc027842d01c603540b181a71f5210bc7dc862f279e07a2317c1e126b9069e039859102c635d403b8f750ef2304c097842d01c603545dd8fb9034e07a49ba83b507463e8417e86bb085a01dc03a90e70a4223141d6c6650ce60c920d3c42d0b2204bc60980731aea1de40d383b5075a18bc35d41a7885a013c0398591025e2eec7dc81a705130a24317ce9321cd0a260398d750ef20a2435d41a7896201dc0398f75022a039407180690056069c0ce836106b63d1c7b2825d012e03dc0d68f7f054237343178d611f41304e7b1938297eb04549c344f5836a4e1a027c04f00f213d4216919717774f3c9ae44f5809e1644097842d00f201d4016801d1d5e3d1427a9081229a11048a591511f5a01e4039877317764054079848117ea1bb4a3e936121a12fd607980411e4913d62168f45278a1644027804100f201cc3b980f91ee2059408a8d9709ea2eec830829b0dfe1bb495293611ea636cc17d83b30942069c35d83b518250ece016801d0766101a27ac07900e61dcc21680e701aa00745fa8f511eb613d493992009b2f3dc40b280f9085a039c06a807900ee01a47cf8f51205a47bc88791a905361bfc37586ed26ca365c7bd91b49f3f3dc40b280f9008210b403c8f9f20c21bfc37693650e5a4d847a98fb3204e11048144fb383da00b400e80ab04de120410985af08113e7e097802d003a3e7c7d6ce93080d3e7e248848102ca03e4020807d0dd61bb49b2936120020a6c055887d00f201a481590251ef706d49254f7181f2010403c80730ee610b403a801d0056424c220816b212201f484b86ed26ca2eec7f091950902)))) (q (q (ReplayFast.packedGroup 6 0x23665ef8545178922be4f989cd0a7e278a456c09f014a034c07088d8904b013c41240278142009c9b548ab99120d32015c02b040e096c07748a98ace33ea452d41723fd228e05080dd01be0e3c9b5481d814200c466c402d893e0ff41fb8b6109e60fbc23e8403005a140c92b938d0d1224c48ff88ab115e229440e88a3115253a42a68465237122ae45688ab23fd2d86016849f07fa0fdc9c7925716c2506c2a5947296c32d845b654e989be13845ad4b61932e15445b054e1a7be52aaa6ec5a10c4218425b6cb6d171951ce2b38b5ea8374f7c5b650b189be190a5b6cb6d17162e3c5b0862321624972a0bc0e504bd2e5e92e8b96a7bf15bc2b38b6aa6d70d3c1a880a319114d7605080a306a1492606980dd03d147fe1ad8c8900763b8e0ca8cd89a2f0b24a6d4c8985d60bb401d4b058b4e081a4e9c1a9020207a24a0d4170951246ea6e8b1a922f188c9d3402d805a245c48d8c6d005a245c48d849f12822c14a5d94af07ee274a582c917093e25041fb92570ae6345c5828d1913ce326c311855107652c1668b802d122e246c24f8941160a52ba4a0c40307de140c344937f0a4204f4498803b244603742c349318cf21a9c17585a70ce9246e9248d7923fd245e48b891b126231b401686170952159c05a809f0c2e0d6c4a08ee297a335e427d4917893e246c64485670ade0ff466b891712322f42644c49f07ee0ff448d94bb13a7159c2b789d31912188c27093df24b949062d0862d1dd24902771cee30a4a3a3c0cf8d46a4c317dc35249d38a9e495c4e9465389fe194c930491b9236127c498c3fd18d9246e68b891b126624c4311849f07fa0fdc6678c9b09ba53845e88d188d834dac36050b18ff213748584ee38cde169c2d2941b0a45246e24f8d17160a0ff42b594af123624745e8c40307ee0fbc33c86a70a064d74749813d17a21a2401d82eb0ce92f462d385a326652c165e883fd06b615ac3118b0524a64764a5b87f329e20d8c1349265048651cc1784bd1805a53a4a76867d06b615ac7718bd105be1a5c311867d0fe61fc4a78926523aa090c17986c1025e0d8c291867306993b8e33e8ee304861a5ca78c6230fe61fc43e891d50c26156c9d354ed8cfa492426c86970ff21b94a75c6230c8553a634986cd29be537462f94e78c460b24a5bd1f324a5345e68b849f07fa52daa3cd2530fe247542ad9478a9c7168c3ae53a98c2e4ea2a70d3df24a5537e33c8617213d330e679856b1985507e1348644805b00b4a63941ea4c3498429154dd8ad62c12a6dc781073553669ad874aa9af188c307864b0d81472e164835b0e961e041ccd1cb04860d341b18398a83f11f401c8025283d535610794c10a320bdaa69c56d0ace33e2a2cc6a700760bac75743799dc60de4a2c54d1964e34ac69a94cf841e533633e94c4a9970ff428f54c9878a11f29aec50326b9303633e868118193576164820f1ab9531e1fe849ea98b494c3add1e10fe619443ad54c1841e48449ce94bf8c9a4e4aa5cd4b9297715bc2b38cd4a973345ca5bc56b19bd1d76353875ca96b15bc2b38cd0a967083c50654b1841e519aa57d4af0ad6159c67054af9a3215bc66b4d2797e631cc1b48d26a95b1a3c2d58674a9572db42b58b80a94b230c1a64d1b8cde1994a524cd9a46e0d3c15b825e98db31b42b3856f19b131b6671856b1a35317ea558c5f0ad631b2a55c5670ade3172a54ccdb0ad6344aa53c20f1415529611a85f48ebb0b943d842f58eba1f1417a92b90b69528e28f94a187ae483aa23c06308114aa69549446a93f04bc928549d87ae04bca33d46724054da63468eaea5730f5c0978522a4974ae417c458b86d2492c2c5839726d24962a4dc68f1d5d526603280610a45331e67b856b198d525e67e856b1999525633b86a705ca1a2c33a54938eba5132a48cbdd0ace2f7aa47cb0d0ace2c3aa46c20f29170da46ae520fa41e4c52a43c20f1405520e2b4857119a151fe2b4857119b151ee032840aa8f318b434186be9cef0b7c3f58e76a8e70b741a654718ad215c42b68ccea8df15a42b68d1aa1230424848440f8a8e103aa36c2e51dc60de4345832911860c72a35c59b0cfe4782741c5cf0b9210047415467a56e0be2a32d36b27d55186172945f8d1e0c8247cc69111f14e7e107939f23a11a6634c87f30f864994901851905f1517677382f8a8b3230c7bf545785b61b02a29c68d084a14caa28c67f0d2d513e107944d85be0bc2a23c5a10c5a183aa21c4cf0be94cb699685f4a8830b0c146543d89b21662a1dc4c308f150c635382e51df14e6e9cd8b9a983f307c406539f85be4e7aa17c5a328571a3433a54278922130c28f85052a153dee7bd853aa847130c27d541f814a141c28f8521078a506e09e803aa82f542c26184aaa82b329c2a889f0a82303ac1c7540f806e542a737c3ff1cdd50363e987c52629243e027890ea4970da4925540ba76e173aa02c2ad04c9500601a803704ca03b4a8553c981d203ac9e453fd83860e329fcc10b011d0d160c18344a46700dc0128144972f48cc5cb53f786c60bfa9fac3f3274913b627680eea7a704c4179402d805a4f4a9f8c6770d8e1aea9f6c2c307354e3e9c78b8ca7d71a141b486c0a7cf073407753d9825e060c0d453d381ce542a9e8c68d0be916462d0867f0b211da63b48d66a79f08140fb85c8a793) (q (ReplayFast.packedGroup 6 0x34ac2078d2d128a251c35386471a2615ac66d8d2f0a0639bc95488a91a511f0634c802d17161f0467f4b8b8d3200b42b38aa293d715bc673469993d61a645c5840f1a6600b4a684b0387d6147a543cbf1273e2c7a34cc9eb1a4652cc34c9257160616748f0864d0cfa0bc454389f50ec215449e54b0393d6103c55842f596060bd42ac94fe960716745814cad8aa2483c95c92ca964f52fc2d94a8798da35e465648a98d1a19d435fc5a91be509de31182c904ee1afa34ccd2313d61a64593820f1152533469a46999152348c4f5869913d62a1a34cc67d29661a6454a4d23944e27ae2b389ea9a0b495c4c24c7784861f44a6c49eb98ee33cc92b8503144a34142a78e930a3e26044f5812f07ae52c2682ca2518ee341458f94cf1a4934165128c770b3a529c453c8a70b6533de14e80fd252533ce2b68a9299373be4a5691fe9923083ca624c778ace103c55442f5900e202417a87ea93c7019469148a9881e278c4544b998c4618423a4c7490efd2e0628485a928552c962848ef893cf188ca7f929f0c2122a620788a91a051b8607e86e092372e646408d5d1815231e3c386f6914f1f1c9eb414b8532052a3e7c6811ced1a6634c85130a2a519a2dac69523be4a8a2afd32918cd103e20785b5005a157c3e788c719fd1f3e20785b5005a1f022afc40f0b6a00b42af94a88f8315a4689455f8b6a00b42078c771a562c944a389450cee0d6c35382c91a26157c5fb82e51a5e191c311856919fe140c3ae849f1cde0f24a4d91ff1a520814341834d0c8a0d8c3acd2d50fb9157e20785b5005a31dc59282c91a5634bc1b4862328c9103e2da8aaf081e16d4660891b18a652aa207c5b50f8251b44638a0d20521b242ce840f0f9e083c54385692922188c34282df25d20bc43e987590c1e157c36d47cf8ad22de2207cb8117d6103c10782df0fae3b742fd8d14881f2e044f38c9b19e6083c098840e8f831a242ce85b50cee00b464892570a06127c9c68d79249239bc29083d707d604f4aa3819f28b2064c45393ef02c2146c35893150f821f0c3e787df0c1e190c23084d9094d324655085691529313617294a51efd2c0e16f8c4c950f51bc682464786b600d477142778b3a201c40587c30e921f44372920304ee183c92a8646926f2a1c2b58aa0914f188c69845b5914e00b42da954d118f51b43648677005a4e3498c88c70c39229e2da946d0d9200b4a2e88a71606159ca6994bb126e231a581c5671606529c5664b038ace15b43649491291e2c0c16f820f0fc2188c76e937119ee23446484bdd85be4f4a581cb0d16062f72453c02d0b6a51b4364856727be545445388c6a8bb00b42da946d0d92541c9c688c718d934761078a1685eb13fc17a4b03841e524a463c677213e1a246bc8503093e39bc3508e9307d6180c09e945901ba231c9f745b5805a16d4a5a85670b6a15bca5d93df19822c0c629c20f159916d62da802d2a8a159c68f8b1d1a3a188c164839b0f061b94aa686471af2138464e4acd893e527474945b58ace16d46298acd163e188ca2e856d161951766bc849f1d262be41eb812f26e23aac3f04c5398a616d4164945d24ae15b45bb8cf90c461914aa587dea8bb314c924856d059254145c18cf9041e3a4c1cd812f28b9541634486772a2635e4281849f1d2604f49c6814307ae0faca2c95552a09544e5bb95132a961dfa629c5b50ace31c43118c530ada318a629cd79093e314c1eb93712aab4bcc98a553baa4619122dad53b0ace16d2aa3c6890cee0d6c281849f271a050caa3927c8b6b3494591859d05922e1c107839b0efe1f0c2da856d07ae127c67e553b8ace31d292ac0a707ae1184a9d4e0f9c1e4954a2654d98b3a184213ac20f29b209d293ec6a724fa3362aa9c32b0d455546107939d04ea1d3c3e4554d8ada159c67a554b8f86083c95194d2992315b42b38c90aa9339bcaa3c3eb191155162b38c6eaa870b7caa0c20f27274e4c9514935926a1922a9fc2c9239e54f6a938394aa7713642525539872e54de77382f2aa6b347458f85b72a671f148e544ed804600d40a244e589ca13b2a98c3d7093d54be92b899aaa57041c04953efa7de14daa94c5c700ca086264bc54d192d549e3728782aa4b043c0f480eb09f1548e1648a62aa431334a40551f8a1219d2a8ec4c3290151e631194b6a55351e4954551b88c20f5c2515519a54a1e4aa8ac56d0ace2ddaa89c39b2a230b245865471a8e2543e02f81a8aa1b4c042e355098c464faaa83c5670ada33f2768d2371da20d3aa82c2c9239e19142708cb4aa030b243224ee987f6172a671cd050ae2338a698c6211a611b163ef87dd0fa2475435f86c50c963ba2a6bc7df0fba1f448ea861305b6535aa7fc6230d0a1afaa7ec623243f487c9d354fb899a11e22ebc7f90f9a175aa76c5a329d953de31b82bd047153d6212845ca9e7168c2e554ed884a18daa38c1a9020202e25dac1591769330e0118039080d3306a388cc30ade159c66048f98cf223e2a39cc870ade324a68ccd19115d506e2a085450a9227228fbd1f70d2d505e2b4856d17d54e3e91d8532a32f185c05a9196a373185c01280b50802250268cc5430a8e32aa016c02d13992db6682854f13c927364e6856d0ad22a8229fcbfd0a7e2f2a5b0c2df0d020bfa4f9c6cd29bd278e2b685691a31273654985671529) (ReplayFast.packedGroup 6 0x9de102802b005a076c13b44ef86d2476217ac7c3262909de3e282f504ee13bc4c9855116b913be2ce820f232a13ba3e2c7c5181a15244cd8c9113f109de01684eb0f960bd413b47cb86b619cc33382ed163e23d403c923b083e322405a881a85eb0bd4323c67d0a26483a17ac5490ad227ba13bc647005a0d6c0e88ed102c2066c3e585730b2a0bd45d98b3b17d2083c33e827685eb0bd441f84ee8f97166429d86b12476129a362c6c50a8a15244bd46c595ee15444bf455f8abe15142a489ca8abf32542a889e08a1f15a44dd42f58d0216746358c630abe279c3628623283d08160158cd7123616741028b3715e62b4c571836905be1a1476d880724ca1fac17984ff0a1e04bc2908b16840b246c2ce835b040a228c543820f13da1f2c44982df0d0a0bd2449c0671779221624986ba91071a342f8487b8c462c6240dc3f509491f3e8d882f080571be401547cb966e550c60742eb8936127a015c02b15b61f2c339851f0a4204fc568869305ca0ccc17581430442437c10787cf05ca0b7433983f11036220c673481b90f6206c44288930d0232b258fc5391b3614ca568c02b15b61f2c339851f0d260b94290813f06660bac0a1822121be2c7c5ab83d70d361fcc3e1931515a12d5e1f888a119cd2c7e051809f10f2447c136901e8f9f04bc5ab82f7041e2c1c2b58b1e8f972b6c01587cb0f9e14941eb869b0fe61f0c98a939d14251f3e01587cf06b619ec5bd4b578d361fcc3e1881daa624c523e5cadb005620743e54ad1970615ac5b8481d903a2d5c5688b9b24ba2d063fa8d16903b3a4c2ce864706b6207433d86a70286140c348851f27160f5c75785b123be2e5a3b3c3f109d61d9c292850519021ac40d184aa8f972b6c3e58b4116ae2b44340869505921fec3c2939b07291f2e56d835b18161f2c5ba4c0b95b61a4c015802d1816439c3f987c3262a0f5c292813f066618248be4c0b87e2302c2924c818b32068c36a84a496eb2dd42b58b869107013c441461584861852639c26f1ac12b6e015867b06b62b6c5c2c2e51d262dee2818691033249f256dcadb00562dec5c289ed0ad62a3a5c2cb850ad62dca605c35b03a206647684b7b923619ec1ad86a7114620743238e930a06495c6bc812f0286147c199890f150e0f5c9b494670c6a083c8bf8623166d228e1ad86730a3e1d9c73783eb121e228c6444adb805600b43638adb0ce6199c1728e5923b92b6e01587cf005a0d6c35393f10c3a1b1c33d8e930a064e346bc814315b6146a3e7c02b0f9e2cce0cc8e929237302c6408d4306d2246a30ac4610c292c8606c80d7071d2b6e1ad881d0d4e326a543cb5915a62e140338b9c9237246c59947cf805a0d6c0e88ed08ab30ce419042db8b3a183a015c6f900560b6c17287cf150e2b6c2b4855895b715a45bd47cf96420b6c17282dd00561f3c2b48c728f9f55042b4859d15b61a043e78511241d31ce2ce8b3d0d02474490787f30a221faa590c02b05b60b945908c7299ab15a42b88cd498e72d4c578939f17652fce2b58a82950f2a1c5c14559962a4e7c5f242db80560d6c2ac8bf305b631ca634c569163d0b6e1ad8c690d3615a43f98b230fa2188c93882db29b131a62ce8c69059216d463bc569170d2fce5908b7b162a533c6874b2196422fcc58c4b218b3a2fcc6348b7e8ab32c842b48c670ab22bc2639c5691706535458f4c69841e229a5f9d25d0ff21b943f987d10b3a4aec31186450c1e156ca884b2586d20e52590cc7518e21f2e31187cb24ba0d8c3f98c77069916d631191f324b915666318c6b0d8a19f4311925d0b6a191413494f0805700ac2ac86f905ca081610289450ad227b66398b2117e6349c6ae49458ad22e12102cb171a1a2df45f38c6919f616741028d1091eb007c0a292b48ab300b417281e10cce1562452c20f14111f166338d0f162a2dec5f282c9291915663638bf10d4513be5bf954317d100ae01584ef005a0d6c353861d27e100ae01585590df3078401646558f864dd22acca9d25022a742ac8569153a2e141078b85005a076c4f691cb02624d6a2acc56918e508161078685289e383c16f87610ab21952033c2c90c461b14322402b805a078437c8cd7040a019c016906104361b1c34486a706b619dc2cc81df03a2160c0159385033612941eb856911490816016906104361b1c3448677040a019e016859300cd0816016835b0d4e16640ef81d10b064e14015819b094a0f5c98a87c50ad2298c505952329b500ae40e834f19b248dc1838205005522963e08c708df31be454d483f85920da49b6953f0ae650f237cccd704b71a9c0168689141219dc033858323ea4e14016835b103a096c72e8383069e066c25283d7262a1f243c28f6b14c1096e47a883f1289019e01681d103be418410d832b0d8e0d6c35393f10cee207493985991e76146c049840f0df2126c1c1834f069a066412d8067164a229266bc02d20c22fc60ed832e9717076c7ad494785921b02362c6230d8a156ca6b4945aa664a8a3e0cb1f2a6a083c5c146998d0e1b1c93544ef89de15a42b58cca89df33ec2b88cd6881f13bc27380ee805b00b42078699171634b44a287c12952495c6bc9414928b1a640168b8b128a251c2078d2d0f822fc433982dd05ca2e245fb8681259604bc29194a919cf19ccaa44bf18f8219ec34c802d1716))) (q (ReplayFast.packedGroup 6 0x4640c6532983fa178c11d5323a8ea0b3298dc3c1096e105a98bc03f00fd0d0e1718342a04f12d425f902685df00e401b82eea5fb1e3c38052f380ae087c10c86190b8d4ba60fe82b504714b567cf80572597036496b4b27802600645d04983878a53ea3adc2bd047d1c1e383864b164d1c1e3ad869684430194383822092ff019411047b78f6e260c2a0897ea58f2c5c5948543130d1ede2a78549161d15ee2bd818d25a21eda949c4dd07b633de32192f30b61202e283851e8f9b12cc0db8cf686e31f34405433d8a1614e20f9c33d03e60dc4a0c511581fa12cc94947d58b3a1f1c3ea91150b654aee9c1860ea5731b549c752af80ca31a2763c4951d8d4aa636386a0a53f174c8b84f5f85363d7a371c6850dc64962940c8bb098a14ca93dc61b05a949ae03594e4907b028c04f828b107949a62f38daaa4bb06d45fa5255897a4d2a925c4b12695487605182b501dd480e25b83c10829368621f848b1b411c460208710873f0ea41cf86baa3ff06d40a951a3a3461dfa8f8d0fd05fa458a8efc0f90101477613380a8a0c71bc403f4807a0c6201a8e5c35b069d46c625f81ed2181468e3b593c0905f18bc41751958ada216a8a5d1f10d2d447e03b8075222f19c433183208ca7499417086530db54456a6c820904860a32873c61927ca173284ac4b12129437e05b8dfe9d1f185c747509381ea424a7dbc4491f6d349e30c8d2698171a9c60550cd8d161b1caa94bbb87a22eea1bac2ab06e9431e03692fc9b8304146e04fb38d0e3eca861c5d324de4cf411650c18ba62eb4034501f887a011403f500d8e6a1bc403e80070451402699b93d4a00f0b4416780ee9ff7491440d4ff780c6101a7c4c10f2775398673086969eff0acc91a4ee3aa6e2e0a76ed0531f3205948444e95852a0a4c16782649cef02c49914e6f80b20242360c3670d81387e04f80a50951383e0ae8539177a14da571cad115c537ce0ac8e871afb19cc750412d8cca199c0964d638cce4fba013c35b0142028c06e80df1b02009a05cc0ff0171318e2d283ef0b8d20de41b8c5d0ae2318a002c0f5000935762e785c90b4a101a486c0df24f520b6416854b0a9e209a416c82d0aa2243269ac6710cc60c7a698d4730ada15c464548d98d1e17ca29fc8d90a7d34be23e808a9a534ad409f92489a4f169c10a85c89a4704840d44d19a79e099268bd2d30115344e06c931a9a0b06e493b4c8585d249da5c2cb851909316e01d819526d5242e348951e920f241c0278541121509c61238270906f15a42b58c5a8e5f1d3441b872e9a0709a41ca4c3b87de14142914c2b9a0630ec2b58c2a9a07159c2b78c2899fb140c7374cfb8d1a4c5a673c1bd164607a2671c0a1014648da64bcc97230d335e88a9007218132f67fb9117201209bc861499b9336338a634c0a518d132b6656826904de4032656cffb04d6431a64dc74d0116307439b42d381a6037c1694c97a3461af48d34bb5863a2ed419c4c93855a098241bd21d106e09ac3a14c918096358a640c67103f254a20e0c1c10246058263ac0351c3d31a61e2803a98a711f42d283c50b9926b62a089ac989f0adc1324c1d90764b1a607c60d049d302e01c803524ee4abc0758be7aa16022a5b8c3d108f1236646c854b16e12f1615d823a97833b0ca7d8532977b13442154b9b864a0cc25cbc6851d292e166278365181d2e0e1b3839696f73e248a3843322952d3e1718b4e96e32f045e2854117952d960218e0c907f20fc82c49e18d1e2b4433a47cb8f9627825aec367173d2d5e020807e9597291c52d836514dd28ce5658a3314692cde0e5853a9647036406b838c95f744f486f8269223d2bce182853895c71a4498b4ad185ce2b42239c07701ca11ca56dd25706712b46174803a95970da41b58a48950f013c42549ef857a08ea4f6c9ed138e153c64949ed8a9215044e449e7837e274a4f0cc1d06d62ef2457cd19115e325c681499b8ada15bc666497ba602246e348850b05d219d247ac507007604f429048a38d2249a2449c0b7094d2226984887b8d2219cc18e453f8a7e2f9a41fd08d02ca3e82177c2ef1835206e03181448f970da41b38baa8f83057c752411f823e048433a464781b603ac0f4457983ae4f9a2bbd0cd24a513be1b391e488e701d4071838d06350dee1b391d884b70dec6be4205a8fe525a033c02d03c20814033867b06b62e12033c20500ce2a6c12d82e50056144c2b487c084b715a46384067840a00ac12d80670c8e167419d8b0d163221ec57888890cfa13bc56585790aee494c8f094b7041a53c4165814a80cf0b9401684730a920d6c3e5881b107e019c0ed8994907f31dc40dc51329811f2e2a481db0a1d11ce1ad84730b3a0b943e5806716fe083c8f0864d27251f2e5a994cf18d5096e12d8a090ad2282a12dc25b005615a428993150f921f0c3c287df1ed654ec3118c7484b70814172825b15391f16107924a89df53f458c447398c633f4a88947884ef129c70c84730da90816015802d040a09dc3b384ef0f961f1457d85511a091f2e57f855124ae2622277c02b040a09dc016876709de30343e58c9116ca1544a9747cb997a154492b89f889df13bc3e2c67d0a06528a277c02d0ece314c5b3855124ae267213bc205005609dc2778c69162913be27786478c8e15a459144ef963221ec57884ef15b1) (q (ReplayFast.packedGroup 6 0x3f042978fda9827304c7e64f5b9f8247b4a964d9797163f3267fd33f0835311e0e38c4702c200847ec843508723f5c79e8d971fb9311e7e6817718333cf4602c4391fb12e2e38a817502462e2c7e18fcb036206bc7ed8fcf07463d6c6048f37175b19047ef4b8b83823f0c0d78fcf021a2e2c6f348059fba30142168df71fa2113422a8fd3204e174c1de8bad100930160848c050125201640282fb08fd30160bb8fcc8bbf174c1de84bf083908460f78269042250643b693c08bb3177c2ec49ed888a36ca4eec9dd1f5210dc8ce49dd885e10cc7dc48af915e27b4a0d85510a9627725dcc5490a9e33fa5d3cc0518fe0d946234b85970a2ee41b58c18970b0da41b38ba68a5b149c296926c8f971f2c5c247b78f6e4b1a833c15f261934ce699906709163f5a699c48f09063f52686cd330a8634326b6cd6527be35b2a4ec251291b5234762549b8cf21892a4bc02508554f3e04d93cea927019420648cb81e6232a9efc05f0cf219ec9ef47a98f525224236548f82c60ce29efc3c527bd370e33b83391b85523609b8dc2a90f04dc7974d499aea04dc6a4547fa51e4a341495475892a11daa39c67706623b229cfc05f273d512659f8add041e2fdaa20c5170862271a5aec36916b950ae50e948714cd32f602c808e92ff102c01c897e9267140ca15492386ce32f2472c61711c9247646a8247124523961fe8e1e91bf237c46a846511c92466499891d0ace2462499c56b0ade24caa13c3f7093d4f9604f80a30d621acc14953cf8546431a49ec56b127947a630d91e89dc70b847715395843e0a2a7bbced503d11ebe33c86190f5d3d9e30b88ad07e6387a7a1c8df048e24e27a0c2e519c53cfe7a08f671e7e09a47a14f6784d609b47b44cbd813e028c65e43578ba210721a8c0a301420d5c1a84f419e823d9c1378f769d07185c74153078c2e171a931c3fd27ca3a3a91bd315241e1f24326926283870d6413d82b1246e070c077523d8956129c1eb8461260d468e30c84032479444e2d382151d1d43961fe93a5284e437a703c36723462e0a6ccc3df2629155e6bd85571e4d2a56a1287e8918310dc21e94411e11155e21b8f08826f4e5454a812f0cae197409b88c10aae06047648711889a14e22abc8c1026e04bc32b865d0aae11c429c84210e21155e2ab88c1026e19e432b86770cba51cc29c4b9b81f603e47514557952a05fc2ab813702c619dc6bd8df91d5a010408a80f91735230654a81d702fe2e344608d7a8e231adc08692b50e2123060208a95026e19dca3a81d70aae058c6fc811511823c9c07d8b9b80fe1bac97b93d3029e3b7c17d83a30661230632b865d0a6e14e426893968e23195c32f86771ee20ec4aaf8b9a8aaf04dca3a8a950cae197421685390a6e13440eb817f21ca35ec22093971e4d0f9608a814e845707b411541d78cf219dc3048ec8826f2a540ac88c1152a05d40b98d5f00823b24a3a816303ae512487283e51d8203ec09b93ce87cb2a540ba81731d92357c872944903ae06eca3a86790cb6195c33b93b101da51fc09b80f301f2366474882b32a2e444c27d4137952a05d40b98d5f0082058c388807f002e045c37686f11c0e1e2c95287b503360f9409b85571b32428c3ff547f8cf219dc75c844f0c11439633c867721c9512654a81d702ea05cc6af80411d9251d40b186790cee145c87293cf9d92512476080fb00fe1bac9648ec90cf219dc9e78608a8fb12c420d54499d724ec42279448a79f4f3c75d84b108361744300547583b62a52959c681256551bea598aac85e31944178546d8cf219dc3005467889218225c6c6790cee182254ad467171a15242a7816b28de2a54083809312ae19dc0f0946d06723b246cc8455089a3b044098eba952b19ec54a5473884a1802a37c67728ce05ac6af8339171a15242a7867b03c22a525c6c16b0cee19eca378b8d153951be33b867b28da145c54e546d8cee078419c8ec91d72357c0ef86fea8cf19ec28a8968a8cb30fc901545d892a041426184f6a8b31abc9cd80eea8833bd4032939ea87b0aa414d8eb0a83f07b4a0ac29b04514f9e9648788a7bf125c20653d78886112477a4e1581ee480c2438e14a7a706cc5fa53cf9d92111475c53cb81f6407a730c6811cc14ec623893950cae197494080eea73f19e433d8c2c971b19dc2a18131171911c632b865d037e11c29cdc583263d230632f86b711814e5632b865d2729230667188c0a3ef1a3c192488391064f4421286088b43168431091f6872b0d948e68395048651023eac2c30fa94e4e33d91e8a71f0f44a8550a3841e1c1a188c6750bea49b4188435384b20d4a6abc0231aad0c4615d831104713dfe30c85c895c72b8c01d4b9589aa3dfa5a6c1ad0362428a567cacf169a091c5ca475381f20a640f7804304d20b343a98210a6474c8ca3e538d8a061a440ac8538a66b15d49d340b9877e11b499a83e280a7014c05c538b97ce0f140454e878a063a1a9c2ce9300c6147a9c1c36b05c60d029bac4d52761173e30b85ce9d67125402d8eb2a6e3189c34184fc9f13028c15c8f88a6db07d418b8f1ea00312fc800536981e602029adc2b904c946fe0878598a22344448d485d3237d452e21883bd03e212fc8604a2f957228bc1078a14929b452c3244897929a225c10788b2861b08fc11d830d24d94cf69108e16a66f) (ReplayFast.packedGroup 6 0x13542678fdb1faa420419f825e8e6b15fc09381251b0a360c39a85d91fb91cd631e857e8e5704942bf81231f8606bc04c80c9068e3f1c03785810e0612b439a8363006a18f42e891ad04bd1606014802f02a203c4aa280ef09923f5a2bfc1231f860d1c7e38029005e05447ef857f01e255140778fd7098a131c2618fd31fb63f542b2858084bf097c7e44581a4de54d42c0457f9fbe048c7e181af068e3f1c037809901921cac3928703268e1ee499f81570afe3f4c2ef90771fa210b47378c188aff048c7e181af006e00a401781510a5e3f6c7ec86bd0b0215fc2b28fd71faa36f427284768e5717447ef81231f8606bc1b183471f8e0494064803504be3f249438725824a048c26084bf1fb648fc7e9425f84ca4d3412f4347a9560d1a2bcc33b04c911ae6c18d850d1a19d41bbc5dd1fb90d1e01a82388193032414b8035047203241a38fdf055615e21a3c0c9052e00d4a8a40c9852e3f1c1548fdf0c763f1c1508fc9052e00d413282a91fbe133c7ea84d31fa60f0426a8fdb005253947eb82a11f920a6c7e582a71f9e03240618113006e0084017833b19120d2c1a38fc30aca4204392872b06ee11ac7e887ed1f8a07b436b80431e7a37dc7ee54e585523f7c0a884c929c9554e267950a986f058c8f68fcd061230daaa6c1b717160c247e750c79d863cf42c784b32a8a3f742228fd1203e1bd43d6954b15bd304e03c842d0b1e55140da81b1036e3f047e18fcf0142304c80f86f50f5a431c2658f711f961094aa64c1382c6304aaa6c4cb0c8235347ef47a780d6163c25995450f3a1e9c56f90c72a97120423b452d9b0a360c2968fdb1fb2163c7ef81fd1f9200e4011954b085649a42168fd124761ea625a84d91faa34cc863860d077e1ea2aa5cfdf01b61084aa5808f1e79552e2208cb4aa9318047ee4d1b85ce346ca565533896a12fc25d8fd71fa63f540528776a97712d41559346a8ff01bc7e4809b0dd61e747e693bb9f9e06cc7e081af1f86048c0a88b8b060a452e0ce834d24ed37861568de0a18f551426c8fd51a6612bc2714f1785664eea6c4cfc70ba23f349039239055a099c7e487e522961834621cfd117ab47bc7ea470d8e1a06dc7e794bb1b111c3621b9545097e01c4152809b0f3a1bac3868bd50ba63f1c9468ddf1f892f5604d82a5097e01c4aa28c428e1b01c4aa2870d287e2f52770d28f04763f240f58c0f854a303a194c5d11dc23f1c1578f7505b20b5c1ae947f0c3218041948fcc9dc317442e98ee11fbd07fe4078fc68373092465c41aba03e3f420a8c1511fae06ac25981bf1fb506ae0a88fd72a8a07fc7e381ab002a06ec0dc81bd1e7a3f047e18f171f9e026415382fd2a66431aaa2c0fb0da14ebe7e88dab1fb93d1e0228fd09aef10bc6bb41518da205440de8fce82a35514a9981ff1f8e0bf40d581510e3a09240ff8fc705fa06ac07493af1e8e1cfc07c8fc51f923f2c6f0c2791bc1551e93f8264aa87124427b54a581f21b4600a8f3c83ff06ec00a81fe8af352947e744698bce08ea0ffcfc11e7a54cc0ff43759f923f147e5828b04d228020ffc1bd1f9e06fc7ed81b91f8603a40ff82392a860bec7ef89b309820aac38e86d108d203e41ba41ff837a3f3c0dc8fc301d603a407180dd03fe07f47e48355067e15e44b0554583763f02aa1c0e92a2b545411d553b88323f4259bc1c7166d54de38f943f083554d63dc8796aa6706ec8f6437586ea3f2aa7cc0131f9210742e8928ea97f09e416b46d1823202640d580e90da14d2e17d8238a65303ec9354bd58ba253e2402c1b329e109fe086870884230f0420b40159fba00547e9827f1fbe2f547ec8211097a12c47ed8fd708aa21f2108c1071bea3f444028fc726524d2c10887991f82092423f817305f648649df8fc4802b113400a4bd59f9a38447e54015820e52fa008c1b300da0bf40079347261e4e4400a822e801f003c0088bd4aa5f3f7c25f84bb1fa654b691d8fd4aa530a2c1348a04aa3f3f0418b8fceaa2f07bc1508228a54f4a9c04054d782c23f02374c1b503623f047e186e929ae3cf2a8ac5e31fb9544e7eb951188923f727d6c0591f59541e22685e71de210aaa82c073021203baa78c09b05464d1aa72c29b05423f2cab48fc89df7306c77d54db83663f341858fc0a6530a5c14c829b053e3f247e393291fbd535ea588fcb01fa010c04086eb259253347ef84cf24063f52a66c6411f9552ee1d08fcca96711347ee480f8bce3f72108c8051f8e0a6c08380711bea3f647e883bd1f9a05fc3cd921501263f1401e845503da3f5c25880fd2496203c3c987991f864d443968249044e0bec17e8fcf04220e8c7768fc8900b09fc7ef82bd0bc608ec01194b284ff187c4028fc104fe3f2ca5d94d684ff52ec6fb8fd1097e3f649a58799049209fc7e294db055e5332a6dcfc70552174c0f6822f1f9a0bf41d88d891f9d535e083809308aa53563208fd6900b041c0b988051fae534e22a8092900b3f7c08381bb175a3f2c49f801f100a534607694cda80e53161d88fcc900b01ccaaf8f031f8e20147e454c181f60202a5fc093297705fc7e654b3a42a3f32a58c4351fb152ae1858fcca94f12fc20d538f899a4e3aa52c3071f99528e2238cbca50f026c943541b8f2a3f72a0cc5d3097e4cfc9c884170033006403452c781fa0aa421b9000a04f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13147eb4003802a3cf400185d100de0bec00c8fc1019200dc6c28d8303fe3f1c17e8fcf1f9a033405e81b5035a05247ed8fc309a20e8c094812b1dda3f240f8822925b21bac1a38084819b07fc0668fc684bf0e841c740cd8192033400185d100323f0403782fd1f9e097c7ee80030bca176c03782fb006e0084014802f006a05446c28d8326ae0e4212fc2b1056e3f2c7e494a5250d07fe4078002819b1b4400c91ed017e033400185d100323f04064811303fe4e1a0d5cfcf1e463f220abc0191f8200a401781510355000e01b81570856000ca8941ab917e04447e7955f05fa3f1a001c15700323f04014802f03563f6c00181b31f9e3dc47e5821d8c8235bc7ef4003806e006410e8f3d23da55147e08113270e000c91484b50de23f7c80f8fd113da3f7210ec03702ae17620d5d545006e055c21580191f8206d4259800329663cf2001c03702ae10ac21680191f82032408981ab270e3c1c914800320c506ae00c91ec82af00647e080c9022612b426884cb098a3f6c7ea8fd7036a0274aa28f07002a47b479e406f80323f04064811300de12b426884cb098a3f6c7ea8fd7036a0274aa2930e80df00840d5806f1fae055c9fc8f3c82af055c7e594a5006e06ac21585d1003203248f6821d03ff48a480681fe82af01bc7eb8029005e05440ab81111e2e54ba037c037035610ac2e88019019255147ec80151e7a097c10e91ed08823f2c38e922900de09243788fc700fe001c117425f9fb20064064821d0e3a48a48f6824908821bc41b983551f8d06ae00c825f24521bc400a8f3d03563f1c0378fcb2a223f5c8f68373a94a407c7e892691fb901be01a815102ae0abc03741ab802a3cf412f92290de21c74124842d01920d540d58fcb017e055a0d5c0191fba112422291ed03563f5a191c32301010d568ef8323800e089a12fc0151e7a087600c8fc1022647b40a7415780323f0403680c9022600dc0ab82af05620ab47e38fcf1f9206cc04d8323268e55147eb9511085617449938191a55a32e20abc029005e0544a34406faa663f7c2f6823a80d303240898035261e0bec11e40198192044c01b81231f86026400c815700d23f7c15982bf05720af47e58fcf1f923f1ca52833f00de06447e9852f1fb6554c7ea908109724afa0c8c01900d23f7c15e8fc705723f240f880c900420acc7e58fdd00de048c7e182bf1f9e0cfca52812506aa055c04c8127022600d46c28d8306ea097c0c8872925ce512c3818ae5097a099c7ed821d0a6216ea12fc021003203640348fdf057a3f1c1598fcb05723f2412f8fcd03e2032411483731e7a01bca52815702463f0c04c85790dda50cc25b84b108263f547eb91df23de3d1a2bcc01900d23f7c15982bf024a048c15c83551f863f3c7e4833f0042036415e8fc706ea3f340f880c91fba0dcc79e80ed006e00d49a8878b15ca094c133821d2a1616bc2e18fd51fa20f042328433008a0f8a1b9c17725ad097e00c80691fbe0af47e3806f02463f0c1598fcb294a055c0768099019200dc9c89347096e0dca034c1570032048c7e18099024e04940648d851b06097c7e582af0af201a47ee857f244a3f4a2bfcfc700de12fca1995451fae36247ec40698af21cc400c825f1f960abc7e382ad1f9207c42bf80691fa515fe00c825f1f960abc7e3806f02ae048c7e18099019215e439294332a8a3f5c07680372a2210aa2bcc1231f86006412f8fcb05623f3c1568fc9067e0abc7e381f101da032401b935104a618341b9d50b1fa9097e12f8fc71f9a04940938035061611ac11e425fa94a055c00c80ed02463f0c04c803704be3f6c26083731e7a15e47e9857f0ba21766a59842a8aff15e47e994a501b20a247e294b3031115e6a5285d305123f14320941b1fad0dce0ab806f02463f0c04c80c9268e4cfc9f0824906e63f4c2e9936300d10dce0ab81231f860264064801901da049c09280371b0a360c13f8347885a2bbc7ee427faae249ac2e88045275d097e39294a50da2055c03781231f86026406493470a5e3f4c602941882af006406c81231f860324014802f017a06c40d78fdb1f9e35ac00a82bb1fbe3cf47e3852f1fa630148004019805e00a40a8801901de3cdc0ab8fdf04fe53320abc0191fba049c0928d851b06176431e401982ae00647e481231f86097c7e984d10996134c7ed8fd525ea3f7a12fc25f1fae0d1c7e3815700323f24256806f02463f0c04c80c90af23f7c26a84cf1fb63f540d894b106e515e60f884ad02463f0c06480690ba61ce4943943f03621cac7ed83c1099a3f5212fc15700323f2425680db04be3f3c1a38fc702463f0c064802f098a1c842638fd31fbe3f6c2e981b1250d055e12f8fcf068e3f1c0918fc32a8a16047eb8fdf098a131c2618fd31fb63f542e98565002a3cf407c8fcb1fb210e46c48c9f02ae13a46f3401984be3f3c00c8fcd06122e2a00cc4ad068e3f1c03781231f860264064870327c24d1c9738249267e15e47ef857f0996130c7e98fd70ba60064395c4ad2962105a2bfc1231f86026406484ad068e3f1c037870325ce15e47ef9347267e036c12f8fcf0226008401a8fd504ca0cec8408fdb09a2131c7e98fd70ba60f0471e84171e7a10b46238155011915e6089803509aa133c7ed8fd50af2420212fc1231f860494089803506c615fc39592e70e6a) (q (ReplayFast.packedGroup 6 0x94c1b5863288d35314234446b89ee1b6427d446988d63f7423494d11fa6005479e85811faa16ec7e884331fa63f74a6884690b023f542dd8fd1077a03242bf8fde8b77113caa145819fa611a40648fdf097e01bc1e08579082e1e4c9a882d905aa0ab41338fc903e2303a2bfc4bf218246c40f88fc51bc23f222bcc015183114b617d8d971f8111ae9ff8fc688d33f4c7eb84b1002a3cf421b954529a201bc03594c508d23f2416c8fcd05623f3c9dd8cff29e111a60a893671e05107697494210525104e6c28d8307563f3205cc437298101be0378fc70ba23f74a6280cb1fbe174c7e984131d8602e47eb8fb723f237fc16a40b9a98a453c7ee94c501963f7c0378fc70ba63f4c2e884131d863f5400a8f3d1f9202e47e88dab01da0b6205cc60d09b212ec022843d1a6602e42d78602882710b40378fc71fba53140658fdf0552054403c8449088a3f5c7e8841d1e0611a47e48fdb0136104a234c15100f23c0c7e480151e7a01147eb954500de3f1c25a8469014a03bc29782b123da51fc03f44699fae12d4aa280151e7a05447ea8d330f520efc306858908da1e840f486ef02c6407a20ec4d109963f6c7ea809d082711147e88fd9085a005479e8c130f4d0e46a32808086531884562406f8ba20abc946928f1eea01bc7eb8db105ae0d74149861924be5522037c5d11fba4a3c7e481510c6a3f7c157931d00de3f4c00a8f3d0e1a0ca47ed406f855e097c037438784560dde02192a686eb058c0b04373a4da08ea1abc05925ad0d560478ef1292d0d1e15694be864712c42178c4883ff3f4c7e3829b00e2551425686411fbe133c26a8fd51fb602741e094b1258a000c0a881b51f82005479e92030f3250fc12486f5010a0c8c0b181fe83fb0b0c7ef84cf1faa13547ed94b1078202740389545095a07d40fe8fc51f920a6496286e9061f06d40db951e84bf097c2698fdd061b14b4234425f821a054498e4245887e3f62120c29b294a000c0a886ef272202141aa816323da07fe17d816083730f0c7ee864113da3f7a0c8cfc103663d6a0abc439087e3f4c7e884c51b5504b6021829f294a40040408fc70dd601dc39d8151053e3bcc8008fc9243a3f1a064cfdd1f9a03247e58fd9294a132409681911f921bac0ab8fc7057a516a0c8c0151e7a13240018d851b060644042808123da00f402280430e2a3f447e2830f060a113c2e18e931ae5064621f84391fa23f4c2f08daa82af000c96c91ad0e7e174417d87151f820bf40a9cd4d1f9d04b600a8f3d021e13240a880a305723e243848079009e3f4c8f68085187e480c7ea82450ba247bca9d40cd878627b2064ce111f9901a639d861f02a20aec0648fc90c1a01a47e985e71c5a3f147798fcb047600c429687771fad032625d928f259217442f380cd1fa501a615d83c125921cec25d860d00d23bcc7e2835724e901a625d83c125923f2c1ab82bb0e763b841338db4803349dc7e1401382223c5a007c0030062007c01980a51faa3f7425b8fd30bc21124999400380063f4c00784bd09623f6c8fa8fd6801f00a40178151001e3f6c09681531fbe13540778f3700063f4c0348fc7296200bc01481531fbe003c7ed8b951f96005479e8f5f0ba200647e080c900da04b40098373257a06cc6b78fce82a704b40078fdb02a63f2c00c8fc100d23f1c00980c900063f4c2e9838682a7000c7e980691f8e003c7ed812d005200bc00a88bb1e7a4b1c7eb412d80d23f1c0018fd300323f040648153025a3f7c2e980111f9e0ac415b8fcb1f9219048d68fd70e7250fc93785df1885054e07680691f8e003c7ed80031fa600647e08113017a5514a528fd71f96055c15982ad02a63f7c7e4871d0ba606e2096c0691f8e00647e080c902260afc15c8fcf1f9206cc17e8d8c80d301a40968fc3025604a4235406983220abc7e594a500323f0415d8fcf03660ad47e4809b00d106460968fc3025600dc0108029005e00d46c28d83047208ec1bb89e0802700a4017815101e2551407784c71fad003e01a800f1f8e004c15d934b001e3f1c00982bb00323f040da812d1f8603240898191261e026c7e4834b2251064601a81fe8027003c7e380350322004ca528fcb055e07fe0ff85d10475004e7e7825f00063f4c08980191f8206448ff871f287e4c4c0078fc7036a04b47e1812900da032401a930f29e2004c7e4841d056a1744750824084bf000c7e9811300323f040c891ff0e3e50fc989800f1f8e06d403680c904be4c3ca7894f884bf04b47e1812b1b0a360ca528fcb055e0c342e881fe8323003c7e382fb0032000c2b9812d1f8604ac01a93db0479003e00c8fc1001e0bf412f8fce801f0d1c7e580031fa60dd47ef85d3032200647e081b50192044c0ff800f261d097e1a38fcb00063f4c1ba8fdf0ba606440a882fb04be3f320c8c0191f82044c15682b11f923f3c17e819123fd0e1e0088fcf1f9a0e84a034375868e3f2c00c8fc1036a04b47e180c902260544159858106e64c3c17d82fd1f9e0e940ca838686e700dc1b943478da2529400c8fc1036a000c7e980c9006e0cf42e98fdf068e0dce04e95531fa90d1e00c8fc1019206d408991ed1e0d0cf67198b27083904b600c8183025a000c19e41ff80063f4c00c8fc1022600a4017815101e255140778fd7098e130c7ed88011fa903361e0841c80df) (ReplayFast.packedGroup 6 0x247e580031e6e000c3208dfd1fbd003e0fa8efa80130434001c0091fa6004400184d104923f6a001c0031fae00247e98079002a3cf403780691f8e52940a880191f9e3c8c7e4800f0ba246b496c86eb1fb230dc6a9400f80323f3c00880031fae01bc0078fc1036a08747ed400f80323f3c0018fd7001e00247e980691f8e01bca5280151e7a14bc7ec8fdb186e11042c790c704823f543d584e3037247f200cc011001206447e9401180223f2405180031fae00247e9807900de054400c80ef05722eb200cc06f00123f4c0018fd709a62eb2008c0031fae003c0048fd300de01a47e3829b002a3cf4a52806b01364a1c9a385d10dde001c7e883c300224cc45d64011802a3cf403780691f8e10b41204007808a10f4a604003819200247e984c500f2005479e806f00d23f1ca528151000e07fc7918fc9000617448fc8fd1008a00443d086ef272201f40fe873e802304b40048fd3098a000c2e8842b077600447ea8fdf02a201e400381ff1e463f24306800f1d7a11b2001c0111faa3f7c0048fd3098a054403c812d000e07fc7918fc90c1a01a47e381f1001e01bc14d8003235a1cc49a8948904a60cec27b848108de061c00c400780223f5404e80091fa61314007807900de01a47e3829b294a05440ab9287000e06aa0abc06f00d23f1c14d94a500223f5404e80151e7a003c0048fd3098a09fc7ee85d102ae3f62003c00f00de01a47e3829b002a3cf4a52806b000605445d08afd000e0bec17e92f106ea3f020ffcfcf032306cc0db9026825b0024a888fd2802300247e9819100123f4c2e8842500d205440048fd300f24bb403782c31fbe04b41608fcf07960294262800f1f8e0a6ca5280031b0a360c91780111f8214ac93f803b007a3f740968fcf00123f4c007806f294a01a47e3829b00223f042978fdb0d7a06dc29583cb098a005479e806b1b0a360c57781ff10ea4bc20ffc00302a2058c0b083051f9904b60048fd3098a01e400a8f3d00de01a47e381511e463f247ee84491d8617442dd91ad1fa24b6402286eb048a477a007c12d001e3f5a0c8d5111d8504b60ff8fdb00de01a47e3829b294a005479e812d03223f3c0048fd300f212d42578fdf1faa02946b5400faa5e07fc7ed806f00d23f1c14d94a5002a3cf409681911f9e00247e98079001e35aa0ffc06f00d23f1c14d94a5002a3cf409681911f9e00247e9807902a212cc26084b91fae3f7c7ea82bf25d904b60048fd30a5e3f6c25984c1025a3f5a0fec2fb000605440b1814929ad054e26185ba8013005479e8c0500123f5c03780691f8e0a6c00a8f3d294a4004096c0c91fbd0026208806f00d23f1c14d80151e7a52940a892c703fe10dc2588fdf0dbe17440048fc901460ae407780751f82054c408812c82a706cc0fe8fce801301a47e380151e7a01bc14d84b1294a10dc36f85d1258e3f7c20881ff0012054a0fec1b51ade3f6a096c06b257900260348fc703e2026c25880151e7a10dc037829b294a01ac95e84b1002a3cf421b806f00d23f1c14d812d044e1ce496c86eb23be00246e8412d836614b2034c06f00d20af47ef94d500d201bc096842d057a3f7ca5280151e7a3f74224844f1fa63f4425f83bd008a4e64040412d9fba01a415a8fc9057a3f7c0378d851b0604b47e985e71b7a3b0c1e78fd50c1a07f47b2890b1c363f320fecfc9058607f2096c23317aa01a415a8fc9057a3f7c306823301da01bc00a8f3d04be3f142bc812c84bf07d477f4233802a3cf47e88433046601a415a8fc900de0b0c12f8f652a523f1212fc0151e7a3f44219804500d20af47ef84bf056a3f2404d82bb1f9e0a5c03794a5002a3cf4a6d926a846701a415e8fdf097e0ad4076806f294a005479e85d10466097c7ea85bb1fa201141de84331c25097e7ef8fc90586005479e860d14fa10cc7e88eff03fb3f141458269142501a603b815103fa3f5c9768fd504be01a47e9425f83fa3f5c03b8151098a03bc0198fdd0bce11246de406983fa3f5c03b815100d23f6c263921d01de3f24064841280d3005479e8c05096e02740fe8fd700de529400a8f3d1fba03247ef829f00d24d0c93585d1008649d47e24069802a3cf40018151061e06dc0da8fcf1f8201a40b086eb02c60212124c2491f9907f67ee806f03fa178c5d641fd84be3f4c03782c302a2533411d81fd2639097e2f3830d0bce0544269931c80df3f2c7ee846905063f5c0378fc7055e179c12f4249aa9a06d47e0406f85063f5caa28fcb08d201e403781511f9a11ac7818347095a134426584d31f8a3f6c7ea8fdf03da02749a482a9049215fc5d0446b9f9a0a0c7eb95451f9611a403c806f1fba005479e806b02a23f2404d82a1235a4e44124849308d603bc25684d127c23f6c2bfd54d26563f02235cfc9014a219c2358fd489273f2404d9545002a3cf403582b305623f7c7e793bb297511ae2f084139fbe18344364347868e3f2a141cfcb02a23f7423484c508d63f1c20980791e063f240f8844909f603247ef8fb700de0b5493d826705061cc49a88c0f2a590a0e16a8d852a2e32e47e282fb05063f349f8833088d70abc2f3931c88273f7423484c50892360c6c2846b01923f7c0a880791e063f241528fb7090201bc0f882d70562104c7e7849309363f547e884bb0c1a0efc23687a10f464e44a2587bd1972))) (q (ReplayFast.packedGroup 6 0x526c0fa80730b5215f411d8bc501be03b49c5821f0b7e25ea2d4c1f51eca111c02b821f0b7e18da257c1f500ae254c2d4823901da087c1e284ae8b530f140fa80570afa08ec076821f095f0fcc23c441b80ae508494682af088e3c141d883a5127e35f4386412ba12e38cc8b8406d82f2111c44a842d03ea04ac974942104724b549418f65057a058c036879b22e101b62e8806d0c4a12c42d4841b267e1c7c823904f095e416a38fd3d30f364592312d06d231e471c9e984bf2a6d04ae0bc8447112a10b402b81f505f604ac83691c3235e059c1f2821f0e3e0fa41f9943f240646ec6f08f51202a08ea095c2fb088e10b40fa805700e604ac40a928f04762f144f780df01b203b496b8163043e0fa41f9930108f2044c31291b722a244ac8c484b501fa06cc9e74625829e12c4036871f262650fc901912d22aa462c257c0fd100904ae21685d1095e04ac2d4c71f287e51f2095c57d0bd20bec0bc8057293607d403987412432058c10f83e51bb204ac81e44af8afa17a411b85d105f605e4223842d00ae526c0fa80731e1646cc83281070f36059c10f83e90b8a0fcc3df812b216e36f40d689b30e3e50fc8d484af022a46cc0b38073235218948da84d526ea06fc71185a901ee40b2312c1670c4904ae1f480a1260204ac4f047bf87e60fa40b38f0b0d1e051c0518dbd183a4c044f091a9063e04ac2578d6b216e2d348da86258aca163c3df45a9a8fa44ac8c491a9095e4f3a2bec68f02f2111c02b8f510c4a17bc2be861b0cde16a46f646259caa015c3124e559ea2111c9714e3382ee0c2c96a4d779b6203b46bb4e2d837e16620c8c1910115184634b87f30fa21d6413486109c271f0c3e8931509124c122d0c67f0b41017602e821e849f07c4150824e9be702045c5804100053786267818a9ba317e47a84dbd899e11e21aac44d2a0e179c01c835501b208ea6dac0a31f75365e21b8f5e9b1b43147fc826b21a9183e241860e9b1347448eb93ea990b321490b4d1d9a3a28c26c2d183253e44026c1ca0d0ade281a69bcd110a8634da6bbc11109f51c9651f8a450a8228ea390c7250e4135ce333867300f214e260fcc1f23c935be0e284cd281e49e26a9c0b70c3625026a6d4cb0cde3a3a6a0c5031a81350e34093dc9a83147c9c68e8707862ef269ec5031d264e3409d8d338786147a612cb5d184933fe083818899ef17e49de4ccf86ce326a2c2c58520cd327e7a5816920710e361c68df299370e5c9fd9252990b2ef49dc4c2f80ca170c61744678132159425c846698b703cc94c4c49885a0202623c10b29a5310e1cb877f0f0249943fa8e6686e719c41b94c37a2c244cc3209166983b19c4174950c983304c482c42a7854e0a8c8764ba78cce14e25c2cb85174d304e333865f0cda19ccaa3414189c21374667413b8276050401d49338cf624ca602c35f1ced2f5630b8e7e80cf16bc033402b8b5e00aa002c1af00092eb625b93a084ff0cac13f4ba9896235da129c68d04a51cbe967872e974303cc98b4b8b807e4da2593c4c31d8d2bf626794ee958b059c92e40278066009a4f6c6c724e52776281938492ab0d6c62d48bf86ba3a52449c2a9218521b63538c9a804f007c01348678d4e3072408c2e729590f361e183cd0a451efe3df8bf4901f110c6ac480180c2496a1d3c4c32a850e761ce83a68fdb0ae472847cf8cca3d720d5c1ab13ba10e421a84311f4d06ae0d587cf087e10ec7d747cfa32211047d141ab8356464a3dec6c70b311ee60a1813d0d7d128e30b84eb07e6128a3d5c2c309b219223d4c17111911e9e39a802c8f4716bc30046e98c4e1ba2117c2a9045d1e6630f921e8eef0fe4291475b846a081a3acd1f30d2d1cfe212868d0e77140c29947358c3639920d5c1ab23551cae8df84f70b311ca631783d728a21fcc32987f08e4b188c3138d3c8e4335043108d428e3b1cc49b2824c8e1b1a3429c4703976205822eac17f01250dc62cd936106e2175232ac6230caa4c52374c7590c851b7e31381868db3026c9b746d1821a07a231fc53902362c7a1b9c31f06420aec1b941c98b82180a0b8c5031d26147c0318409006e0f241e283c30a6614e40e4817125ca0584462808b0f61179602583e125fa02aa178c20f0f86499417885b28bbf4ac43e945d986564a5a2ddc2e10f9d0cce36586c7066516062f1875a895b4c34984815d24090906266824087b312b41ec8a888aff018c919840a8af3029c1358cd68a5b00d401c8cc31d06102a1ecd289095a0f6453c44ad9e9a4a22249c6cb263111be31194d888d70d941b58c5888d312e47964413817212c49cc43cf80c24fca1e5c24729b90dd6262853a868f18444aa8340867717d430f83b2861f195c33086d8861b015c04842839cd6172a13fc68b0d49097e2d185f91dd1094e2d484270bdd09268b29121067e42ca122d53d0c8909061e2950a8467029426692308023004480d8ffd04d2403a113c6b10d720ee210ec4eb095507fe1728c8483fb3b740fe903702d63d520fec16902ce3d220dcc29f175106ae4ee843d1f6106469ba8222830f166c67b400f80ee003a0abc6190b9905463328e54825b4e0c9e1824f0c7e0632064c3d708c2437a037c67b0d7501a630d8892803319c4331831c802b125ca6440118022446413690da802309bc13590c88013040c13d92268007) (q (ReplayFast.packedGroup 6 0x4842644c5070a4131a606c8de8988734140d447ab8f564e92610d44d04122f6a60ed27f10652f6e9f680e490670d844194bd7984232c462a8835178d074e0e9828c96b72d6c2b58b5e974f09bc5024b958ab6404a485c6091e5d007600e890a969b00746da45eb803a17aa108c01d042124c600e893095cb007469e4801803a200209dc01d02751ee600e87b8850700741414233803a08ca296c01d0a591afe00e86be9153007445444ad803a12b2568c01d25d92a1e00e92ae8027007400941c3803a070a4f0c01d28b1256600e89e092ab00747354953803a4d5a405c01d1015254600e8f88915700744554911803a401a487c01d2501241e00e8b9491eb00744aa48eb803a31a212dc01d04b5239e00e88f4881f007420748cd803a2b42272c01d09c922f600e8c88917700749b548b9803a3a0a458c01d1d5d228600e9300913700749854873803a3c0a437c01d246921a600e8f2290c700747b8485f803a388a42dc01d1cb9214600e88ba909700746b540ef803a03ba278c01d09e100ee00e803a8a0f00742834847803a474a088d31525460f5c1048110908b1cd4033483984860b0c981483586ca3982419c61b016e0a4a3eac6e50faa1912088d3a521be039408894229063119475f482f8c0e1722414c2c9140920967b595272a01207e12c80b7103e0f1c1e88dfe903f00741ad895500760d2c6914049809209b40f780a928062b923ccc03504b23412332c10d229d0e5e1de83e087170b7c09793dc81cf445432140e38262442200ec01d26fd03563618204803b078400e4079a55219942904073a5b21bac8ef404f89621052014c61927250076014804f003a218c1cb886f0bf6212a00ec01d005301cc01480e301aa3dda039c39710dd00761cb886f150e039c00e838b0cee1a7c42f859b00e620e48f4881e80e7211c03c8073217a1e6449a877f09b21f0c7398456903f2a1c42880e710be21a403c80730c42384c3ef864309b2115c1eb87cf890a3afa073c397009e039c42585fd10dd039e1cb886f150e01e4039845b07e6117406a80e71daa13e23cccf6b108d11ce1b28d0323990e5e00e869300520ce2162c67f0c421d620fec2df1a8503961b080b70c360a5203bc3610c324fc203ac0bd00fd00761cb82c501ca007401488331052127c9d6942707ae20bc418402983b64dfa00ec0e5058a211c00e812f00ee01d44a988331e7615cc41a86c306c60da418d881e803b0b14072801d10e620ca00ecf3b0ae601e403a93b90a1a15b442d81db00f201dc014801d028a20d482890430f3220c42e9921e81cb0b1442380e300ea01cc07288b112b207f409781a503323b8c47384731ae63b42239c07700ea0c6ca308363183e2542072c82501ca038c03b807508e60bec1c787cf23e242223e7c0e501c611cc17d838f00ea01cc0fe8199034a211c03c80772712199c76887cf02d23e4417e8f6c88e7038c03a807303fa06640d2812f108e01e4239889b119a3b8c45c8ed10ce62e9a239d11f0eba11ca412c16300ea01cc42247cf80ea1df4842836911d50e5e1cb807500f21f3c34893888f9f1f3c412807500e607f49bb87cf908e0b141cb807500ee0c6c1b1890f00e61f3c0c0812f1142076c4838c4290e7076c8ca47cf872e01e49c64397809e22f4423807500e61f3c41281fd025e228492892650efe0e5c1b48910908b4ddc0fe47cf809e22f403a8073030204bc162890f0d024dcc45042c580ee01d416287cf223e525423942c5858a2a1a31ec6870d450b164398845108e1fbc2fd80e501c60e3c073863d01aa0b64216836900f201dc039913322ce45747c890f3058a0b2c8004ae38d021d622ebc59b0bad26ce31086428f3301e403b879927a125ee031950e92a701cc03a8180927f17f41fb86a10d623b4a307c60f0c8524c633c86a712624d5a485c67b023e147440048158b4e07d42e4480580aa023a3dfd46f144d1d06357859887ab0f54045471f84d23fd2036c05700da18de083808e8c4b123c025842f077a0c8c9f383e28bd3025c04e8fee899b13345b841ff83fe452a0aad537270d04ae1ac834c80db07d40aa8f6500ae08ec06c80df178a04ac0a3806d293601cc2f58bdb0bd117ae3488539277219ac33982108b53188c67844af8136025c04e900a88370ef42be421192162b8a0aac1f500ae4b6c257412b80da07d409582110b52106c0fa805700e63d9411d8155043e037c73592f28b5308442d48f6503ea2f1403685e98f3634d497945a9842212ba2bec071097e4d02108c2111eca04ac0ac821103ea27bc40a84550f36421c83f86412115084602b8210895f01b40fa841b80ae087c2d192f2842307d496d412b80ae4b5c06c927500da07d409585e30bd24bca095c21106aa04aa108d2d500ae4b5c06c927503ea374410f412b80ae4b5c06c927500da07d42f592f280db114c0364127942a0b24536406d912a01b4093909d112a38cc8bd412780ae07d410f857d057a3e7c0fa89ef0bd2015ca4d8073024e028ca16897a824f07d42be89ef0ba2106c257842d088e05e4036812b0962049c04f85a920764264841907d1fc6084407e804704d62f5c3c945a980ae034c96b82bd02b23e7a093c3e90afa0af47cf81f513de17a4257806d00ae526c03993010b524db4093808b13c116a698089ef0bd237ec48d457d80ae) (ReplayFast.packedGroup 6 0x127ca5089bc85ff1a0429a854907f21a5417f8b53182a31ac9ee869706d6059c37342ff87f214d42a8868105fe1a5c34087f123aa509c1b28edb18b10bfe1fc86950d021a5c27f87f123aa0bfa34ac2df13650fe629a854914c214d42a883610d02297450e82df284e1a5c27f849f07f231fa27fc6970fe6167490787eb07ae13fa29ac535148614d434a897288e75134509847314b11a5629a8a2d0d021a543f992650a6a2f7467f8a9a8a6b1eac29a8a3513fe0b242da8a468f5714d43d58a3b0ad228f23d5c7ab0a6a28e429a8d889473439451c47ab8a6a1a6c3fc86e50fe61f0c520859d114e4c5410483d70f5628e46c4c56b147931ee2d189328a6b14d463d8d8912ed3afe2e193a48a6b31ec6c485350d021a543f99265153e2f745184c7b8a6a1a0434a87f324ca31ea532ca650ada298275ec0e50cca20ca6dac5f91b6914d629a8d8919fe28c229ac6810d2a1fcc93285348abb15743f945358a6a2872757c60722f93a86149940505293a3e9318e8f1d2b050c09e895498f729844b18bdd143923fe9d288eb00d10fe647f87f123aa1fcc3e88d7307ce0fe463d88bd24811eae3d580e498cb15b4a2447cd8f9a190a5dcccc90ade3402578c02d17722caa1e5caf118ca0f2c60a4b478c6a45fa4d9c2e3168d1216982848513652f86664856b19f12cee59d8be121462b62743c2091d070f5c30a44ff89fe147a73fc5071cef09649aa48398b4220e4162490f81da243a6d0c0f31b412d7e2d18b5e91e3199c478452d806214b2460c42d118122e635688b89ce717e4a7641218a3a0482650c1090ba91ab62d28ca08bd302642f4414d8d5a1aac14a814d0525254e3538952977700dc5dd47a98d121ea20e1c09f0385243e070890e9b43012c6d0457b836215ea209c437082515e616185788a5b008c2964e6b81f24c8a151c10f276107ce15181f291574d7445546159066185486f4e6789ba473a628cc510a9215144da4c51937215446284e5da9724c5472ad4b5295138ce8ce91490c82469a3ead2530faa1fe2711c675183614747fb4e138a8a15444f245118b3a483c28886da82cb05948504e0f884e17d268fcd070ad2347a120c08b2476090429e4dff97c215b45fb4d43806e109c6a14dfb8592504a6f6c36724e12e16a0b949085ff2e1417f4d898c4636226f4cd0f187231ac8b48b18944328842b58a249bc315c45454dd184b2081a4d2c9a50a82153c4d04d3d967e150459d42bda9da34f415e88029a77188c69d4dbd987e4c6a6dac4251a4e168ca7b8d3c99eb42140b48f90998b0fc42554c45832a00ea600c6810cfe30025efd483198a15ac67a49a5934a15245ef4bf988ee47bc22d4be397f215045f14bb9a2d231124efcbb913bd35ce92b8d6a96172c2c2b78b2a9ad71a3421285030c7e3a4a5fdcbfb0ada2f926a1c509163d2fa65ff854117d134f634692ea9a6b15ac2b78d149a630d8430c80e5052a02cc6ae40e78d26039a57cc12f0a412bd657a856b15f101be30d806e99ff069c8384cb38b463252658c369150132be1b48eda99531cbc9c54ca787de239a652c5710ad62c32650c3ed260d315e9478c56993b04f40a182829937142c5eb4c2587de309264ac3fd260d32162b68a7699031b2c8f34c7d8b7e117a090c1211035315e11d82af0519315606c80ed09f130962d1840315ad3046281858495ff2bfc0454bdb82ba0c925ebc6911c1d2f2e46687b0863f19c418f4b958ce22e5218fc663063d2e5664085c8902b33fc0c0431f8642205418f4b5f8b4a321240ac815178927c6927811e93bf27c42a089de96a30f9c4734b398a06127c74991f91ef52c962b4857115092bfe0cb872e95c74e1401d405580aa148a56bc67b0a0e2562478c673062a14f2477c95711b30d84149413b8a0a141c09d83ff0a491be633787b90a411b0e146805d052118ae4ee8409093d11ae337852b11b10db69e68ee728250bfe63e8edb18fd044628488a881cf044407386f9023104465408b250ff21b943f987d10f860bfc07381e1022214341b68ca90ace32821b6c67d0c4653f490792a30c860b6c0288b94822334c40888ca90ada3252180c62321610bfe54080e7164a2f1c3f891d50ff21b94657862329fe190c2c681e1194d039e235830105fe1a041a188f111de2d44315836f06da315ca6792530ff21b9431194fd01ce2b8a315d2530fe2475476d8c5688d70bfc23583008abb499429ad49f1d2511ae62a834386d2326a180c2ff1966316459287fb0f0a2d9c85192b315fe08245ed8c8f0ad6329217fcbc7179a2f0c59c92530e0e533c3fc856b04122b5c3728bbf01ca4bec3118bc8854349445a8412d8a7614d42138ec281c71524071411994fe0a845258343146e2a041b582e30d022c9495586c30fe61fc4315876b23aa1d8c9c193c306020bfc0d8811903e204b21a1c1e1193a159c65342a186ca2f5c59287f30fe21dac8ea8763179611ac34082e306860d0418082ff054206b408c81f1182204b636183430d023b6c2ae8b5f299e04b2608ce6118b12f2e1b28b9f1cc230425d7c24708dd2d861048cb096bb1f945b047d58c461f52592c69724a61a045e64af79932314457b82c9164911ae5e68bcb19362eba1b2c365175e0d942358c1086cb30941b28b5d1799348e93f82629a0719ec8f347298b3619fc3944cb187ae)))) (q (q (ReplayFast.packedGroup 6 0x25fe2e1897e930342ec7ff826d21d925f689b913508663e024bcc4ab29010afe15f93b492033de47d5860d1f49229e4538f97086a3e52453c43922d920e61fe84f2906b042c04947eb951e119455446f98df245aa3d5c0ed26f10c469ba83108efb027c05284a48ecf043c27c47258e422d1a37ccf99086645ba34ac5031d261a2424f84450c7d18b61648a068b2325545e5458b9a6a334c2b38cdc8abb26042b5897c8a7f15444fb45018f861f4498a951b05b511ce77c86bf12b10e560728833055a551a1c5c6f90eb908760729303274a01a40fb80a300ca0f1454388f5280104ee280838b0276087492b8bfa858b13ac9fa413b843a076c2ae839507160874349813b24ae14fc23993a917c620e416282c9027f2b642b68adc82770e2c1ca855d170a0e2c34d87f324ca087409d813f005a498c104858b0ace2cfc9e68ba48b172cf49e68ba28abb0e2c10e855d0b16495c6ff8d3d16763194383458b8aba0e2c10e92571bfe2cec2ce8c65114d15761ca838b043a1a4c2ae92570e49157692b869b0fe61f443e18dff0b3a229c743931488e72edc2a08bb2871714041c543f999aa2f821c5c55d07160fe451686810d2e1fcc93287fb0f0a1dac2398a6a8abb0fe4016450f977215c428745118146027c48043f987161a041fc86970fe61fec93287850a22308451645118a020e2c288821d24ae143c6644511843a495c1c5856f0ae23402287c56d19bd0fe610e81db0716087492b8c670ada31e21c5c5010a1e0e2ca6385910aba1a0434b87f123aa1fcc3b583f92a1215b4578438b843a495c340855d0d2e1fc48ea858b0716542468f851105be2d3a1c5c55d0b22143c2c5856900ce0e2c58e458b843a15742c8850f24ae1a0434b87f123aa1fcc3b5858b00ce54246f4458b87162c421fcc02d0d021a5c3f9876b07f2162c6f445918aba143c2c894c70d021a5c3fd87850fe6499461087f123aa18b4a848b7e8c5b542463b45918a1e157434086970ff61e143f99265184216443f891d52a122e4a2e7c0a3013e0a4a2c8c6970fe61f443e185348abb08740ed821d24ae299229ac59d241e3a1c951450f872a14060ed821c89ff136495d43f9961e45a42804395843a495c660438b8d022d0434b4365a05637dc14a43438c0e349a09dc8e5222604eca6542ff8c2e4edc2e742a186d649c210ec535043a0a844d485510a922f245f2849f1ad6509c1eb8c070c5e300a150c21d054227041a189f8854314d42a4821d0542319c1a18d0e8543087434085030a420e2c516421d843a0bfc15089a10ad2268a150c21d05fe0a84a63899f0ad6268a150c21d05fe269c2818e930a3e0a844c542ff8a6a152417f821d14750bfe29a821d0aa20bfca1394c7177e15ac5e142ff8a6a08742a88e93025e127c1eb82ff178e35e45e9856b17d90bfe90792370cfa2d12150c12f07ae48da10ec21d05421a0429a82ff0d2e1fcc3f8926523aa0d9428a856924a2265217fc21d0542143c4dc421d8a6a15242a882a105fe1a0434b87fb0f0a2bdc1ca853505fe0a842a4854f106a14041fc86810d2e1fc43b187f324ca14d42a484ff0c2e0fcc27584a3043a48ec4ab845689ff1574102925102ce2e5a1fcc53505fe0a842a48395106a0fe42c885350a9220d434086970ff61e143f887630fe6499427f806725fe341a27fc54909fd16465ef90a30abb2da42b58b768a0300b461a43f996222ba40338ca516010e5629a854914c20a861ca82a105fe1a0429a83f90aba1a5c3f987f924ca1b9428094c71d2604bc92889791322399c4c745019d3a1d9c0979251132a15ac4c843f98d020fe44c6439585421a0434b87f30f8649942818e930a3e04bc1eb92510b210a8634085350aa20e5415086970fe61fc493291d51d2604bc92894270a010a861ca85350aa21a047499427025e1a5c3f9926505410e5634083950d2e1fc48ea87f324ca1f0c29a8551093e3a4c1eb812f262a49445b18b931ad64fac3168b90872b1a0434b87f324ca1f0c24f8e9307ae04bc98a925116a90d9665789e485ff1a0417f86970fe247541b286950a6a0bfc1b283950d021a5c3f9926524a21fec3c28c210a2a27442b589da8dcf264c2a08996872b1a0434b87fb0f0a1fc43b191d50fe61dac93287c3072a1a56657899c872b0d8416f944d24a23084104812f256a148429283d7262a1a5430c8403072a1b9c4d5856b135d1b9e28386731cfe096411293f702551a564eb856b13d1157634086970fe61f0c2ae89970a96140c4c7851f07ee0f5c2c8d3151331157634083f98aba1a5a1b2c53505fe1a0434b87f106ca15248ea83f90d021a5c3fd87850fe21d8c3f9926524a230840b38b97040913fe5a4854924a2059c5cb877d18710fe66578b7e86cb14d42a8868105fe1a5c3f891d50fe649941fc84ff284e0d9473044ff8aa2009c27f8e93025e4944280d50916cd13fe1fb8e9d0a3e050c337880b042a055a1fcc6810d2e1fcc93287c307f23a4c24f812f07ae494498a8b930c464aac5a543f98a6a154434086970fe247543f987d124ca1f0c1b080e71d26127c4ee8d6b025e0f5c1f3802724a24c5445e8b9324822e4217fc2ff131a0b7c340853507f226e462889bb1386140492985910fe626fc3f5859d1b6a26f21fcc2ff0d021a5c3fc86e507f243944db89c30c464b74a1389b487f3) (q (ReplayFast.packedGroup 6 0x640ad8310846308c462b42bd8c320b941fd88a112aa08c46e840b380221a4c54a80b3057a0cec30c8361063e157c4e794b705860a342d089be8677076c1b940b381662a54008869306761864a05861906c2491418f881b1626310a19dc3cb0ae215a441b820519aa37b461440b38676186454a86910d26502c00886190d4e0d6c54a82e50cf2371c0598293052a095ca03433b86b62a54172801103b60cec1b9c55f18a2273ca7386c486771a6c3f987f10ff61f448ea8785106e26fc1028f6b2482329458343278c0e0ce48be41978672065a18fc619162220ba0e3c36118ae1a440cb8019038e313c188d41d05190af64dc85451969004600894270a79097e3378e950a45065e337866906e5059673982bd04be37f496b401180222a54349819706be078418f861928162c3c455840307de059404f827b11ce00d4188431f8022065c34981e1152a19e40168c93063e0764416849f0d223a4c20183ef027a2334473895504c613ba18fc693161d0c6628183ef17ae0c0e20183ef0b21065e0cb835f0606186414a81a31d250c0e0088a9503b20784416849f1d26100c1f7813d0b221aac6298e6f10d90b762e5851e832f004434981e1161d00461af8011152a1a4c0cb83030c320b44455940b197a100c1f78c5302ca027c13d88cd0622057418c82dd18f50c6633c860709ae0eac18f431195b200ec7bf82630c0d059630c940b05a232f4167829302ca181c68c4303832e004454a954f29020ec4a5e954f252a19e41db81dd074a108c8f3955f10f616f428f42dd81160e84318419780220b0c0f0850f0b6a266a0b2c61906ba0a4c05185a302ae1a3c33c91a307de118c466912918a6065c1ce4011952a19e400885a306be059430c828d052a055c96080b32056089c1f788cd29920b7431887b085bb0ed41d1808b0051089e3478cc3080e0f1c1e1943122524d6c2fa4165952a004429e81e10b4619e4349816505ba502c355822706fe0e040ee891901de140c214831906210b7654a80110a7a078401681d91232172a0b2ca95002214f40f0802d0d2613cc34785a3072619e4193869b0fe6499448c85cb28161aac0b2826303ba024c28189331236148c16e8303060a04bc0a185910406109c2b9833b05e62c2c5b381a30ea5172e73785a30cf253244368c2502ca098a29ec1e11981118e353825915ad098e173875a8407044401d8673084e14f20b2c68f1076230c13184631a46080c68d852b23ed004654a869302ca0d7c0088619051a0a5405985ca967744a47bf8d27189e00622e5c0a315ba0fbc46688ab2252181c7bf8d270cc62b646278bda8b1752e463693450b15004659d8693152a05941af86070b961ac4a0585c9063e100c008813d024651c22e5c69302ca0d7c3038a9503c20a0c48c85bd0b952cee3498a9502ca07841af86071232172c2de83b5050516f635583ef080616f45e545cb8b9619bc64e8522850719e42e486690d75059634981650c0e34c20b2c6931d5e0784016835f152a1a4c19384f30c0e470c4c8860722b643ac34892a10506098c898826902ca172c8d2866f0b4a2f048de8483140d05969228ffb1cde0594a38830902be07fa141c023006a330c1414b138c0e502c02f8d5c863f0c7c2e44b1182b22d7a1cec39d07560c72587c1d9115d22ae30c835f0cf21a9c45545a184861682455d39327ca2b741f7840311ce0964146839d11552a5654a89369603468c6534af785922822578ca1d13fa286c6fd8a3095d3113c2cc4add82ae3a548734ad98c32169c4aa80b3117d29ae1fb8a6a952b078409d4a6b8bf253ca532c109052916362c68642948f2a5462d4a438d1a254a51eca910ad62aaa4d9c541136508c6947823103a528e634886750a720c2404542bd8bf20af4a7a44ef8c0e193c26b8e2287971a6c3f891d50ff21b943f987d109de0f2a008c5b9002225524e7ce13193215244e745cb8c0e172a169c40307de1ec42c885b905a6004251acab112ea150c54e4011814600424fdc4e50955004604f801093f3028c04f80d301be446a008c011107927de01880330b5927d642f89c2849f4d4c12749e980b248524f2c3ed05fd276e9108ddc935b153c4d6493793b624da4d8c5491361276e2b389d78ade2a124eac2c914012746275943a9387103c25349c180da2704046499381a602324c8c991132502e602180b893832c8c18e49bf9bc2331a4dec6272a010f2e1e58c6689df26e4a808ae9162613bc58c45018c8613642804465997632342328ca28b5316a467749bb81da50424dcc9b90c4634224dccd0b1a1d137e8e484de936f33d48b146a38d8e1a8a4dac1c118660d3a374c6830dd126ce2a489f4935f188469d49ab9a6e27ea4d4c609135125e6355808b271625e24d4c8af22f9269e53a856714ed266631a89a288572ef421589990a6d268e65a91828d7f1a3435f85f49343131c27b4165a0e605947df499fa4762c7c01b92b88fd71fac561411199f6044401d43118d1a0c4429e47539e7e267c21e8437228a448c3a990e2933f3cfc5bd8f7d0ea636324cec6c5162e151c4c3499981d630c24cbc0370815137e64684df195526561038b4d0be9264e4e284df13912636453898c9323138426e89d49317262c7b6463d8d9218f24c7d0fd02d241ea37ccf930df126368b7934f1f31262e87b843721f5) (ReplayFast.packedGroup 6 0xec10b88b889df18642d382150b9912b681584a488cf189c341857309f9118e1fe8adc88474e6c07743ff893e140c98487f706310fee34586a287bf0f7c6a042118b8e17240328210857b0af439b43f98c02436a1fac2d50c12436a1c6d0cd01c2037c06e85d90d66161c7a0838c87d3159c67940c98caa032495d43df8a06204457243cf8ce60b9c16943cb945a083c50943c792ce0f7c4b44317862e256a1d5c15f037e35f475243a187a611f2169c39705a50e760a1897b0a450e5e0a1877686e708dc67e88e6864f4d7c9d94317841e2572180c62314590b8e9f3839685bb028c04f829085b3188c28042d396a2202a150c05908150966009813a832f02d4933418393662db2058d40f24ed004e0f082d3002602c430d82a10fe609641eb83f107d60ffc45687c3262a0b4c009867b0162186c05b835f181a065c0d481832416371407282092421065e097813d032d096616980130162437c9d284c31af24e5a0cbc03b24ca28b49d593d5041220cc12c8a588163078400982d3005a02c415083d70fe61f0c98a8a2d05e20c04576819715c10af6433874c8163127c009c2d306be02c405b801307520e94969930301ca47a471a81f7079e382a009c35f05a6076495081dd039e02c430d80b703c21a4c2d7833513520af41db82cf083a2444926801313f613941fa806925ae132c318839d23d2180476442bda54216bc98180e51ee60cec0fb803b07ea354a150d2530d361a5c3408316827f0cec40040e3a466206c4a04013a8ee004ca81806881630784016839303b2038c15e80b105b20b74150813e857b1a4c19387b7134a0dcc171954081c700b45168c0d2146261458a80e315d902c615e856d01622c621ced32d0cc2022c26585f4870b1a4c3db90a306e71b9c2a4854f16f10b4e1b982d300310dce00c8209221e0d968f0859d14590cee01c932e864f26b44d88c34832f494c3f887630fe61dac33e836b032e1ca45ae8d66857b0af45c742ed8382058417691ca863f086c00c431797fe2fa42a58d7917990c4627583f10b32147c292938f03461292180d0a316690b7692987f30f864a8c2ce87f90dca1f44564862328f22e6410686e10c850b6692987f30f86533c516859d254619f4311861085a7082438341978d2e483c2ce8196857b428c5954293806e326a131c5ab04c508de2828b0282a3054449f4231a3ea022c211872f03361f6a113d23b084506c60d88466840b1cfc59c41c78146207a0e1c4b11b2d040e08181c28033006451e41978fe61fc41eb86528327188c2c689168033078400c8267072600440cb819324a61fe437287f30fa219f40ad856f155d065e92987f123aa065c66d8ce50c464cd46684197a4a61fe4372819706022ab20cbc56f1a55064e92987f123aa1fe4372867d151a214c4278edb28f253f431187cc82b716740ad920e82cb2074516415b8c46183a065cb6f0ade2e22043c62725b900660f080111caa021c00c40b3a56e4e72058d0a316fd021e6c194cf29c1006650b8abb214628c2008c693152a004400c80870162168c8d1815707de18644fc88cd19ee3dfc63d836106ca2b6c31840b1816600642d1808702ae186467b8011152a19e41b08cc30d1e3a8402f8227080e0a341e180b105b2032c11b85f4816700642d1808702ae186467b8a950d1e004433c86a705ca0d646e3805f0526199414a40878032021c5358011152a006404380b30d260ce40ad94e305aa140c16e80a3013e059466b8f430ad624720b2caf50aa215720adc0110d26006454a808701660ce416a85a30eba127c2e5913d0146027c656883c8167495c043c019010e02cc0b24087802202cc1b9808681ab179c47840b383b63302043c205106e0fe42da82c9194a18b200cc019284e021a00cc15b0d262a5400c80870cf202cc24f882d1d261a4420183ef027a0352059c6930022006404380b31856162c62f836718d9056e92b8086816702cc01640879982006600c94270d262a5400c92570022021c4fc8add07de100c2818e9317ae056a059c02715ba100c1f7834311cd021e3498a950032495c0088691093e304474989dd07de532409e808724ee02cc0ad80310146034c06f80e12666360404684f72712022c1698305114e21320adc3ef0d2219e406ac8cd12aa13ba059c693064d021e35380270b2100660088a950d2602cc043836103b64a8400c86190cf203540ab85a7038d03561f483fb119a056c3488619088a08c419c831d166e507473d828c8033021c0ed80b300221a4c54a86190cf239941b092a101aa055c3378231067200641c185950621035630c86791cca0d841fd82bd006a142c2ca84ac810f00440438837040a26fc33e86270eb247641648367194a2b9a043c0b300222a54349802701aa076c1ad82e50cf21a440c9866f24fa06544aa866f0b0a1a441ad8339032e31341c184f10622160c2978da9010e115a188d3090842216a0c9c69106b617343588339189a0e141c18311263d035605983fb0022009c1ad8a9505ca19e434880d50cde25540ca927c81ab0d6c0ed86a70cf22a5448d881b28e2064c05983e907f61a44008802712a60b943498339189a0d8c1c1834b09e22c1418b80d50d621664188c58310b503562e484450a7615cc06a41c78672071a0adcf7f12aa3dfc33186190cf20ce40cb82311676))) (q (ReplayFast.packedGroup 6 0x3db49e586eb25924bdc5d490f70a5e41ec06b828f21e6429c9e9828281a7041c02790f5021e43ec7b680d321ee01141de841281a714bc4c7404f821e43ec02784b5096209e4881404fa1fa013c13880d31eda03c44c7816b06261c2c82140d384e2199c33980d300b203fc29c83c3117a233494240ff81fe3ffc02c82710cce19cc084810f21f6034c18981250a5e2c7c87b816f2086011c70a90f9078a22f494240f1809e3db406bc2710212036c06b80d910be3ffc5d086eb25ee03c483d828f214e0d240ee93fc81e309c418981251b36078c590404f84e219c433386730212043c87d80db01b2034c7268e4f21e604047ff810710de3db4877829d21fa03c40d781b3214e41ec29790f706822e8437592c9009e480c1dd90f929f604a424080b8868305ac141c199208503c67b6803f012e0424078926a84e309c40808ffe84e3041c7b690fd0316043c87d834121ea0a0c4c7881304e10a0e14180d301b6062c06c886f21de041c7b681091196099c137826b2176394487643418506034c06d818b01b221bc87781071eda04241a088cb04ce09bc13590bb21da01947a285c322010d0614180d301b6062c06c886f020e3db487e810f21f63934727898f02d6410c08d85310a5e14a460d8801017243da141c4810316043c87d848721f2123c4c190f4817343bc85d80b9284a424a0c5c10f21f643fc0c5858f21f9062e87f81011ffe041c0c5828321f1062e0838f6d007e043c87d84b30212320c08790fb01b61204247818b21e90b1699f94a681733db405c90ba85073db401f810f21f612cc08484871905042608790fb21fa110421d84351eda43d487b9101021203348778641220509e688080cd21ed09c629790f684af1fb487641d99bb2375c35d40c98b3a02dc91e84d9019106561b382e10329073612381958c460d041a387710c9606520e3c27125621d2a0cac80d1db5055e0d48243068904e62778d270bfa330a071c2c9291502c64668bb0806f076405b83610c32038c0e68037274a129c30783ed027206a475e8729032a02c4a0080ed280e4c0a09cc0e30c3200dc9d283ed0c1e04e412b403783b200dc0ab803701c6076c7b38d270a02038c01b80b706c2186409c81a9024606547508d5307e6205407181db1ece076405b83610c3205ec0d48ebd0e52118c0ca8d5307e64e5c6bb80ed1a324c0a0abc4631d7900de07181db03b202dc1b08679006e1ab41f685a521be055c2618795038e1c6c13c86cc838f1a9c621817b0c61038e05b83610c3219e414180e3007200dc01283ed11fe437c90083d10d4e19aa071c283016e0d8430c867901c6139c90092d317cd038e05b8619094e0a0c8cb860f073e132c26780ed058a077c04693a503a219e40ec80e30e46170c2df85a1260611d410e940100ee0e3c0e3833912b21f644d1472383b23af2071c0b70c32129c8cb860f073e4e941fe83610e52488c07188330f3206a21cfc6191c310a0e0ec8647073e02dc1b0867905061b343d391e923d6339ca8591b9271600dc335d33b18850a0e0ec8647073e09e43568282873f01a4087873285070764323950a84f307642fe93971d7e3af212bc1d90e523af20ecc0b706c20e7c13c8283042e170c86f93a5098607640ee81cf122203bc9818257016206a4335803707a24cea335c28304f2118e2e18d5287531a9c9e4927885070e7c05b80e508c60d8430c867903b2371433586610cd219b40a68c0b0e4600d440d81a884f30e7c05b83610c32349c356850104f2008445f8283075223d21cfc0a501a603840f0873284f3076433c8619243209e498184d71b8909e60ee80b70d5a078410b8d270c3209e41cf80ed2a161cce03490df07e613ea1cfc67908ea34641cf88f489cb0d9c05b8b830efe49943b593d527b24f020cbc61b09ca065c47f47278c02460a391c6790b9a1aac33a45d5820e175236eccb1146d175e299853b0a161c522c0c3bf091611a446380aa8afb19fc2eb94508af7026c6c34507822e15942bd43d58286141a15fc0190fd5042e012810b0c62009408582bf0d4e0f5436e808a87ab009401b803908c223ac3d2875108621de215fc02502160eec01b803909ae0afca16823d0b02250c78f82390bce1d0ca6185d10f221d341ea80e90ee6026c320937d24f21dd42be872723ea518a15fc6310d4e00dc01c873d0f9a0afc9ad94770e461d0c93c8727067e1c545cf82fd0e651f3633486610f22383c65a410b8d4e40ac04780db02164a144bc47b78d26279400847a38d0e49823c6c61f23b11da63b493d48eef0b7c1b495388ec7140c344842b893e14841f7842b0c7d1d6e3138cb68a7b14f4533401f803e264a3a9c98323de1662397c1071be91ca610b821500751c76197868b0671060e0c189aa825319d49108129150d1b9e038809d096e4d1a370c29b277d1b1624783e3885e1bec3c6933f077a0c8c1f185d10f451a8e35884aa8ccb07b438e94148cc7114c737462d8bee3dfa308c6a7102208d473b460f813e029425345cb8a4e2bba193c32726c116f62758cc48b6b28cc56545a181da52120b3c83f193e05ac0b38f568b1b5154368458b94ba29ec60f8a808abf00844cb455d8c4e20922a7c647272d08ae11580f31e4a1cc202ac08d0dfe01522a5c10725ad151694682908a7b0b24507450f92b60b244b145019a4e) (q (ReplayFast.packedGroup 6 0x3eb409441b1885a013c2488cbd025106be0259043022e00348f790f503174954a8c8d4a82df1284202416d8902121c203805f1ffd048621f90fc8097012c0904055887243f2025c1791eda00fc02590f500aa00340cc90a702da43ec0ff81290246120424381b8825343ec0948f6c82db076c079806b0b1200342c991ef21fe43f487c80490362159487b82971056131442d4129888243f2025c04b01e605e47b6404b809643f2055c4c527c5012e02780ab20f604a40258055001a10fc0918da71b42120487d90f90986164c385869116e211dc299412984a23db2055c055009605b43cb86fd025202ac87b8481091611dc87c416d801a078a094d24b24aa43ec2c990fe82472e840798d9c81734b2497b8415002e4e1a049c4452201015602a89cc811f4be44e54055812643ec05c8f6d21fa04a402a907b011e00340cc90a7051e48a43788ba1024102e6094804f1009023e027843b088243d47b68063011d015609490fd012643ec02780b90876110487a91011eda14740b78054817343f404990fb017243dc094800d0a5e43fc2c7816d139102e609490fd012643ec286800d082210d42818205023607042c790ff245a068c0b6870b0a623db47ff8827035e00fc02490f5024643e40c580b8840b024c87d812920f608149168f6c840b003484a81e3a4520a3c0cc90a6838343f404990fb086a04a4286800d139215540b787b5212a3db2094d10121fa003402785031af204a487b8e59093e1bfc1f38f6d03463ffc02481b988fa43e20d7cba90096123c1714129888a127a078d3cb09060efc9c086ec8127127c049804f01e2130c27c40f181e211447b68093009e203c87b90fd21f20034024812183463ffa078c4f30127013c04990f7098a2f42049d0fd001a127c24e83f109223ffc87c922d1eda012621c83c1096e4e645d0400d809e058c00690fb01e23db487e898f02d606ec821870b0d22012404981e924be22bc281890f272d024e727800d21f603c47b6898f21fa05ac821870b0d2201240b1811b034a393490080d30332164c87f8597214e024c7ff803f01e648cc40d90f50b0243e4442943a81a7165c2c9849f0a06126c487872a809303c47b690fd02d6410c0cc804921de03c47b6898f0376003487d812109d2013c069886921da0a642c990ff0b1243f40b5904301263ffc079806b02c6429c0d890f917762742069c00d21f604842c990ff09d6162402490ef01e23db44c790fd02d6410c38580931ffe03cc03590f311120a740694121809e058c00690fb01263ffc0788f6d131e06ec87e816b20860124877870b0d22046c0f481990726429c09090f310f6001448790ed0ece25446bc91031e5606e485d412181e23db487e816b2086013c0b1898f0376066485381e90e16046c0498fff007e03cc00690fb06fe2b4487c91f521fe08142c0881b21e901260788f6d131e06ec00690fb009e012427584e910e6363c00690fb0b2643fc2c480f11eda263c87e816b20861c2c0498fff01e601ac8798889054e034e0698477214e06c487c404981e23db44c790fd02d6410c3858691023606ec0498fff01e6003487d8163009e379c0cc90f310f6429c48788730ece43b46bc80491e5642ea078c00d21f6078c054c4552201024e3678092801b00340b18957001a024e07881a320850036049800d131e3db2049c09321ea058c0278356801b06ec04990f502c6013c00681611862008482180a921fa05ac7b68447011902a67ff81bb02c600340908161005e04a407b90f700e206ec0b18c312086011c0e090a702c2044c01a827921e606bc6e690ed055a0bb405442798376058401783a51376218a006c00d220109c615984cf0e11003604990f5001a410c0b1804f0dfe03c60788f6c84af1204202400d8242024c87a8fff02c6013c88086ff03fe062c05080a3014a429c87690f91eda00fc07b84d91e66003437d9103267e033487b898b240507fe7b6803f09b20f141e190f921ee262c70a418b80c6363c0584121812643d47ff8163009e0d5c7b6803f21fa11040b5904302460484880412397760f0c87c8e1521ed04860278163012643d41ab8f6d21fa05ac821898f0e161a440d2811b08823ffc01f80f70246111487b8e1521f2048405cc0a521ee39347278533100202e424089828247018c7ff8f6d007e048c2048481015609c437d413f91c204fa091d0ef1ffe170c2e090bb052a2e9a049c163009e048c216843d01263db2091cfff091e0f5c26c818b04ae048c06f8d8f04f2501a091c1291eda01ac24781631b1e07fc1338deb0e021eb456f85890b1a0ebc1db82671bd61bdc87981291c9a393c0e78123054e09f435d4123a1e603dc04b81630f3a06cc0d7907b214e048c0e0870305ca34120ffc1631b1e43cc0948f6d00d603dc04b804f19221bdc16b94bd052e0ab43ce81b3035e41ec853812303fe070213cd0f30142028c0528351214e43b4252833f11a9095e0c58f6d21de3ffc13c848f0df61fa4849864104ce09ac85d8257220509e67b682718dde2e2a0c5cfff031644020f1c16301fd062e0b1804f0126113487e881321ed04a625a84b32206241c87f4109891e179207fc04f012502a604b825d26b6099c88180a9055650e2027c04f031503c60b590fc81af50946f540d3868243f2027c10f21f6013c87a80d3020e) (ReplayFast.packedGroup 6 0x410c00b8f6d0082000400a90f9001a145c078804721f5002e00b8f6d001643d4090800b21ea000400a90f90096410c006804f21fa149428b89c7003612040ed84831ab243ea00dc00d0096002c82190f521fa145c00b801521f2006c87f83bf1eda01041f087890f1e1e1c37a84691742048c853401b801643d400b8f6d0002012c821800d0a5e149c0c090fd0a46145c21f89c680170124005801b21f6005487c80010786005c7b6800d21fa110402a90ff0b1e322c4e4925702d9015600d90fb002e3db487e8441009200041e1801521f2012c006852f0a4e06044e2852102d9012600b8f6d003643ec07d801521f2000488080cd220612ec025904300820034027848121fa110403f86f50f5a190427190ef0b1e43fc0df852f09a20604439808e8017006c024800b1ffd012602580490b12005487c80012202033488184bb2086393472784a11116066c2ca90a70a0e43fa024c01b21f6000488080cd22060f0c00a90f900963a4c830816d185e101400885a88037000402784c509ee393c726804f0002131400a90f92202033488184bb0096410c240849b003641ec29790ff09f616249008507033a429a00dc04f0002006c7ff81b1002e3db4079804b2086010400681b517ea3c9438b401b893a486a00bc0010252000400b844d2201005e025904321ea005487c801721f6120c87e85170876006c2568c868037012c29240178002005c0ed88b6802f000422580fe800343dc0008017003602a409a401ba1ee3db402a804b2086010400a90f921ee0034901943f0dea020a00bc017000243dc21681351315005e0058fff21f6000400d80fb002d006e00a90f921ee480ca1f86f500163ffc000804b208600345ab80178e323db2000d0f7002a43e483d80010092006c38b9489175a480c2168017009e062485d80710ac2429a038c071002a43e404e804b208604541e0804d0da6012c821804d254a4d94006819b02663ffc10580ae80eb0d2c627401b802a43e487b907b00020124901842d078212dc00b804b20860454038809d001a013c1f284f5051e4f4c17d90ff214e43cc0c490bb009a006c23687a10dae07bc71a90ec8037013c050884b002a006a024c04b2086045400a90f9078212dc006804f0f261e5ca44922908da0f9427a828f27a60bec87f90a721e60284425801b9c6a4be200bd07b21ee005487c804b208600347b68041002e006c90140179eda015487b4001a0f6005487c90f7000243d424580171ffd006e3cb943f24521bd403a8bf4802f012c8218115002a43e425b800d0336429c87e81ad0862352c05c870e800341ec00090fb090243dc02780171ffe006c7b68451134214ea00dc01521f2003402490fc802f41ec00090fb002a43e487b84b70096410c0068e4d1c9e066c85381ad002e43bc44a8f6d008203e487e843900fe02e4375401780be0a1c6e040018902012c8218115002a43e487b83c100e20274006804f090e120c7ff90f52516066c85381ad002e03f4877827b050a43f487690bb000207bc00d4017835a012c821811521ee005487c80170e2e4c4c96886e7031a0a5c2b290ff037e217c26a9103053e0a94877827b21d9005e0d6804b208600345fa401582123ffc00a801721ea125c23b4017802e06e485381c121fe012c821811702123ffc87e800d1a961c3c97b8ac50e3241ea00ac1c121fe43f487b804b208606e4853811702123ffc006818b002a43d200bc1c121fe06e485381091ffe43f4230801721f603dc0d790f68383012c0848fff2a42125c29284991c9a393c44585951399005e7b680fb002d06e6084812383363ffa084c4610246042487f91f50015048e91d81228253013ca514123824643d48f7800a824743dc87e8129026a41ec02590430246002c0d8c87d21fd04d687e804b208600340278173011a016487a8525288104a6054800a82472b14915925482133db4079801681ef5174023c4492201005e87e90f90096410c7b68041001a005c87d844100fe1bc43da858f0096410c00685150aa9005e87e8f6d009e130c00b84f90096410c020800d090212542488fff21ea10fc09140178b1243f402590431eda0104006807d0de21ed400b8f1b21e9005e02781532201002e0068017036201940dc8f6d001643bc6b0826703fd002e0dc8129037204d41338f6d002e06c4032804b2086042408b90a70142045483d800b022643ec07b8047001a013c0918ba10902121c37790f9078a23aca7d81f721fe43b425982711b76440c87981b70af506c688081b1002e013c6fa41b1838204d67b6800d02521ffa084c0170096410c023800d02120f140d881b91eda048c5d087ff09021bb413392a5026a14340f181c100ca088420385c308b9078e0259043008e003400b8109036206e40f18f6c83ff09aca1a90ec8383099c053804f0382489c4c041b9802e013ca518017021206e42299100821343f400b90fb0096410c023800d009e43e424381091eda07fc2168cbc83ff005c006804b2086011c87d90fd21f2121c0848f6d009e3854a5190f6821311040914017a1f643d400b843b21f9005e87d90f5001a012c82190fd19221bec38980f70a2e352c00b810883c7552c09141c19eda42ec0068c7321dd06e61e2804f00b202340b986d50a7506c621683c5009e06c40dc83a721f506e626c842d0096))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3f0848482af1a240a8820b0ec60ffc3138190810f25dc1108203010e25bc4b9859d2622055c4b3856f03724a4c4b689710d32014a0abc203045e1b1c4b9867712ba021c4b7884512c2055c054895a845f25b42b3896a840725d4043896f040625c4a35862f017e0f5c117851f12d614142b58d5312cd08be4ba808712de51443f987d10f8651ac05f862f0cfe0f1c29a8972840725d44ae808712de25cc12c859d0e0e082405f89770cfa494c90787f30fe20f5c3e882030c2a0f1a101c95d102e19ec329851f0a4a258430883d4810f080c40b8221284e140ca63849f13ba014c4b3897707de137404389750d123b542fb85b912e224c431386830dd2258427e836b0ae60ffc4af4087893e0fbc4bb94c712ce2774a13809100a63a4c40b80110b8616fc92984d70ff20074372868d010e25c2110c9690ad225aa101c2031399082e2818117040b054424f81470ec5080e4b694c70ade259a0ffc209025e498c00841e39a9a00420dcc9730c42127c1eb883112d506c60de83aa835f0cac1c641ad8b4618b20c6c68d0405059e02b89c0829316ac4ca414787ee0c6209ace1f13f50346216899c812701944bf4053831a2974049805306c604d43448677109a2a041b38a4b0d4e0d6c1728a75069a06bc24f85030a42050c60d927f11cd024e029818d0dba2972029c1b900a6024c4b24053826a287c426805301a229cc281852124be04bc52e953905c2292c1c5858a80a7014c54081ad037229dc50f8a3705be04d434485030a6e051c0d886e281a306e46424053943e28dc0298a73026215cc50f8a81100e4962029c053143e28dc16f8163026a1a2424f85030a4204bc31f953907862ef452e83a30c79014e0b1952b03c628dc0b181b9026a1a244db8167065e073c0298503027a2c7c268858680a7059c0d1819914e6014c8468fa1216a408c0a48b8b0dd603442b4933683c7058c0dc81350d12287c294852f0c7e14845398053183106e60dc81e114b906e60dc81db12c906e60dc835b14962a0450f81a503c506e65408a1f0372292c0ff812f1dc507fe0dc8a4b1502287c0f1ce9314e607060988ee283730e4c09a906102c60cbc540952b0382078c182834f14ea06640dc41e3943e059c09781991dc6442c52541c1872604d48308163065e287c5408309038204bc0f181ff1dc6292a0ffc84d0706216a0f1c58306ea1ef20e0ca7503733a4c0d7410b821634ba0dac6a907bd06c62ba8a74826b04d4538856b14e906360f089a6826b063401b8135140906be2b48a72826b269c09a8a1f14fe428c53c8a810cf2185c2498a4b143e4fa42bb812f0412498c0d6ca730ad229d209aca81026a00dc0c6413594fe04d4a3c8a7c831b29e45408a7f24a61fcc3fc86e5143e533c502861b05b229f20c5d3d5041204bc03f418986b6338c6228cd880e7010c03986e08303086c86d4177971e059692987f30f8605944e6416d8a060b4a0abcbaf041e177a0aac2c914dd053e8c18d85274504d64148a5c8267005c194412981e63c3c6f94123930e2b4c0988b1682430bbca2341178cf617dc3d185a30d42491c35486c908060fbc4ac832e801b17f400641158caa28b2084c35d04121f5430d801880970bec8bd8f9b22fa408489080010882012a07fc679285d03de50c89ff041e2902078cd1d157503265178e28817f0c5c4b740bd945e438205cc6bb0cbe0d32057c23715c502a6311861b0191022664a83fd11ca097a03fc361016e055c419405581f23bcc0218c2280a729dc2a18a72809b0b5410d8055009a00ac03f90a30152432c19c82d5043600ac03f8055009a428c05483f507f2014c044921080a7428c05480530b3e4784044c67d1461014e0b190cb06620bec86d8e271c4a0d9432585b30f861f7c32286490c3e014c7b4844d011205dc4218d1b0bd502a61648a1c80ff0154026802b0e0e27f2015c055009a02a43f987c300560f5c057402ba85601fc1648055009a02a43f987c30056127c504402b815e27f428c8513259a00ac50040afa62a0f2a054d2531a39024e92b89cc80ff015403f804c811f017c616407f9a3a51e41e540538ba212d407d8e092796434437585e725b208bc85c404d80aa086c16a853d011e013430086090ba2014c0b180a906620bec049942902ea05fc81f90751ed20454020842d07ca48a4378807f017a02fc921815508924342049c055011e013430482d50a7a18042e8805328560e6c3bf87810fea494c34b864d0126145492b8a968127499404940a98a7a086c16a90cb28560e6c3bf878124ca1fd492986970c9a02a409780928153086c86581db0f7e150454b8ed92969014e10d8339219650ac4b7839b0efe1e0493287f524a61a5c32680531f0205ac049c2f31725014e2168453188e11348659135227644dc028862506460ef480887931a9e014a026c2d50a7a44fc19882fb0672058c10d90db28560e6c3c1942902ea05fc372904f21063e3c0268115029e48a43788a0f00fa03ec8e7408f8a7a015404793592855023e29e821b00e30b5486b4055843628bc55c8a15024e0b54865833914da013c92b894516f9013e178877f1ed5012e6908b8a8093041c1ab404783c2273200dc1e51399005e31386231579005628888cc801b1a2449f800b9daa2732000c00b0002003404990f4801b43f4005842d0096) (q (ReplayFast.packedGroup 6 0x94202cc08d093e0f9c28183971d2604f400284db0e7e057c074803b046a0162074c9f901a7140c34880e901a602c400287b113ee02340b6820101de0c9429c930d0702108499240ef8cf603a4348808d1af200141d0850301a602c43d889f702da49fc100802902be077430080ff08422444077837f02c103fe6bc801901fd03a60468d790d220d8428186ab0d52173c290851f2992022c09e8c0507020dfc21193ef04a20362069c08d1af2140c26d873f02ba03a4290952101a6041c12840e9811a140c26d815d000a19ec074938508e503a6046850309b6057c39f80e12649023674980b1000a1a44281867b011a1aac3d880e924da04ac2d68c1b093d03a6074812b811a186c0588503000a1aac33d8ef90c5503a6058808d0d2200a430d80e90bfe05c4091c635029d03fe31a8abf1b0a444415f833881d319ec2818691000a02c404686ab0c363754a23851e811b27740748361011a127c1b085cf0162001434885030a724c341e1857309a22ef420480ff044e2f9c701828d056e3d4c0e589f481ff1ee43d840e986c2173c05880050d22140c33d815d093e018c04680d91836102460e803a81b3034c1e292b881a718c4972808a816302c4a138669234600dc30c800506c2140c33d851f07de532404580d301aa28e4184830708524c341138f5305ba216c5808255042a2c1206ac6370c61034e281867b1a82034c048863081a7022c33480d480530014281867b093e00a41fe83ef07ee034c354866911923ecca64808b01ab28e418487fc81a700a4058c619093e00141b085030f6203fc2df85cf028d00a601080050d22140c33d802902b217640d7832b06421aa49368ae48053140c24f80050d2200a4354866911921a8405883eb016e4ae468b40b18d22140c33d81712992111451c40299d26127c2819385000a0084348867b18364cf44fc88e724fe20cc08b80050a0619ec348849f270a3a4c60d802900424cf44fc88e724fe20cca2380b10d621a8422285390f3e04ac09783d7185653849ea875f0f8e3972058c3610cf6140c3488e93267a127c9c28005183600844fc88e724fe4fc42c6828c80530014348867b093e306c3d88e930a064e141b0813d00424184464823924921ac40fd927f040202c414688d9222e0ac40cf815f1b0100564f58d2c800b277417482e705ca19b434883610a0619ec00a806f01b200ec0148e93093e2b945dd83cf025e06640d1922d06060f0c35d87a901a605c429c8533131a0c541898a7901aa1afc9ad890705160014104846505ee2d6a06ac5ff133100a617380d9005203a4572816d0c3219b41b0801500de344c06a87a90671035600a88c9005203a417380d915ca05b4336836100de54943238619024618ec06a85ff22f6460c26f8991196a15448be40d585ce0ba401d842704a6035435f412381d2186417382e5182600a406c8ae50c8e06fc42f886f272903a63368015272500a692f802905ce0ba406c803b0cda0d8400a806f06760064a5740298cda005401440d9802a19b4014866d06c2005403780d91a52497c17280e90c124b041d283b1024503a607080dd05ca140c24f8587261a4c241898305088a048a06cc66d06c2005474992c303c20ba433686910a0619ec09f89f8802b0d8428186b101b2127c365859526120f0c00a40d98d620d8406c88cd05ba0edc69440d98a06148433d86b10cda03646e281cf05ca1a441b0850303460a44aa380ed01d2161c39d40e98a0634ca06cc2e700662b9412486b105d20b94338866d06c219ec138814903460364074815f037e06f4609831b031a15120a4c2e700662b9412486b105ca0d8428183cd047e06c40cd80d983d21b4406c814884e30b9c0198ae50d620b941b0850304e1092617482e706c20ed46948249007509c675081a303360f3411f424985ce00cc0b682e90cda1a4424f83eb060605c211fc9e70f82274a046d33914ca023211cd2490075001688e915f2272407400290ae8293304c1484123814a028c050824911be45d202cc68d084a008c0a48dfd0d7d012602c8049047e4244138835f2a56255c083847f25ae008c78f83b90d46311c225884709b501660bc8123050a08e406f80588247048c142c0230a95048e010806d212209c40bc92e912ae0a2c00c812306be3c7c1dc86cb14690a0e3468d428247414c57d8122847f08f411f8023259501662928059191109c6010833484431b146f5405d83ea01720dcc25b069d058631a82c0816702cca274047a56e4eca01ace6f03710086023925f25220cb43448d430d92234414186a10bee21740e781e102c200d4010850b06e6102c110416182c209c44e642838d9223440f086890d4217dc3d489cc824b1c540928cfa808f0a0c92f9291065a1b2434486a10c061d8c0234283a4be4a4419692ef0d2a011a13dc95718960a5213cd52b0ef109c6344850327dd08be7b98f2a8443147c4e6420b8a0618fa101c6630373193c2924191a79a294a0abd2a31459045e36381170d0e234495485f70f51045e08b8a8515162a440ab81511512166c3138a8d032215cc2ad84ff0f790646193937106e20f5c26c84110a4a05e422b415795162154363849f0ea6055c3d441178ad6215c36386890a06064446881170f510646363849f0ea60f5c749812f0ad62aac42b8a21154a055c5518eab154e) (ReplayFast.packedGroup 6 0xcf208cc09d012e02ac8194103812e027407785e906c201d49f8827d202e07140ef8593169a40bc320903481df01d433b86c723d203a6a90951d0b3101d604e809701361a9c70080751b26040c6d140759c02302c35380b701d201d4132808b01da5202074ce011d96027404d8de51d02092c6b78e8880f3025c04d80791c024f1c746407981b21b1c07480ef027e01e40ed8599023206640d185e9099a260ca7d851f246504660ef86c70b32048429281190259048604e80972516260c00190310a2a04840a8861c80f303bc07486c709d2164c0a481230a4a2ba403c4123827e03bc09685710d72048a0a4c199034652042f4413f81de03a434c813f09d202549f886c70cee026404b809b0b26222c0ce885b1fe23f9c2f482b7055a2bf47f58fe91fe61af444c82c9120504fe9f8835b10ca1b1c33b8099012e026c2cc8e2d03be222c0ce8fe70bd22d343dd8ff31fca174c23b8fec81df210407481db09021b1c33b81490d72185c18880ef027e21140b2413f827e0532077c6b901de22320a4c8410d8e03a40ef84eb1c5a076c4f6869910ca19dc04c809701364fc484f888b033a06940a685bd1fce000c5a681311fe6189c49740e990821b1c07493f11daa052473a8fb30b82219424f814f023315c408c41498d8e025c04d8149090215c43d48929111a24241ed955082931b1c0a487a902c105263638677013605944228149110221fc44881951131059604e80970136223c47e894f129609cc3a3861282c3025c04d891f1226221c48283dd2aa1053e04b809b110e23cc49082730e8e53720a4c14f119e04ae0958ea881d3076c1ad814d029204c4074856911b905261ad80970136058447b888d0292235a0b0c1a51d25053e04b809b1fc21dbc38282731091053604b809b1046206441081499fc21dbc3828272827f04c4074887f11a639d404b809b026209d407488e2825b025c04d88f3110e09cc095c7491ed5048e42086c7111a03bc090c913023315ac4934103a8020ea207fc67700ee47a407f8909125624a44898e4b07b6503207fc09d013615c4482891f1d6e2482077ce75125624a404b809b1c961d1c7da40d983c203640108567127503a63b68fe081cf178c4f740d98042252206ac01f1399032e06590a302ee428c2b38b868197533c0b240b18d26013204fcdcf1b7e19046ed406f8786511a019c4b90a0d007e2818521003e005492b922d0096001401983370276021c1c487cb0e1626da019c01f0a06147c00a922d013e012c002867b006608dc17783ef07861a3408c85ff0fb201a60f084f28067001400f885d0a06147c04f813d0096005433d803310020e5409087af002252ba019c09f002a00cc3d7830f0c5500ce002870b0d1a140c1b08b33073a04f442e803b0a3e0054025806923f604b401940698a060d84599839d027a217401d81dd0a3e005402586d5241a00ce03483431aad007e281851f027a012c1b08b33073a495c00a80050162077401988bb003e30cc1be81e11ac6338a019c5030a3e0f5c92b922d027a00cc11b83ef07862c7c333868d136a06e42ff853b0b06131c03740b186c2009c00f83c3163e199c8e58b371da1027e92b80050a061984353899f011630cc1c487ab0a6e07847a9404ba4ae001428186891d26008431f804b0d4e0e2491d808a8097127c92b8e93000a140c344863f078604f4010836116660e7400a867b00961b1c9248239003e200493f8833024206b4102406f8fb229e40738cbf0eb6137c0c38abe80970d84037801525861ea201cd0871f2e05a48bc402f866a45ea00ac00524ae35ac017800500720054009849f07ee495c3908635066a1c9a00ac04b00290166a2282948097078401cc039005e495c0028337093e35e42868589085a04ec39287210c6a154c3d992c9299245dc9019173088a460a01cc005027600bc6bc94ae802b00bc24f83f71af200142818015019600e42b78c0117ee0b7c57c93dc80732f4c57c81fc805f127c92b80050a0600843448e930c7e111419786a4805300c40178238803f00ec45e8352800b140c00280290096495c00f8d79093e0f9c01c847d0116027c34887e300b214dc190853909a2072c2c381e106710166032869100b1027e032869109b601660ae854b01b1007e92b867b0a061a4400280b10096007c014809f00b1034e35381670c61027e302808d861a135a02cc33b13b5007e00f80398cf61a440258503244202c4a4c821e803f012c92b801f000a00a405880590072385c74940598a065264334867b093e0164a858a3901a90166334869101b6484c3188059060e0c2c12040598c1217ca00fc503084e10a428f8be70a06012ca4c86ab24ae02c41b0840900b2007c30782dd1b9618c202cc50300965264058840917ce48ec02c8f530a06495c34885210a6e05740bc80d880b3140c355858513ea0ac415b93028097495c05880050d22140c33d8059009600c404f89f7029a19d2025c059011a127c1f38503072e3a4c09e80d300521a4433d803b00964a3c93683390d5623bc318404b8a0602341cb849f07ce3a4c09e803b01a635e401480050d2219ec07785372612419c22284210886111c23b80e924fe0ce45da80ff283a040c02540ff83460a2a077c0d300520014348855900b2034c05880290a5e0ce4300812281d31a9c06c808b1646))) (q (ReplayFast.packedGroup 6 0x36fa086c42d0ba200247978d751d4e3c04227804301f23bbc04083bd0dd64b2496c8417097e3cc42f18e63019f07b406740d180a6002433c86b70cee19ec35a843f08723b9474d8405093a120414a8d9f04de291c0b180d0817302e408686790cee519a086cd7b1e5e1094075c6b70d5e1ad402980eb021a018c07bc13703b102e605c805928da3cd476f81b71af638fc02180091d5a0a7407c8f2f02423c248fc80eb0c6a03da090c439097a048207bc0091af63ab471f8edf1e6a3ce407c8043053a06dc260812081bb002407c80f31b2902e635b867b098e02e406e81870b0d02e62638059001203dc028946d1dea35ec7568e3f01f2043c43e859309f210b424080810dda4d943c590931b5a2c9c78c83bf07c21adc35786b51e5e145c0d181d880a302e46b280511aa103de33c867701ee113c2ff40f780b200246bd8ead1c7e03e4021887d10a2164c2168c550102120424e86ed1b5a4d94849405980b2056407b86b70d5e19ec35a815d089235ec797818503b205ec795811b1bf205a4043418582b20574224948682bb05640ae845a83071b0c10d415f82f608ba0aec6770cf218040ac865d23ea514a0accb8d00a635ec0758f2e826b19e433d83c50922103207bc0f700b23ae2086c6790cf6110c616405980ca002433c86b70cf61ad410d833b1c16103424e805881ef002433c86771d22357c0228ec90c121804224842d0ba23aec8ef86eb25921062075c43f1de902e602280431c5d006e09a8018801302e400d865f0012195ca0483a501710026004865d01d6179c38680f702c6006c33d830b02ba04347148f2b2919043607586790cee0824304801b0d6e02e4185810d001203ac2f18ecd02ba057c07b8163046a0abc33b867b0d6a0b5c2e789e1032e006476281830c46343207bc01b01ee056404340f7801203ac2f3865d0e1903ae07b80b8819319e433b821b0191006e07580b90cf6006a075c67901d6086c05c86770cf60cd47148a2f017e004c54b85491d8903ae0c280b905a20b3c42e867b038a03ac4f089cc838b02e442e81cf1221061605c86790cee182407bc3b11d9102e605c81cb01ee168435a86b70a22515433b80090cf2196c32e82b12a0a36c40c2841d1106071460494528173072c2d080090cee0cc475a86790cb61adc32c86af0d6a04ec3e580b925d253bc44140f7a8aa19dc1988679043638a4a1580f71e2a03c41b48eb48397195c32f8677280e0ac41578bb4838b19dc33c804d04ce19ec02986091d923c9c6d68d7b067210f40b18ef504ae291a004c6790cee180400440e18cf219ec1c289de8013002433b86350e423ce2004c6351e72038409986351e7219e400489af1a710026121867b0c6a3ce44dc82c30d6a096409687f30f861f4455e93151b3238e41eb81c508c2002425440e18cf618d479c89b9058619e474580e1039628b469c8d3f299e19f44a68b2f09b215c4675883316c24e920e5c679135e19ec4dc8259025a1fcc3e18d99038a182c12c812d0fe61f0c2d98209262a0f5c3e8861500ce2cc48518ace838b51e467640e18c4215a43138d24814b19ec05180a501be03847458f190c723ce4306892d0ad224e20ddca2f1b6d06e67678791065654aa0d8c2c90d8106b6a748a26833f4acc0ff81fc832b188c0c8c7d31012515c237418d86c2139207ac0f504de0b320c3c1db2541025666b80950e3e404205ec21b017905de0f381d5081e270c1198e9882db132423d4167804a2c2463186ad1ab905960c88a2682c3093c65c41558bfa4aa20a7cc3b11cd053634592a882931a644e6400f8d26003c06c413f8c4633e2096c12d093e0f5c749812f000a1a5c326864b24a604fc0a48b2d0b621f243b0800505e62b520a4c13f025a1a6c92981491af2495c0a690a30a7e29e20a6c95d0aa22d9a0a4d253027e2aac5ba90a30ad633a209fc12d24a6531ca138aab027e15ac647413f825a1a6c92985510ad6495c4ec412da4a604ae5558569153d049e33d922113c61d9429140d38cda034c715404b8096106a091c04b26510486025926a8233012c88a410380960a2207fc04b0da5036634782e5063a0d8c2d1837905aa03642fc913f0be21e3407740d985ca517c35388f908d6014c347837905ca0c741b186a70b46517c47c80ff00220bfc06c852b05aa476c07791371f0210e421b8f6281ff014c347837905aa0b9418e836328be1a9c47c85a30b8614ac8ed80ef226e44d44be842f08621e548ab40ef82aa285a007c053001e1a3c1bc80270c1203bc00882ff080217743db8b8d046a290a007c5e7171a1a3c17286a718ea4a74036800f0df103be3478379024e0b542f19141158e03a63118ac281b30b944518662818b19a49c594430115030e486823a81832324010832e8177275c550409daa46282a04dd2a9139902662708934812f025c136826f1ce1025e710826b1c49025666b857904da432a03cc1bb12a101d621692a6809721ac43a804b013a026c7239252809721c406c8075009600b443a804b01322124095887f1c0e21da025c04b139901d604c809d013601e41b0807527e2025414080ef033642a204ac6770d8e01d48f48095095e1b1c074409581de027404b80750cee1b1c8f48095020616648df81d112a2046405d9003056a13c402580fe8177027404b90250176031406080c31c0a) (q (ReplayFast.packedGroup 6 0x19dc35a80090d6e19e410d86c303d6008c148833b1ee6174402c86eb25b25054000948f00a1016e33c8677085a182446040598cf60204042804102c605146e14055800e1ad400486b70cf2012c10d86c303d60a4433b803b0ba2006400d8d711aaa1904a0a8d7b1afe1ce430485e1287e10b402c40518ba2014472993cb0dd64b2419184251cad014633c867b016e524a003c051286e006c0fb8e0b00ca018401e86790436099c01d80190cee01540038d711a8a35943208deb091e35ec6bf83e30bc235a2003c6b5095619e433d80071b4a3bac1ec842d0251001e2e88641000e3bd47298ef70386178477240078ba2001c37586ed25924d941918deb1b5a36bc2f08d9e80ab00247518d5b1b2a3a5c06b800680a300240258ead0012012c71280191c9207b46ad804300362e6c75186770076174433c8609085a377c37592d9045250f42f08e0d1d35012e33b80190076174400d80090cf21adc35a805100aa35c46aa8641283e35ec6bf87390c12012c2f0943f085a0a5402ccd6926360c8c6b64055807619dc00c80510ba2006c00486790d6e1ad45cd80551cbe19047348e6d0c12012c2f0842d052a395c6ef86eb259238f41918e5b27be394a02ac03b0cee014402185d1003619e4a0f873125b24d9437591df085a016c3048f27030e001c9cf8ef480a3174400c801b1aa2387471b81c30c8238c471f85e11c81012e01d85d10cf219dc304842d0096006400d800900a2356c7128e4917360e1c6ef8a2f0d021bac3ac92d9269101462e8864100a2354470e8e4103861784718405181fa19e433b8a2f01e2476490f829d096606dc0818d550086048a025c019003600246b88e5f1d4638dc5cd8377283d00ee00d86770cf2180479380091d5a190431a8f388033006c00486790d6e19dc35a8225003218049478ead1e4e00ec0258e3f051a28bc5088a0f0c8215f2025c0090cf21adc35a81f5030500ee33c8267043600247568e3f04d23a2a00cc0190036015402c805b0076006400d80510095016e00d86790cee10b4304855680a319e410d85d100a2178c7938f0916ca38fa028c6770cf201341c9821b0ba201443208e410086383478640519e523bf471b829f0086477c37586f325921d5c98d80f51e224f7c6d2404b8cee19e402c803b043600642e8801b00b6178c3048051085a012c77e405b8aae1164029405180a2174433c865b0cae19dc2f78609085a1904786805d1ded016600c801b0bce17b479386411e7100ee00c801b007601566bd85e31afe19046b8403b8032006c01d8efd1e12178c3208f0c807700642e8801b00121adc35a80590bc63c9c2ab805308b200ec14a8e3f27be010c8ef80551e31016600c85d1003619e432d86570cee17bc304842d00b2012c02d8ef7008a0176191943f0dea477a02dc6410031012e0048b9b0cee3ca4775829f097e382402581631d820cd4183830b1dae06cc6f8405980121adc35a803b052a4f7c02c8e371e22010c6de91de80b319047208f1d0086477c02acc3f1c790066004801b0ba2356c75685e71d36178c7588ea30032365402a8e25003600247518d5b1d3610dc02984571d4e4f7c74f83c101b900660048ead1d4603ec02a8e25008610dc33c86b70cee19ec35a80a7052a013451780190902183c02c8097056a05dc4e64059815a0b1437d4055801219e433b803b2936017410d8e97007a3654133822080770194a4d402b8012025c6ca8d8b04d2364200dc6570cba243c06880590cf219dc00d8f2f1c7611240868600803703ac068842d0172016401d805500b6113c028801b005601cc375842d23be020a039c00925924b6406780730149033e70e91ad1c41029674d8e491d2e0ef40674073a83e056420c8e528037016406880b901d600ec02a805b089e014400d802b821e226a00dc2bb089e10b400486b70d6a0a3401586eb024219e433b86b5037a217c517801b009900ae00486b70d6a0a34227842d259201cc0158e79083239f2039c42d1c621064717402ba59210b4004802b1d36106474b402b885a19e433b80f9053209a404086f30eae0b341c9802a80b710b40048ead1c7e116c78480f90086020437592c9263647bc78c4055807603ac068842d01720164004844908863ab471f805101f2020437586ed25b24d94a0f8e6900e63a2c02a818f00b63ce43068f1880e738fc0048ead113604141268dac80b700242248ead17f251d424090931b5900ee068842d00b204d4221805101d6112471f80091d5a03e404086f30eae1bb49b293d70ba201ac05c865b0cbe1adc35786b5014a107c09b81d9030e041402d818502ba3c6473483bf053601cc0f680ff05f6044ca39803b0726096c10382cd04ce20ea0c3ce3f00123ab433c86b70cee1ad414a8dad009a28bc18f8481212506160048ead01f20574734829b00e60beca398393059a03d41338eb31b59057615d82a2826b03ac068842d00b2002435b86af0d6a05747568e3f08b63c2407c8043026e0e440ec8f1900c604d20aec5d128d903ae05c86770cf235ec30080d10cba352426d879f1abd034602c86790cee18246bd8e3f1e5e03ac068415980123a6ca0f8e56824300248ef8e24817302e432b865d23ea14ca06ec043085a174400480830dd64b2496c8417019e12fc72485e31d61020e21680090102020c06e816b0346) (ReplayFast.packedGroup 6 0xbc451840cb8076004c09687f123aa1fe437293a70ae6190c26c803b1d32032a07ac17d0c9d03ae0d5845700a503a60c593cc800300044f840e18002049206ec0010369035e00085ca81ab000410840d1800228e2067c00107a5032600092248177000408840b98002211205bc0010f4d02c60008958815b000499e40a7800247a2052c0011115027e000811e813b00047324099800222c204bc001241102160008dc48107000460d408180021aea03fc0010ce901b64528a9680cb00043488af30ce901860008c8080a3000494e82190c0e07e4454404f80a200845318a25009e495c027805d83b62732027c0810b122734041806d00c2013c040805100fe17dc659856f179d013e02e804f01021624555808500ca2732042c06100ba0214555408180ba2aac028806d00c2020403f8beb0d8e3ecc042c55d17dd0206040808380ca2aaa040c9cd00da014436380610726478a036c05d04ce0e4c04e82f10efe0e6a02ec05d01aa01b203fc06117d901ce2a6805280db017458d8aab0ada2c34749812f1dc600b4575405d9416021c036800100a60144363801f1526151c13c91e900b901b6028806d003e0172036c0b70c3627b4275827680cb069c3bb406180c2282c00f806500da00dc028807715561a2c0aa86c71f6618d40dc813f0c463352036c06500c22c74555806d003e2f7a036c36100a21b1c272802318790196030806501aa0144036800d00a501b658d8393013a0262032c06101aa2c72030c06115460194029800d00a101960398aab00da0d8ca9f8065028232cc4e6406d80e62aac164826707260b54036914280e72aac13380510bfa17dc029806500db00b41b38a5080cb0b24a9f824509c2189c68a406180a243343638aab154601842fb8aa50d06189c4de81b10fbe1f7452887d123aa0d6c17294df24822c9408b8cf880c33b54028caa715560004032806d155200dc0088217042a01441b086190a2204ec09687f123aa1fcc3e8867d1db60d8c03086a705ca490447a8b81154901b65518aa9155619f4028806d027604b43fc86e50fe61f44039807f02b62daa03fc06d145901ce5548aab0cfa01440368065027604b43f987d10f8614d4516406d954e0144554813b025a1fd40328361155619f4036807328f20b2c551806515522aaca3c82c30cfa014409d812d0fe2475476d83630ff21b94a7584d9122e08740db84b304ce1fcc3e88707041a056c2378915029501ce6378c71182e188c172819080db2aa4555867d00a2019409d812d0ff21b943f987d10ed649949e693d5199e08240978c6f18e201fc0ad8c5c80cb014404e8aa9155651e45534061955204b43f99265006e00441048a25279a294202eca850ae22a4a028caa900a22aac02e8a0b299e289202ecaa900a22aac5538059802604b43f987c302124a8a028caa300a207845548aab00b215dc02dc20903c6273202cca2d15522aac92987f123aa1fe43728193154101465518aa91556494c3f891d50ff21b9402c81e1005a014202cc03703c202ea02ac2c306c6136410e405194a6064c620404b89ba014a024c3dd00a500f633792b8807716bc058402b8bfa0532011c0010e69006e12f85a50b4e100c0c440198152019a004ca45158e29b40298009151e13742b88a9d06d254fc00f8a14801329b45638a4506d21a1401b8a6d142a03a44a340018056000435b86af0d6a05e407b80010012008c32b865d0e21002600081730002196c00c80230076113432b86770cf2002435a84550c0217d4036801b0d6e255c2558295009a012418f830b019100ee01580010d6e1abc35a817901ed006e0118019000200242298451003500ae33c86771216006479880091d4e000479784550c823c8200dcf391d5a19047934019800200643cd802b026e006c00c8001001219e435b86770d6a38ec51788ed052900ae011801b0032000432b865d0056113496f8001001219e435b86770d6a255c0bc8295037500ae00081790d6a002435b802b052a006c33c8677037500ae0158957000100ae00c80010d6e1abc35a817d03b1006e00c800102fe041c00486790d6e19dc35a801b004609ec4ab835706720c7c25584551e5d008e00c85d50001006e00d8019000205fc0158741004620d2015c01b003200043cd817f0012195c35b86b50cba03842388533052a0a3426982b910bd008e00086570cba4a6c3a0401b8c3e15cc90f80090d6e1ad400c80010f36041c0df8b4d051a05fc33d801b004623b401540239312152458c401b803600040bc8dd280370064000879b020e06fc5a6857302fe006c30f81370765006e00486b70d6a0a3433d81371d4e38ec742826913122c640988ad48033075c0008ec9089a000408386570cba527429c40078876014a000c0190036002433c86770076174400380011ab639c47248b9b235a4b643758023085a18247564023801219e433d8ddf01020214712803d0082058c7b981451b7d000633b80070076174400c801b001219e435b86b50096086c7b982670d86008c0f580551736000472f829b282a4e4496c87550dd60b341c98059085a1824793400180122e6c35a86b70cf2086c36181eb0046099c7b985d10d5e19ec02d80010726014404080850082058c0a28db903b2027c0e185e11b91014637586f325b21d5ca0a82cd05323912000c05b00a6)))) (q (q (ReplayFast.packedGroup 6 0x127c031803b0026008435981a1119201fc3dc83c90c0635e423e82d50a7a013c05085670f7d0286852856121a500ee7498011007619a43dc81a50d224aa400293f10c06016e6bc861c80770014008821b093e41844f4869100263a4c0318021025e140c01d8ab700fe1cdca1580f100b63b8c500405b80b6295203fc69100fd016e123876906ce50ac29e81c68027004c2ce805b1459026609a80a080ff01fc03283c31199016e00986511d2604bc00282f30ebe1f1c2ce849f07ae0f2c2db4013800a086c02d8e93002200840098099005a28b405187b91462286c50e89fd002e03da051c011093e140c34880a31af20f9c1e7807f0d5223243eb847d088a0342051c011093e02844ae8a271d26018c34885030c9e01cc3bc807f05ce23341b98157035a05c48bc40a18bb24e3413f844501b90266749805b025e013c24f83d7000a47042b38a0c80270b54097804f0132004a02dce930022127c0318021025e1a4400285030d8e433495490611822198c09e821b00b605c40d183e715d2111416a8199034a160c29c847919521e7c46280d1010222ec057815880b7001400886c704363a4c866813d093e1a4495486631822018c010812f0a0635e405c851b05aa016c05080a301be3604057c09910f2227c44e8923116902663e2883c80b70fac05788cd013208d443682bd24760312008c05b0021019e07e91c1144d0186083804e80b70784027856701fd009e00780d5023e16ec08b401b8a4e03aa004c0090033016402d4009807a0064013801b0eba1a9c00c803d00ce0824013801b0b9a00b403083f70011006e338801a80cf0064353815b007a0064013804f00ce044c2b58109021a03a4071811105ca006c3ae4113a98e00f2072c2c90f0a1d3c1cc40bd866a02f201ec019005a039401e81128207040c1b4810481cb1a9c03080e48227013c2b5810d00ce003c2b58055041e15a45668112807b1ac400c803c80cf006403340278d4e009c0adc061005903960268019803e013c2b5856901ca01540ad800f0032044a0adc04f006e15ac2b4801f0225036606c82f282b3255430e415787ce0fac27941559a060cda0a7c3f710710536043814d058e3e6c8be816b0b2641548c091ef033245d40278565216505368bd8e6f1f36035c8be41078ace15ac0834053886a014a0a5c43300a5051621c8052828310fc029413f8a8e014a09dc4e100a504de218805281af11040294097812e035a069c66101a5031633080c4826b40a40d74133808608aa096c5d1026503de0d883670c9a0732059c0b301ed036617082df01b1003e0078ab88013003c00440bd801e02f2094c00f157d049600784de8247003c3e54121801e24f208fc00f112d04660078924822f003c4594113801e332a088c00f17b104360078b728213003c6304107801e3382082c00f16b1040e0078b4281ff003c55840fd801e2ca207bc00f17f903a60078cf081cb003c68840d9801e2eaa06ac00f11d1033e0078b9c8197003c5694067801e285202dc00f153901560078ac2807b003c03394df157100ee35382e500fd004e2b38a2680230014026400f801e159c027400f81ca004c349800f0022013401d80cb151100ee09687f123aa1fe43728013157619f455b8edb29d60154a3c401183c2016a007c05b03c2013c007803706c218640088217042a082428880e5025a1fcc932856b0ad2288454182f9025e053a007c0e5001e0044104803d019e168c3ae803a807b003c072812d0ff21b9401e40cf81ca04b43f99265009e15ac51093cd149900f60278a3d0ad6281c52f89bd1515003e02d80e501d20d6c00784eb17aa465c25183f305ca1a9c34880cf007a066c6a3403d8c2e00f42e6400f81ca016c074869301ee035407e800e81ab0b9435385a3004e185c34993bd01aa07d406c80fd83b60ce207bc0e5298e03a417280270c2e1a4c303816701ee46e417f852d031103de07294c7009e0d6c30b8c7501ee46e44aa40f785ca1a9c06a81f7069a15a41b189b923b22a7a074c0e5025a1fec3c28af101ca04b43f9926501d208249e68a591492296c4ea947881d3039409680e90ff61e1407b8f6b14dd03de07b81e300b2298207bcccf059251e452c40e99406285c6678a0080b7039409687f324ca004c3498aad01d224dc4f9805b02c903a642c80e5025a1fc48ea87f90dca0e4c559867d155e03a413389171db651e4a7581b7053a0462074c013155a0394513812d0fe649940168a5300b64f32072c13b002607845138aad147e067c4e6403b809e2c945f940138076007c009403b84b200ec02cc569009d00ee01d8013019633340728c271992188c1bd805914c10396666867d025a1fd4009835905ca065466440cb8ad6013a01dc2590026001406582590e0e082401d86a7025a1fec3c280130c36039407b804e81cb0394009403b81d2096409687f30fa2167400980cb0e0e08243e1803a81d3032c12c812d0fe61dac932801301d2296207bc569058602141cd8a608197096409687f30f86055c10487d1145a004c2ce803b9d064c52009c03b002604b43f891d50fe61f443e182fb0726032c07b859d2546347433e862329fa11bc76d82db036e07cc36d8563009d03de50980cb819600ec009812d0fe60bc43e181570076004c09687f305e20c0468e40cb819600ec009812d0fe6) (q (ReplayFast.packedGroup 6 0x1400b802f00b2011a00bc035005d000600a80f900020014013804303da005c62486eb0dda4b6439680250bfa00fc010941f05f60a6c014832f02c600bc01a820f005a39aa01fc0210426099c29e400b800a002a015c09b0029009e00280010006011400a80290656021c01584ed0d16031c03d8027045e3cac2fe8c7d013d009e00a802100520cac17d80f921d205a40d281a30332344c83c8ff90f3e0c1401f8027023a0d3c37690c526ca477412e402b802a00a4195807b0d8e00ac117859921d205a483c811b0a5e206c0754045804200a45f8800e802f03e402180750dc10006002800300a20054001804500c6005c063802900aa1a742fe85fb00b6386c04180010185016e07c805a80ab000c00b80f900aa016e85f804300bd015600a8055047a1a2c04d405582920052022c07b08be005400b805501f2000c2fd805b220a42fc022805f98921bb49b2805e80c305ec014405f849a068c802405b805203e403580e7178a4a3c11d823d005e0a5c185804d00b6426c8c690e9225e47140d981ef04d218a202dc01500520cac04381690a26423a02ac00300a301742764017800600a4006815e8007005400180250bf600bc31a801720dd00ee28986de804b001401d89cc800741b4834800320be05147a7872f0049000e0108015004a0f0c0018bbd20d600a4836800500aa3d3c02880cd20de41a401786bd009a415c09f89bb0656021a001c005002a008483685e7208a17dc2e8802500aa3d3c066906f0786102ca3d840500be410424080030cca4d24825873105aa4d9413387e880ab00541e18df501b636ac2fb800505410096014906920ba05047a7921500aa412c836906920ba05047a7902b000604dc82f8355208a009402b8db3208241bc096866480ab41740149069028232847a7400d801a0052028d0690282051482e8dab20bd013600a804d139a2a5c3638fb30b32119c54c404d806a011e02387df05e2282454d8623015200445414047a9d62a6a01ec021065e00a201ac3e9006900e60108de2806b289c01e8a23006a28a40248114806b005401e8039005200d41958021002a2574511813f2a561dd403b82d513fa0b248ab403d802a1b1c46885990ae64dc4515403b9daa005201cc021143900d60108bf1005100c625080a4803b008410d80f101de0b5400e8021043603c40778070805f0014095402d86d21ba2014c01520c2003a010c0210029009e0798c48803f027c40d4019802e04b45604015800a0062008c59d0022190c95d87df09120bd2008c48d0f9d003e00289cc80131de433485fb0d0e1dcc029877523de022c970937b0be9001600f80090436007c0088015005200140048027005e00d4018800f0a0600b41eb8523025e1f142ce8054806b04ec07e40318276289a017c1e50c1202f2013d257003e009c749402d827600b2013d531000a004419b849f001200f4013802909b2003c00a8503025e018c09d8067029a048c1c485ff22c61a3414180d70c7e239c7c888db019a30da014c02f005200440048015000a007c01e803105d6127c0f0849d09224e5c07687ab009e09840458d03010a0ed42b3809501f900c60088009003e0132017c011000a00bc00f8031019e0414081953f019500c60088009093e0f5c749812f002a18ac007800524ae00f414180d9008e04a2017c029002a01a2014d2570022001419a802922f500b651380b301f900a60088009002a1822004ce93298e127c00892570012005400285c30b8a00a4017814f029a0ccc04681548053004400a800500620492004cd4d0022495c043801500520014004802d066e13cc6a68125006900b600880150012001442e8e8f024a13cc92b8029005900d6843917902d248b47cb402d810e00d419a80388013078400880150052495c0048087000a0e2419b81230c9e26da004c01f005a0044004849f0b82005492b800500630cd40a64029800a1c2a00ac0051ae6004400a94270c0200440029257017900460088e92803b4354009c0d71ed100460088689000a004c92b820b093e01bc002868924ae082c00980110042140c11b9385003a0cbc06080910c621fbc35880ad0c0622b406488bd003e0e2404385b522c6437403987be803b001492b86c70181004e92b868900420014105849f088a0cbc3f740118022495c0a88689000a140c2154011a4ae1a2401080051f6617dc2d182830d621aa43638e932642171c2e48029003900160088013007617dc886849f002600ec0088151040617dc149800500420b54a6386910a06100c1f785b90b862f04436859100624ccc03283fb005100ee008801300421a4400285031daa09fc35086b10d522e54631849f270a00a447c81468027004424f803b03c2004a01dc3fd00c1004e00981430022004c201852480273a4c09e925700260044002850300762394747808904120ce4069805080770044009849f07de016c01d859080b7068c916847d15fd00ee09081188027509c008c01310c2004c51480131d260044010812f000a00ec016805b05aa14f4051818080b73a4c008849f0132001401d802d00260084097805b0436198c051873680b700ec05086910a0600140938e930022127c031802d0026008409782d50a7a028c865869f00fe02043dc805b0391028e29e942b20122952050c6910a0600140938e930022) (ReplayFast.packedGroup 5 0xac0218067005a001400f806300a200c42af800f085200e425380651a0a02dc172809700e500e601683c30852542a016c0290056003c02185d501d610a4213802d2a161292016c029008a00ac02185d5001e03ac21385db0bce1df40318101016a02c42958038801f001401580510086003c08780ab080a0f6423d84c309e605b443e84d903b600b454b802f0caa2a6a016c043005200b417d8087005e04fc8c98c972336469c1838893220d003e00784c500c200a40159239008613642ea8051006601e410d806921ae05047b44079805200cc015923909b2014410d8069005200ac02185d50e9a043c43e806321b2433c0a9849b21a602040278565033a4292034c93500dd00ce02c805e801f00a4015804310fa1754031805b0012175c29d93c50616013c9e880a71c2200cc034800e806700a4015804310fa016c2eb8067278a1754004853b060a0c2c9e8880301be014403180a7043601e413180bb016a14cc284804f00f6139ca858e110b120bec24085d1003e126c040819d00d200cc03f80830aca40647c690f102664362041c21b21a641247c3816b017d01fe7b08145215500ce826915922a600cc85640698ad2017a004c02900861de40048751026e1dca030c0290056010c2ea805100c6029c03a804f04620ceca85400b801600bc043806113f9019635c816f0351018650081c1141100ae002802a80bf2bdc02a402b80b600aa01cc02900ce0eb400d85990071012620283d91c6500ee02185e102da03aa01ac001009a04c401a402780ce0242007c00f004e3e2c0a5914c804f04dc0a08f84801f3e0c8a281452291003603180288003000400740039512083c503400180be000401380030076022c043802f000a15fc026800d027e467201dc02901ea1dd4002808301ea00ec075805f24662ef42cc403b80be019400fc57f0b72007a013c0610005003602683d9027e01249d2803f00fe455a000c0050002017c4e64001805e003c03485990ae64dc40138005005e00d404a8001001e3ee4034804d001a02642b8803b15163b8c05c8a56813300bc55a86270c6a3ef204ac1790005008604480bf21a9005601081d2801300840048014811b008447d408b9f660052044c0210a1d021609c80148107008438e407f804214f203dc0210a9d01de01085a080eb008475e40738f7a0052038c077002901be010942a80d31a6400a406786560052032c6a10029018e34f801480bf1b1c00a405b8d0e005202ac02114c101462fb8014808717ec00a403f80420b52016c021065d009e0108a68802f17f400a400b8042280a000c0150016008400a85fd0002005c49a8a66802f))) (q (q (ReplayFast.packedGroup 4 0x14400b803700e218d400c82230f22390c08580570011004e0028a83152e012c023400f80ba00f2004c0270051001e0338028800300140148009001e00ac02185d500a21744202803b01d6179c2ed80070026007400d8001003e00fc903808d00ee218c156826708ee00847ce8f791202058417d82fd01c23d62010c0d7234244948cc860d0fc9007e7c180d7228d006e88280d71edd000601480130056010c2ea800f00a20024202803b00023e9c3208faa800300a414d801d002600ac02185d5001e01440048405000e03ac2e880f901ae0004020816b00fa021c80686eb02ea48a496c908f158a08b46f7919f230a006c78980c8803b00a401580430baa003c0288009080a00ec02480290056010c2ea800900a2101401d8013234e003c07585e7220e0aa48ce8fa901f601ac25a85d1058600fc903808d00ee218c8938267230e07c423b919b181e18343a281610db21dec1b78632802700ac028804300120f62003c7790eea001c3a840098052003c01580430baa014400280130ef21dd4004800724761d440478afe8027011401480050056010c028802d00c6029c049800f0baa007400f8013006a00fc019802100de0e6c02785690efe288c54b82f114110086868805321ad004e0148067007e022405f80210026435a00fc02900b6) (ReplayFast.packedGroup 3 0x157455a4003800a003c00480250022005c03680090ae2000a008c00f00b2001402a805f1506012c49a400f800a00bc0048209004a0034007801100b22a0c1b0804b009a31a40098619010a0274132801480030004301400f804a010c00b8019001e0046004820900e9003e02c800515062a5c0088a9a8013001400482fb001d002602c8005005e002402a8a3b00be2824511836d149e0d6c17280e50fce26f40008a9880130014012800d0012007400d801f0046008402c8a82804300140178571152e2a6c3118010803f001402c8a4e803b001402c8a2280370014017804f0ad215ac02a818d1505002600289cd004a)) (q (ReplayFast.packedGroup 1 0xc000805100b201545048a9929be1a0c31381b1149d00060128009008a001c007800300020014017800d0086005c008820f0172002a008c06f141e) (ReplayFast.packedGroup 0 0x1d000a0094006802f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41261 : (runProg 6 (evenMask 217) (s41261,get4 s41261 0) p41261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s41261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z6964,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R Z5059 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5494,Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),Z6244,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4203,(R Z7244 u108 108),(R Z164 u20 20)⟩,⟨Z1112,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1112,Z1112⟩,⟨Z1924,(R Z5648 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4464,(R (R Z7595 u28 28) u52 52),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1364 u28 28),Z5258,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2089 57),(R Z5770 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,(R Z6638 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z596 u108 108),(R Z4776 u109 109),(R (R Z7766 u28 28) u52 52),(R Z596 u108 108)⟩,⟨Z1585,(R (R Z5390 u90 90) u109 109),Z1585,Z1585⟩,⟨(R Z2427 u43 43),Z6028,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3616,(R Z6829 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3995,(R (R Z6999 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1796 107),Z5526,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2826 56),Z6354,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4266 u90 90),(R (R Z7288 u52 52) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,(R (R Z5683 u109 109) u117 117),Z1969,Z1969⟩,⟨(R Z3118 u108 108),Z6512,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4539 u117 117),(R (R Z7650 u28 28) u52 52),(R u65 Z422 65)⟩,⟨Z1391,(R Z5290 u109 109),Z1391,Z1391⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z5828 u109 109) u117 117),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3441,(R Z6674 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z684 78),Z4803,Z7811,(R u78 Z684 78)⟩,⟨Z1637,Z5420,Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z6852 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7090,(R u1 Z37 1)⟩,⟨Z969,(R (R Z5096 u20 20) u84 84),Z969,Z969⟩,⟨Z1836,(R (R Z5562 u109 109) u117 117),Z1836,Z1836⟩,⟨(R u56 Z2888 56),Z6398,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4332,(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨Z1177,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1997 7),(R Z5709 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6550 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4646 u109 109) u127 127),(R Z7696 u28 28),Z481⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5323 u90 90) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,(R Z5868 u127 127),Z2254,Z2254⟩,⟨Z3522,Z6719,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R Z4834 u117 117),(R Z7843 u108 108),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5444,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z6128,Z2598,Z2598⟩,⟨Z3775,Z6884,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4168 u20 20) u84 84),(R Z7154 u108 108),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),(R (R Z5117 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6432,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4396,(R (R Z7529 u28 28) u52 52),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z5218 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2047 56),Z5736,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3328,(R Z6596 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z540,(R (R Z4754 u20 20) u84 84),(R Z7736 u28 28),Z540⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5356 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 Z2304 46),(R Z5992 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3570,Z6768,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4864 u117 117),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1734,Z5467,Z1734,Z1734⟩,⟨Z2645,Z6180,Z2645,Z2645⟩,⟨Z3828,Z6910,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z6973,(R u1 Z7 1)⟩,⟨Z864,(R (R Z5063 u20 20) u84 84),Z864,Z864⟩,⟨Z1761,(R Z5502 u127 127),Z1761,Z1761⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6256 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z182,Z4213,(R (R Z7253 u28 28) u108 108),Z182⟩,⟨Z1121,(R (R Z5142 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u46 Z1929 46),(R Z5655 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6484,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4475,Z7613,(R u71 Z366 71)⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5779 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3386,(R Z6646 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z618,(R Z4783 u127 127),(R Z7780 u52 52),Z618⟩,⟨(R Z1601 u127 127),(R Z5397 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨Z3632,Z6834,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4010,(R Z7018 u108 108),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1808 107),(R Z5534 u109 109),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2833 56),(R Z6362 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4284 u90 90) u109 109),Z7337,(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u110 110),(R Z5689 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3195 126),(R Z6520 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4567,Z7668,(R u65 Z430 65)⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z5838,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3447,Z6686,Z3447,Z3447⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4809 u117 117),(R Z7821 u52 52),(R (R u78 Z703 78) u110 110)⟩,⟨(R u80 Z1642 80),(R Z5427 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2547 121),(R Z6088 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z6859 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4139 u20 20) u84 84),Z7122,(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5102 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1850,(R Z5577 u117 117),Z1850,Z1850⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6406,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4356 u117 117),(R Z7510 u52 52),(R u7 Z312 7)⟩,⟨(R u56 Z1197 56),(R Z5194 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R Z5713 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3303 126),(R (R Z6562 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,Z4667,(R Z7708 u108 108),Z499⟩,⟨Z1485,(R Z5330 u90 90),Z1485,Z1485⟩,⟨Z2258,Z5958,Z2258,Z2258⟩,⟨Z3528,(R Z6738 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),Z4842,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5450 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,Z6142,Z2608,Z2608⟩,⟨Z3783,Z6889,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7163 u108 108),Z88⟩,⟨Z1077,(R (R Z5122 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1888,Z5615,Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z6442 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4416,(R Z7557 u108 108),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5225,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z5742 u127 127),Z2061,Z2061⟩,⟨Z3341,Z6608,Z3341,Z3341⟩⟩,⟨⟨Z555,(R (R Z4758 u20 20) u84 84),(R Z7741 u28 28),Z555⟩,⟨Z1560,(R Z5363 u90 90),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6002,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3589,Z6795,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z809 80),(R Z4877 u109 109),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1741,(R Z5472 u127 127),Z1741,Z1741⟩,⟨Z2652,(R Z6196 u28 28),Z2652,Z2652⟩,⟨Z3833,Z6921,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3903 u20 20) u84 84),(R Z6982 u28 28),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z5068 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z6272,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4239 u117 117),Z7273,(R Z191 u84 84)⟩,⟨Z1126,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1126,Z1126⟩,⟨Z1951,(R Z5664 u109 109),Z1951,Z1951⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6494 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4510 u127 127),(R Z7621 u52 52),(R u71 Z370 71)⟩,⟨Z1378,Z5271,Z1378,Z1378⟩,⟨(R u46 Z2141 46),(R Z5788 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3413,Z6654,Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z4788 u90 90),Z7798,Z625⟩,⟨(R Z1605 u127 127),(R Z5403 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2488,Z6054,Z2488,Z2488⟩,⟨Z3642,(R Z6839 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R Z7023 u108 108),(R u65 Z29 65)⟩,⟨Z954,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z954,Z954⟩,⟨Z1820,(R Z5541 u127 127),Z1820,Z1820⟩,⟨Z2842,Z6374,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z287 78),(R Z4306 u90 90),(R (R Z7358 u28 28) u108 108),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z5696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3201 126),Z6530,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,(R Z4622 u109 109),(R (R Z7683 u52 52) u108 108),Z456⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5306 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2234 107),(R Z5846 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3500,(R Z6698 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),Z4819,(R Z7827 u108 108),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),Z5432,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6100,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3715,(R Z6865 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4146 u20 20) u84 84),(R Z7130 u28 28),(R u1 Z45 1)⟩,⟨Z1047,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1047,Z1047⟩,⟨Z1857,Z5588,Z1857,Z1857⟩,⟨(R u57 Z2946 57),Z6416,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4372,Z7515,(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5204 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u71 Z2021 71),(R Z5726 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,Z6572,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),Z4702,(R Z7716 u52 52),(R Z518 u43 43)⟩,⟨Z1497,(R Z5340 u90 90),Z1497,Z1497⟩,⟨Z2262,Z5974,Z2262,Z2262⟩,⟨Z3545,(R Z6744 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4849,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u65 Z1703 65),Z5457,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6152,Z2613,Z2613⟩,⟨Z3803,Z6893,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4183 u20 20) u84 84),(R Z7167 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5127 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,(R (R Z5628 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6450,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4423,Z7585,Z334⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5237,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2074,(R Z5752 u127 127),Z2074,Z2074⟩,⟨Z3355,(R Z6616 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z575,(R (R Z4763 u20 20) u84 84),(R (R Z7752 u28 28) u52 52),Z575⟩,⟨Z1574,(R (R Z5369 u90 90) u117 117),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6010,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3596,Z6811,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5484 u109 109) u117 117),Z1749,Z1749⟩,⟨Z2661,Z6214,Z2661,Z2661⟩,⟨Z3858,Z6929,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3983,Z6989,(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),Z5515,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6288 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4251 u127 127),(R Z7281 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,(R Z5671 u127 127),Z1960,Z1960⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6504,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4524 u109 109),(R Z7641 u52 52),(R u1 Z398 1)⟩,⟨Z1386,(R Z5276 u127 127),Z1386,Z1386⟩,⟨(R u46 Z2154 46),(R Z5821 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3425,(R Z6666 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4793 u90 90),Z7803,(R u80 (R u78 Z679 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6062 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3649,(R (R Z6844 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4122 u20 20) u84 84),Z7044,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R (R Z5091 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R Z5550 u127 127),Z1827,Z1827⟩,⟨(R (R Z2874 u117 117) u120 120),Z6384,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z296,Z4314,Z7490,Z296⟩,⟨(R u71 Z1171 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R Z5701 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),(R Z6538 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4636 u109 109) u117 117),(R Z7691 u28 28),(R u78 Z467 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5315 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5853 u117 117),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3506,(R Z6710 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4828,(R Z7833 u108 108),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1654,Z5437,Z1654,Z1654⟩,⟨Z2589,Z6118,Z2589,Z2589⟩,⟨Z3754,(R Z6874 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4161 u20 20) u84 84),(R Z7141 u108 108),(R u65 Z65 65)⟩,⟨Z1054,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1054,Z1054⟩,⟨Z1867,(R Z5597 u127 127),Z1867,Z1867⟩,⟨(R u121 Z2950 121),Z6424,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4384,Z7519,(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5212,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2030,(R (R Z5731 u109 109) u127 127),Z2030,Z2030⟩,⟨Z3322,Z6584,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z529 107),(R Z4730 u127 127),(R Z7727 u108 108),(R u107 Z529 107)⟩,⟨(R u126 Z1535 126),(R Z5350 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2296 46),Z5984,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3563,Z6756,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z4858 u127 127),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1723,Z5462,Z1723,Z1723⟩,⟨Z2640,(R Z6164 u52 52),Z2640,Z2640⟩,⟨Z3824,(R Z6897 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4192 u90 90),Z7210,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z5132 u20 20) u84 84),Z1103,Z1103⟩,⟨(R Z1920 u117 117),(R Z5634 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6462,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4432,(R Z7591 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5250 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R (R Z5764 u109 109) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z6628,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z583 80),(R Z4768 u90 90),(R (R Z7759 u28 28) u108 108),(R u80 Z583 80)⟩,⟨Z1580,(R Z5375 u90 90),Z1580,Z1580⟩,⟨Z2417,Z6020,Z2417,Z2417⟩,⟨Z3611,Z6821,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4900 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5489,Z1753,Z1753⟩,⟨Z2695,(R Z6226 u52 52),Z2695,Z2695⟩,⟨Z3862,Z6954,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z6965,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5060 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z5495 u117 117),Z1758,Z1758⟩,⟨(R (R Z2715 u84 84) u120 120),Z6248,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z165 u20 20),Z4206,(R Z7246 u52 52),(R Z165 u20 20)⟩,⟨Z1113,(R (R Z5138 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1925,(R (R Z5649 u117 117) u127 127),Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z6476,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4467 u127 127),(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨Z1369,(R Z5260 u109 109),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3382,(R Z6640 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4777,(R (R Z7768 u28 28) u52 52),Z599⟩,⟨Z1590,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1590,Z1590⟩,⟨(R u107 Z2432 107),Z6030,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3617,Z6831,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3999,(R Z7005 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5078 u20 20) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,Z5527,Z1797,Z1797⟩,⟨(R u56 Z2827 56),Z6356,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4268 u90 90),(R Z7290 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u110 110),(R Z5685 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3120 u108 108),Z6514,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4540 u117 117),Z7660,(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5291 u109 109) u127 127),Z1392,Z1392⟩,⟨(R Z2187 u110 110),(R (R Z5831 u109 109) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3443,(R Z6676 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4805 u109 109),(R Z7812 u108 108),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u80 Z1638 80),(R Z5423 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2535 121),Z6080,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,Z6856,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7097 u28 28),(R u1 Z38 1)⟩,⟨Z1023,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨Z1845,(R (R Z5565 u109 109) u127 127),Z1845,Z1845⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6400,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4340 u109 109),Z7503,(R u7 Z309 7)⟩,⟨Z1182,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z5710,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6552 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4648 u109 109) u127 127),(R Z7703 u52 52),(R u78 Z484 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5325 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2255,(R (R Z5871 u117 117) u127 127),Z2255,Z2255⟩,⟨Z3524,Z6720,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4837 u127 127),(R (R Z7844 u52 52) u108 108),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5446 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6130 u28 28),Z2602,Z2602⟩,⟨Z3776,Z6885,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4170 u20 20) u84 84),Z7155,(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1873,(R Z5609 u109 109),Z1873,Z1873⟩,⟨(R u121 Z2955 121),(R Z6434 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,Z7539,(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5737 u127 127),Z2052,Z2052⟩,⟨Z3333,Z6600,Z3333,Z3333⟩⟩,⟨⟨Z546,(R (R Z4755 u20 20) u84 84),(R (R Z7737 u28 28) u108 108),Z546⟩,⟨Z1553,(R Z5357 u90 90),Z1553,Z1553⟩,⟨Z2306,Z5996,Z2306,Z2306⟩,⟨Z3572,Z6772,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z801 80),Z4866,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨Z2646,Z6184,Z2646,Z2646⟩,⟨Z3829,(R Z6915 u52 52),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,Z6976,(R u1 Z9 1)⟩,⟨Z869,(R (R (R Z5065 u20 20) u84 84) u109 109),Z869,Z869⟩,⟨Z1762,(R Z5504 u117 117),Z1762,Z1762⟩,⟨Z2732,Z6260,Z2732,Z2732⟩⟩,⟨⟨(R Z188 u84 84),Z4214,(R Z7256 u28 28),(R Z188 u84 84)⟩,⟨Z1123,(R (R Z5143 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z6486 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4486,(R Z7614 u108 108),(R u71 Z367 71)⟩,⟨Z1375,(R Z5267 u127 127),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5782 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3388,(R Z6648 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z620 u14 14),(R Z4784 u90 90),(R Z7785 u52 52),(R Z620 u14 14)⟩,⟨(R Z1602 u127 127),(R (R Z5399 u90 90) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2455 46),Z6046,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3633,(R Z6835 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4020 u109 109),Z7019,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1814,Z5535,Z1814,Z1814⟩,⟨(R u56 Z2834 56),(R Z6364 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4286 u90 90),Z7346,(R Z269 u14 14)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u110 110),Z5691,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3197 126),Z6524,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4575 u117 117),(R Z7671 u52 52),(R u65 Z431 65)⟩,⟨Z1430,(R Z5297 u127 127),Z1430,Z1430⟩,⟨(R u107 Z2230 107),(R Z5839 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3449,Z6688,Z3449,Z3449⟩⟩,⟨⟨Z705,Z4815,(R Z7823 u108 108),Z705⟩,⟨Z1643,Z5429,Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6092,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,Z6862,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4142 u20 20) u84 84),Z7123,(R u1 Z42 1)⟩,⟨Z1041,(R (R Z5103 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1851,(R Z5580 u127 127),Z1851,Z1851⟩,⟨(R u57 Z2939 57),Z6408,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4364,(R Z7512 u28 28),(R u7 Z314 7)⟩,⟨(R u56 Z1202 56),(R Z5198 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2016 71),Z5715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3306 126),(R (R Z6564 u28 28) u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z514,(R Z4679 u117 117),Z7713,Z514⟩,⟨Z1487,(R Z5334 u90 90),Z1487,Z1487⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨Z3530,Z6739,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z751 71),(R Z4845 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6144,Z2610,Z2610⟩,⟨Z3784,Z6890,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7164,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1079,Z1079⟩,⟨Z1893,(R Z5616 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R Z6444 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4418 u127 127),(R (R Z7562 u52 52) u108 108),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5227 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R Z5743 u117 117),Z2067,Z2067⟩,⟨Z3351,Z6610,Z3351,Z3351⟩⟩,⟨⟨Z561,(R (R (R Z4760 u20 20) u84 84) u109 109),(R (R Z7744 u28 28) u108 108),Z561⟩,⟨Z1566,(R (R Z5365 u90 90) u109 109),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6004,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3591,Z6799,Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R Z4879 u109 109) u117 117),Z811,Z811⟩,⟨Z1743,(R Z5481 u109 109),Z1743,Z1743⟩,⟨Z2655,Z6200,Z2655,Z2655⟩,⟨Z3835,Z6923,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,Z6983,(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z5510,Z1771,Z1771⟩,⟨(R (R Z2743 u54 54) u61 61),Z6276,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4240 u117 117),(R Z7274 u108 108),(R Z192 u84 84)⟩,⟨Z1127,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1127,Z1127⟩,⟨Z1953,Z5665,Z1953,Z1953⟩,⟨Z3071,(R Z6496 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z387,Z4515,(R Z7623 u108 108),Z387⟩,⟨Z1379,Z5272,Z1379,Z1379⟩,⟨(R u46 Z2147 46),(R Z5817 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3415,Z6656,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z628 78),(R Z4789 u90 90),(R Z7799 u108 108),(R u78 Z628 78)⟩,⟨Z1606,(R (R Z5407 u90 90) u127 127),Z1606,Z1606⟩,⟨(R u80 Z2489 80),Z6056,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3644,(R Z6840 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R Z7025 u52 52),(R u65 Z30 65)⟩,⟨Z956,(R (R Z5088 u20 20) u84 84),Z956,Z956⟩,⟨Z1822,(R Z5543 u109 109),Z1822,Z1822⟩,⟨Z2851,Z6376,Z2851,Z2851⟩⟩,⟨⟨(R u78 Z290 78),(R Z4308 u90 90),(R (R Z7360 u28 28) u52 52),(R u78 Z290 78)⟩,⟨(R u71 Z1165 71),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z5697 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3203 126),Z6532,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4624 u109 109),(R Z7688 u28 28),(R Z461 u14 14)⟩,⟨(R Z1443 u90 90),(R Z5308 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5848 u117 117),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3501,(R Z6700 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4822 u117 117),(R (R Z7828 u52 52) u108 108),(R u7 Z722 7)⟩,⟨Z1650,Z5433,Z1650,Z1650⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6104,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3725,Z6866,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4147 u20 20) u84 84),(R (R Z7133 u28 28) u108 108),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z5108 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1860,(R Z5590 u109 109),Z1860,Z1860⟩,⟨(R u57 Z2947 57),Z6418,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4379,Z7516,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5206 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5727 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),(R Z4707 u127 127),(R Z7719 u108 108),(R Z519 u43 43)⟩,⟨Z1498,(R Z5342 u90 90),Z1498,Z1498⟩,⟨(R Z2263 u43 43),Z5976,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3546,Z6745,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z790 80),(R Z4851 u109 109),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1704 65),Z5458,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6154 u108 108),Z2632,Z2632⟩,⟨Z3805,Z6894,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R Z7168 u52 52) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5128 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1898,(R Z5630 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z6452,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4427,(R Z7588 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R Z5761 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z577 80),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7753 u28 28),(R u80 Z577 80)⟩,⟨Z1577,(R Z5371 u90 90),Z1577,Z1577⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨Z3608,Z6813,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z828 1),Z4887,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1750,(R Z5486 u109 109),Z1750,Z1750⟩,⟨Z2663,Z6216,Z2663,Z2663⟩,⟨Z3859,Z6931,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3984,(R Z6990 u52 52),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),(R Z5517 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2818 126),Z6292,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4254 u90 90),(R Z7283 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1962,(R Z5680 u109 109),Z1962,Z1962⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6506,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4526,(R Z7643 u28 28),(R u65 Z415 65)⟩,⟨Z1388,(R Z5285 u109 109),Z1388,Z1388⟩,⟨(R Z2160 u58 58),(R (R Z5822 u109 109) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3427,(R Z6668 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4795 u90 90) u117 117),(R Z7804 u108 108),(R u80 (R u78 Z680 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6064 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R (R Z6846 u28 28) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4123 u20 20) u84 84),(R Z7051 u52 52),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5092 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1829,(R Z5559 u109 109),Z1829,Z1829⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6386 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4316,(R Z7491 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z5703 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6542 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z470,(R Z4643 u109 109),(R Z7692 u28 28),Z470⟩,⟨Z1447,(R Z5317 u90 90),Z1447,Z1447⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5856 u127 127),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3517,(R Z6712 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4830 u109 109),(R Z7835 u52 52),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z5439 u117 117),Z1659,Z1659⟩,⟨Z2590,Z6120,Z2590,Z2590⟩,⟨Z3755,(R Z6876 u52 52),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u20 20) u84 84),(R Z7143 u52 52),(R u65 Z66 65)⟩,⟨Z1060,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1060,Z1060⟩,⟨(R Z1868 u108 108),Z5598,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2951 121),Z6426,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4390 u109 109),(R Z7520 u52 52),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5214 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2031,Z5732,Z2031,Z2031⟩,⟨Z3323,(R Z6588 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z531,(R (R Z4751 u20 20) u84 84),(R (R Z7728 u52 52) u108 108),Z531⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5352 u90 90),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u46 Z2297 46),Z5986,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3564,Z6757,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4860 u109 109),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1724,(R Z5463 u127 127),Z1724,Z1724⟩,⟨Z2642,Z6166,Z2642,Z2642⟩,⟨Z3825,Z6898,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z141,Z4196,(R Z7217 u28 28),Z141⟩,⟨Z1105,(R (R Z5133 u20 20) u84 84),Z1105,Z1105⟩,⟨(R (R Z1921 u109 109) u117 117),Z5638,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6464,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4444,(R Z7592 u28 28),(R u7 Z341 7)⟩,⟨Z1341,(R Z5254 u117 117),Z1341,Z1341⟩,⟨(R Z2081 u120 120),(R Z5766 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,Z6632,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z584 80),Z4772,(R (R Z7761 u28 28) u52 52),(R u80 Z584 80)⟩,⟨Z1581,(R (R Z5378 u90 90) u117 117),Z1581,Z1581⟩,⟨(R Z2423 u43 43),(R Z6022 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3613,Z6822,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R Z4903 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5490 u117 117),Z1754,Z1754⟩,⟨Z2700,(R Z6228 u52 52),Z2700,Z2700⟩,⟨Z3864,(R Z6955 u108 108),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z6966,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5061 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,(R Z5498 u127 127),Z1759,Z1759⟩,⟨(R Z2716 u84 84),Z6252,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z166 u20 20),Z4208,(R Z7248 u28 28),(R Z166 u20 20)⟩,⟨Z1114,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1114,Z1114⟩,⟨(R u46 Z1926 46),(R Z5652 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3031 57),(R Z6478 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4471,Z7607,(R u71 Z364 71)⟩,⟨Z1370,Z5261,Z1370,Z1370⟩,⟨(R u121 Z2117 121),(R Z5773 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z6642,Z3384,Z3384⟩⟩,⟨⟨Z612,(R Z4780 u117 117),Z7771,Z612⟩,⟨Z1591,(R (R Z5395 u90 90) u109 109),Z1591,Z1591⟩,⟨(R u107 Z2434 107),Z6032,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3619,Z6832,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4002,Z7016,(R u65 Z23 65)⟩,⟨Z917,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z917,Z917⟩,⟨(R u107 Z1799 107),(R Z5531 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2828 56),Z6358,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4272 u90 90),Z7309,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1972 u110 110),(R (R Z5686 u109 109) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3121 u108 108),Z6516,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,Z7662,(R u65 Z427 65)⟩,⟨Z1393,Z5292,Z1393,Z1393⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3445,Z6680,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4806,(R (R Z7813 u52 52) u108 108),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u80 Z1640 80),Z5424,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),Z6082,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z6857,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4130 u20 20) u84 84),Z7102,(R u1 Z39 1)⟩,⟨Z1027,(R (R Z5100 u20 20) u84 84),Z1027,Z1027⟩,⟨Z1847,(R Z5571 u127 127),Z1847,Z1847⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6402,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4342,Z7507,(R u7 Z310 7)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2010 71),Z5711,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6554 u28 28) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4650,Z7705,(R Z490 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5326 u90 90) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,Z5954,Z2256,Z2256⟩,⟨Z3525,Z6724,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),Z4838,(R Z7845 u108 108),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6132 u28 28),Z2605,Z2605⟩,⟨Z3778,Z6887,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4171 u20 20) u84 84),(R Z7156 u52 52),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R (R Z5120 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1879,Z5612,Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z6436 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4408 u117 117),Z7547,(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),Z5223,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R Z5739 u117 117),Z2057,Z2057⟩,⟨Z3335,Z6602,Z3335,Z3335⟩⟩,⟨⟨Z548,(R (R Z4756 u20 20) u84 84),(R (R Z7739 u28 28) u52 52),Z548⟩,⟨Z1554,(R (R Z5359 u90 90) u117 117),Z1554,Z1554⟩,⟨Z2310,Z5998,Z2310,Z2310⟩,⟨Z3575,(R Z6775 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z803 80),(R Z4867 u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1736,(R Z5469 u117 117),Z1736,Z1736⟩,⟨Z2647,Z6188,Z2647,Z2647⟩,⟨Z3830,Z6919,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R Z6978 u108 108),(R u1 Z11 1)⟩,⟨Z873,(R (R Z5066 u20 20) u84 84),Z873,Z873⟩,⟨Z1763,(R (R Z5505 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2735,Z6264,Z2735,Z2735⟩⟩,⟨⟨Z189,Z4215,(R Z7261 u108 108),Z189⟩,⟨Z1124,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1124,Z1124⟩,⟨(R u46 Z1935 46),Z5661,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6488 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4488,Z7615,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1376,(R Z5269 u109 109),Z1376,Z1376⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨Z3390,Z6650,Z3390,Z3390⟩⟩,⟨⟨(R Z621 u14 14),(R Z4786 u90 90),(R Z7787 u108 108),(R Z621 u14 14)⟩,⟨(R Z1603 u127 127),(R Z5401 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u46 Z2456 46),Z6048,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3635,Z6836,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4024,(R Z7020 u52 52),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨Z2836,Z6368,Z2836,Z2836⟩⟩,⟨⟨Z270,(R Z4288 u90 90),(R Z7349 u108 108),Z270⟩,⟨(R u71 Z1158 71),(R (R Z5172 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z5692 u127 127),Z1977,Z1977⟩,⟨(R u126 Z3199 126),(R Z6526 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4576 u117 117),(R Z7676 u52 52),Z436⟩,⟨Z1439,(R Z5302 u127 127),Z1439,Z1439⟩,⟨(R u107 Z2232 107),Z5841,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3489,(R Z6692 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z4816,Z7824,(R u7 Z716 7)⟩,⟨(R u80 Z1644 80),(R Z5430 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2556 u117 117),(R Z6094 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,Z6863,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u20 20) u84 84),(R Z7124 u108 108),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5104 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1854,(R (R Z5583 u117 117) u127 127),Z1854,Z1854⟩,⟨(R u57 Z2941 57),(R Z6410 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4366 u127 127),Z7513,(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R (R Z5200 u90 90) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5716 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6566 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z515 u43 43),Z4688,(R Z7714 u108 108),(R Z515 u43 43)⟩,⟨Z1495,(R Z5335 u90 90),Z1495,Z1495⟩,⟨Z2260,Z5964,Z2260,Z2260⟩,⟨Z3531,Z6741,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4847,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u65 Z1700 65),(R Z5453 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6148,Z2611,Z2611⟩,⟨Z3789,(R Z6891 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7165 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5125 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1894,(R Z5625 u109 109),Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6446,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4420 u127 127),(R Z7568 u28 28),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5231 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,(R Z5746 u127 127),Z2069,Z2069⟩,⟨Z3352,Z6612,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4761 u20 20) u84 84),(R Z7749 u28 28),(R u80 Z573 80)⟩,⟨Z1571,(R Z5366 u90 90),Z1571,Z1571⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6006,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3593,(R Z6808 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z4881 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5482 u109 109),Z1744,Z1744⟩,⟨Z2658,Z6208,Z2658,Z2658⟩,⟨Z3841,Z6925,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u20 20) u84 84),Z6985,(R u1 Z15 1)⟩,⟨Z897,(R (R Z5071 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1787 u43 43),Z5511,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6280 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4246,Z7275,Z194⟩,⟨Z1128,(R (R Z5150 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1954,(R Z5668 u117 117),Z1954,Z1954⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6500,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4521 u109 109),(R Z7633 u28 28),(R u1 Z389 1)⟩,⟨Z1381,(R Z5273 u117 117),Z1381,Z1381⟩,⟨(R u46 Z2149 46),(R Z5818 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3422,(R Z6660 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4791 u90 90) u109 109),Z7800,(R u78 Z631 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5408 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),Z6058,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3645,(R Z6841 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u127 127),Z7026,(R u65 Z31 65)⟩,⟨Z958,(R (R Z5089 u20 20) u84 84),Z958,Z958⟩,⟨Z1823,Z5544,Z1823,Z1823⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6380,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4312 u90 90) u127 127),(R Z7366 u108 108),(R u78 Z291 78)⟩,⟨(R u71 Z1167 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R Z5698 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3204 126),(R Z6534 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4630 u109 109),(R Z7689 u28 28),(R Z462 u14 14)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5849 u117 117) u127 127),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3503,(R Z6702 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z4826,(R Z7830 u52 52),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),(R Z5435 u109 109),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6108,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3729,(R Z6867 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4148 u20 20) u84 84),(R (R Z7135 u28 28) u52 52),(R u65 Z63 65)⟩,⟨Z1050,(R (R Z5109 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1863,Z5592,Z1863,Z1863⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6420,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4380,Z7517,(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5207 u90 90) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,Z6580,Z3320,Z3320⟩⟩,⟨⟨Z522,(R Z4716 u117 117),(R Z7721 u52 52),Z522⟩,⟨Z1499,(R Z5346 u90 90),Z1499,Z1499⟩,⟨(R Z2264 u43 43),Z5978,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3547,(R Z6754 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z794 80),Z4852,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1706,Z5459,Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z6160,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,Z6895,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7204,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5631 u109 109) u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z6456 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4430,(R Z7589 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5247,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2078,(R Z5762 u109 109),Z2078,Z2078⟩,⟨Z3359,(R Z6622 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4766 u20 20) u84 84),(R (R Z7757 u28 28) u52 52),(R u80 Z578 80)⟩,⟨Z1578,(R (R Z5372 u90 90) u127 127),Z1578,Z1578⟩,⟨Z2404,(R Z6014 u108 108),Z2404,Z2404⟩,⟨Z3609,(R Z6814 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),(R Z4888 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R (R Z5487 u109 109) u127 127),Z1751,Z1751⟩,⟨Z2665,(R Z6220 u108 108),Z2665,Z2665⟩,⟨Z3860,(R Z6949 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u90 90),(R Z6995 u28 28),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1791 u43 43),Z5519,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6350,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4260 u90 90),(R Z7285 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z5681 u109 109),Z1963,Z1963⟩,⟨Z3106,Z6508,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z418 65),Z4528,(R Z7646 u28 28),(R u65 Z418 65)⟩,⟨Z1389,(R Z5286 u109 109),Z1389,Z1389⟩,⟨Z2171,(R (R Z5824 u109 109) u117 117),Z2171,Z2171⟩,⟨Z3428,Z6670,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z4798 u90 90) u127 127),(R Z7808 u108 108),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1634,(R (R Z5417 u90 90) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2512 57),Z6068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,Z6848,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u20 20) u84 84),(R Z7066 u52 52),Z35⟩,⟨(R Z967 u84 84),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5560 u109 109),Z1831,Z1831⟩,⟨(R (R Z2876 u120 120) u127 127),Z6392,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,Z7494,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,(R Z6544 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z473 78),(R Z4644 u109 109),(R (R Z7693 u28 28) u108 108),(R u78 Z473 78)⟩,⟨Z1458,(R (R Z5319 u90 90) u109 109),Z1458,Z1458⟩,⟨(R u107 Z2241 107),(R Z5864 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3519,Z6713,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4832,(R (R Z7838 u52 52) u108 108),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),Z5441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2592,Z6124,Z2592,Z2592⟩,⟨Z3756,Z6877,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4164 u20 20) u84 84),Z7147,(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5115 u20 20) u84 84),Z1070,Z1070⟩,⟨(R Z1869 u108 108),(R Z5600 u109 109),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2952 121),Z6428,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u109 109),(R Z7522 u28 28),(R u71 Z324 71)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u56 Z2042 56),Z5733,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3324,Z6592,Z3324,Z3324⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7734 u28 28),(R u107 Z535 107)⟩,⟨(R u126 Z1541 126),(R Z5353 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2299 46),Z5988,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3566,Z6759,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4861,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1726,(R Z5465 u109 109),Z1726,Z1726⟩,⟨Z2643,Z6168,Z2643,Z2643⟩,⟨Z3826,(R Z6899 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4197,(R Z7236 u52 52),(R Z162 u20 20)⟩,⟨Z1106,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5639 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3019 57),Z6466,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4447,(R (R Z7593 u28 28) u108 108),(R u7 Z344 7)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨(R Z2082 u120 120),(R (R Z5767 u109 109) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3376,Z6634,Z3376,Z3376⟩⟩,⟨⟨Z586,Z4773,(R (R (R Z7764 u28 28) u52 52) u108 108),Z586⟩,⟨Z1582,(R Z5380 u90 90),Z1582,Z1582⟩,⟨Z2425,(R Z6024 u52 52),Z2425,Z2425⟩,⟨Z3614,Z6824,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5492,Z1755,Z1755⟩,⟨Z2706,Z6232,Z2706,Z2706⟩,⟨Z3866,(R Z6957 u52 52),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z6972 u28 28),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5062 u20 20) u84 84),Z859,Z859⟩,⟨Z1760,(R Z5499 u117 117),Z1760,Z1760⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6254 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z180,Z4211,(R Z7252 u28 28),Z180⟩,⟨Z1118,(R (R Z5141 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1928,Z5653,Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z6480 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4474,(R Z7608 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1372,(R Z5264 u117 117),Z1372,Z1372⟩,⟨(R u121 Z2119 121),(R Z5778 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z6644,Z3385,Z3385⟩⟩,⟨⟨Z615,Z4782,(R Z7772 u108 108),Z615⟩,⟨Z1600,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1600,Z1600⟩,⟨(R (R Z2451 u109 109) u127 127),Z6036,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3620,Z6833,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4004,Z7017,(R u65 Z24 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1805 107),Z5532,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2830 56),Z6360,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z247,(R (R Z4282 u90 90) u109 109),(R Z7322 u28 28),Z247⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u110 110),Z5687,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6518 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4559 u109 109),(R Z7663 u108 108),(R u65 Z428 65)⟩,⟨Z1426,(R Z5294 u117 117),Z1426,Z1426⟩,⟨(R u107 Z2226 107),(R (R Z5837 u109 109) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3446,(R Z6682 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4807,(R Z7814 u108 108),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1641,Z5425,Z1641,Z1641⟩,⟨(R u121 Z2542 121),Z6084,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,Z6858,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4138 u20 20) u84 84),(R Z7116 u52 52),(R u1 Z40 1)⟩,⟨Z1032,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1032,Z1032⟩,⟨Z1848,(R Z5576 u127 127),Z1848,Z1848⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6404,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),Z4344,(R Z7508 u108 108),(R u7 Z311 7)⟩,⟨Z1196,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1196,Z1196⟩,⟨(R u71 Z2012 71),Z5712,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3302 126),(R Z6560 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4652,Z7707,Z493⟩,⟨Z1475,(R Z5327 u90 90),Z1475,Z1475⟩,⟨Z2257,Z5956,Z2257,Z2257⟩,⟨Z3527,(R Z6727 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),Z4839,(R Z7848 u52 52),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6136,Z2607,Z2607⟩,⟨Z3780,Z6888,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4172 u20 20) u84 84),Z7158,Z87⟩,⟨Z1076,(R (R Z5121 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1885,(R Z5613 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R Z7548 u108 108),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z5741,Z2058,Z2058⟩,⟨Z3339,Z6604,Z3339,Z3339⟩⟩,⟨⟨Z550,(R (R Z4757 u20 20) u84 84),(R Z7740 u28 28),Z550⟩,⟨Z1557,(R (R Z5362 u90 90) u127 127),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6000,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3579,Z6794,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z804 80),(R Z4876 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1740,Z5471,Z1740,Z1740⟩,⟨Z2649,Z6192,Z2649,Z2649⟩,⟨Z3832,Z6920,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3895,(R Z6980 u52 52),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5067 u20 20) u84 84),Z882,Z882⟩,⟨Z1764,(R Z5508 u127 127),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),Z6268,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z4231,Z7267,(R Z190 u84 84)⟩,⟨Z1125,(R (R Z5146 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1937,(R Z5662 u127 127),Z1937,Z1937⟩,⟨(R u121 Z3059 121),Z6492,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4506,(R Z7616 u52 52),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1377,Z5270,Z1377,Z1377⟩,⟨(R u46 Z2137 46),(R (R Z5785 u117 117) u127 127),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩,⟨⟨(R Z623 u14 14),(R Z4787 u90 90),(R Z7789 u52 52),(R Z623 u14 14)⟩,⟨(R Z1604 u127 127),(R (R Z5402 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2459,Z6052,Z2459,Z2459⟩,⟨Z3641,(R Z6837 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4026,Z7022,(R u65 Z28 65)⟩,⟨Z943,(R (R (R Z5086 u20 20) u84 84) u90 90),Z943,Z943⟩,⟨Z1819,(R Z5538 u117 117),Z1819,Z1819⟩,⟨Z2839,Z6370,Z2839,Z2839⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4300 u90 90) u117 117),(R Z7356 u28 28),(R Z272 u14 14)⟩,⟨(R u71 Z1161 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R Z5694 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3200 126),(R Z6528 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4587 u127 127),(R Z7678 u108 108),Z440⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5303 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),(R Z5842 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3498,(R (R Z6694 u52 52) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4818 u109 109),(R Z7825 u52 52),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),Z5431,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2560,Z6098,Z2560,Z2560⟩,⟨Z3712,Z6864,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4145 u20 20) u84 84),(R Z7126 u52 52),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5105 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1856,(R Z5586 u127 127),Z1856,Z1856⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4371,Z7514,(R u7 Z316 7)⟩,⟨Z1210,(R Z5203 u90 90),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z5725 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z6568 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z517 u43 43),(R Z4691 u127 127),Z7715,(R Z517 u43 43)⟩,⟨Z1496,(R (R Z5339 u90 90) u127 127),Z1496,Z1496⟩,⟨Z2261,Z5968,Z2261,Z2261⟩,⟨Z3534,Z6743,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z4848 u127 127),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u65 Z1701 65),(R Z5456 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2612,Z6150,Z2612,Z2612⟩,⟨Z3801,Z6892,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4182 u20 20) u84 84),Z7166,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1088,Z1088⟩,⟨Z1895,(R Z5626 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4421,(R Z7578 u28 28),(R u71 Z333 71)⟩,⟨(R Z1282 u90 90),(R Z5234 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2071,(R Z5748 u117 117),Z2071,Z2071⟩,⟨Z3353,(R Z6614 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z574,(R (R Z4762 u20 20) u84 84),(R (R Z7750 u28 28) u108 108),Z574⟩,⟨Z1572,(R Z5367 u90 90),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6008,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3594,Z6810,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4882 u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5483 u109 109),Z1746,Z1746⟩,⟨Z2660,Z6212,Z2660,Z2660⟩,⟨Z3854,Z6926,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3980 u20 20) u84 84),Z6986,(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z5072 u20 20) u84 84) u127 127),Z909,Z909⟩,⟨Z1788,(R Z5513 u109 109),Z1788,Z1788⟩,⟨(R u126 Z2815 126),Z6284,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R Z7276 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5151 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6502,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4522 u109 109),Z7634,(R u1 Z392 1)⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨Z2151,(R (R Z5819 u109 109) u117 117),Z2151,Z2151⟩,⟨Z3424,Z6664,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u109 109),(R Z4792 u90 90),(R Z7801 u52 52),(R Z651 u109 109)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5411 u90 90) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),Z6060,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3647,(R Z6843 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4121 u20 20) u84 84),(R Z7043 u28 28),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5090 u20 20) u84 84),Z961,Z961⟩,⟨Z1825,(R Z5547 u117 117),Z1825,Z1825⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6382,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z293 78),Z4313,(R Z7381 u52 52),(R u78 Z293 78)⟩,⟨(R u71 Z1169 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z5700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),(R Z6536 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4634 u109 109) u117 117),(R Z7690 u28 28),(R Z466 u14 14)⟩,⟨(R Z1445 u84 84),(R Z5312 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5852 u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3505,Z6708,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),Z4827,(R Z7832 u52 52),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),Z5436,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6114,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3752,(R Z6870 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7140,(R u65 Z64 65)⟩,⟨Z1051,(R (R Z5110 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1866 u108 108),(R Z5594 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2949 121),Z6422,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4383,(R Z7518 u108 108),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5210,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2024,(R Z5730 u109 109),Z2024,Z2024⟩,⟨Z3321,Z6582,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4720 u117 117) u127 127),(R Z7723 u108 108),(R u107 Z523 107)⟩,⟨(R u126 Z1530 126),(R (R Z5348 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2266 u43 43),Z5980,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3550,Z6755,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4853,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1712,(R Z5460 u117 117),Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z6162 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,Z6896,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4191 u90 90),Z7208,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5131 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1919 u109 109),Z5632,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6460,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4431,(R Z7590 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5248,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5763 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z6626,Z3372,Z3372⟩⟩,⟨⟨Z580,(R (R (R Z4767 u20 20) u84 84) u127 127),(R Z7758 u28 28),Z580⟩,⟨Z1579,(R (R Z5374 u90 90) u109 109),Z1579,Z1579⟩,⟨Z2415,(R Z6016 u108 108),Z2415,Z2415⟩,⟨Z3610,Z6818,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),(R Z4893 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5488,Z1752,Z1752⟩,⟨Z2694,Z6224,Z2694,Z2694⟩,⟨Z3861,Z6950,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R (R Z6997 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),(R Z5524 u109 109),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2825,Z6352,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4264 u90 90),(R Z7287 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,(R Z5682 u109 109),Z1966,Z1966⟩,⟨Z3115,Z6510,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z421 65),Z4531,(R (R Z7648 u28 28) u108 108),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5288 u109 109) u117 117),Z1390,Z1390⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z5827 u109 109) u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3430,Z6672,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z683 78),Z4802,Z7809,(R u78 Z683 78)⟩,⟨(R u80 Z1635 80),Z5419,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2516 57),Z6074,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,Z6849,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7084,(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R (R Z5095 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,(R Z5561 u109 109),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6394 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4328,Z7496,(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z5707 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6548 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4645 u109 109) u127 127),(R (R Z7695 u28 28) u52 52),(R u78 Z479 78)⟩,⟨Z1461,(R Z5320 u90 90),Z1461,Z1461⟩,⟨Z2253,(R (R Z5865 u117 117) u127 127),Z2253,Z2253⟩,⟨Z3521,Z6717,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4833,(R Z7842 u52 52),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),Z5443,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6126,Z2596,Z2596⟩,⟨Z3757,(R (R Z6879 u52 52) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4166 u20 20) u84 84),Z7153,(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R (R Z5116 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1870 u108 108),Z5601,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2953 121),Z6430,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u109 109),(R (R Z7527 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z5217,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2044 56),(R Z5734 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3326,(R Z6594 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4753 u20 20) u84 84),(R Z7735 u28 28),(R u107 Z538 107)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5355 u90 90) u109 109),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u46 Z2300 46),(R Z5990 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3568,(R Z6760 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4862,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1729,Z5466,Z1729,Z1729⟩,⟨Z2644,Z6172,Z2644,Z2644⟩,⟨Z3827,Z6900,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,Z4199,(R Z7238 u28 28),Z163⟩,⟨Z1108,(R (R Z5136 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5642 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6468,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4448,(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5257 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨Z3378,Z6636,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z589 80),Z4774,(R (R Z7765 u28 28) u108 108),(R u80 Z589 80)⟩,⟨Z1584,(R (R Z5381 u90 90) u127 127),Z1584,Z1584⟩,⟨(R Z2426 u43 43),Z6026,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3615,(R Z6825 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5058 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5493 u127 127),Z1756,Z1756⟩,⟨(R Z2713 u120 120),Z6240,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3868,(R Z6961 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41261 ok41261)
