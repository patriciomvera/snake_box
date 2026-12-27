import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s29617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805696441352220) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 104465953628222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 101165404782618) (lf 16040911023) (lf 16040911023))) (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 91882494649641645491159056) (lf 15435874358) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106488855) (lf 1071957875511640072) (lf 48934106488855) (lf 48934106488855)) (node (lf 892989) (lf 101166210482214) (lf 892989) (lf 892989))) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 14161191059) (lf 14161191059)) (node (lf 864796144299262110) (lf 112163608428616) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 104576584825608357357895706) (lf 8191102043237306908684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309867) (lf 8191327255104513048646) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280076) (lf 1080949679992897564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848774) (lf 14227898452) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134604257418382426180) (lf 999900282278887444) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473755))) (node (node (node (lf 1597573) (lf 109960223064104) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 94564711612460) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 7231790284410349322248) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 101165405175834) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 13691314252) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532083) (lf 112162668904506) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 972852292208951304) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 1071957878195994672) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 10469425180) (lf 14295408773) (lf 14295408773)) (node (lf 141300197695665) (lf 136352864600136) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304989) (lf 8191246158425383026700) (lf 15101304989) (lf 15101304989)) (lf 3162431)) (node (node (lf 4228112411) (lf 918839882200645672) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 136353804124246) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1071938082557263892) (lf 16577781927) (lf 16577781927)) (lf 3424613))) (node (node (node (lf 4630683653) (lf 1080958476085461003) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 7969669054559328321544) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 96762392346656) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 14362001419) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 7896125303430559924288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288983) (lf 8191020978444014092300) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 1071961177267748926) (lf 3162383) (lf 3162383))) (node (node (lf 5972877333) (lf 105563585773596) (lf 5972877333) (lf 5972877333)) (node (lf 13624729795) (lf 1117004865827717196) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340878) (lf 8191029990041315360788) (lf 123160269340878) (lf 123160269340878)) (lf 3293511)) (node (node (lf 6510092321) (lf 14362001448) (lf 6510092321) (lf 6510092321)) (node (lf 119310502109321) (lf 9150666047623862812768) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906463915) (lf 828753600967917590) (lf 15906463915) (lf 15906463915)) (lf 3506545))) (node (node (node (lf 1122439) (lf 131950455947318) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 1080976068271767606) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237843) (lf 1071931485487104008) (lf 121510599237843) (lf 121510599237843)) (node (lf 206716307161204) (lf 108857020432416) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731785) (lf 1138788) (lf 2214731785) (lf 2214731785)) (node (lf 4362575931) (lf 105559827890240) (lf 4362575931) (lf 4362575931)) (node (lf 136903762043093) (lf 7231817308207136849932) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375389) (lf 1071978769453793374) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 8265096193911231774748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 136353133035596) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942040) (lf 999880487445200916) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260753)) (node (node (lf 1417349) (lf 11543167020) (lf 1417349) (lf 1417349)) (node (lf 51132727140421) (lf 765688910721662988) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 999900282413105174) (lf 7315497005) (lf 7315497005)) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 85771235917852) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 630578716770140168) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662171728) (lf 84667764310042) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269899) (lf 954873077803057163) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 7379562422871689527354) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 7969849198544423469064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105565) (lf 7969849215037097885734) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 7527046286976412385308) (lf 12013756563) (lf 12013756563)) (node (lf 105565935485086) (lf 9150539933640156676168) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321755) (lf 8191120057635816423436) (lf 6510321755) (lf 6510321755)) (lf 3522861)) (node (node (lf 121506572230797) (lf 126454307012636) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 136353669906516) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 7969849205141493235732) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292748) (lf 8855446056262632734764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750395977) (lf 7969660047360073564168) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007699) (lf 972862187813601306) (lf 1007699) (lf 1007699))) (node (node (lf 6346382602072256233604) (lf 1008922873824018516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 12482986042) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 5682263784414951669772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 7969876242132420296752) (lf 3449251) (lf 3449251))) (node (node (lf 5838659603) (lf 8264979100320919928860) (lf 5838659603) (lf 5838659603)) (node (lf 140750441922736) (lf 954875277900152908) (lf 140750441922736) (lf 140750441922736)) (node (lf 1008927826794610844) (lf 999876089399083020) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3440961)) (node (node (lf 6375858207) (lf 12885426216) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 131948912345178) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081639) (lf 7453178242589612261398) (lf 16712081639) (lf 16712081639)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 102263909990454) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 918839882200645686) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7453178234893030866952) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 108863999754272) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 737291) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 112163071557696) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 6272568601973985820684) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 999906881764573252) (lf 3293455) (lf 3293455))) (node (node (lf 2214764553) (lf 900805694092541980) (lf 2214764553) (lf 2214764553)) (node (lf 15235375299) (lf 8855446073854818779212) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 7010456383720266088468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195211)) (node (node (lf 3422871587) (lf 15033172008) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 15435874404) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 828755799991205910) (lf 15235375275) (lf 15235375275)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1105974) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1008923970718318646) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 7969741112153366380552) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 130849266335776) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436088337) (lf 16107233392) (lf 5436088337) (lf 5436088337)) (node (lf 4362575901) (lf 123158187999296) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 747674506507845644) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522845) (lf 8191246185913173721150) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 116558702215196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853765) (lf 117661971955796) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668568) (lf 747678907372978196) (lf 140752589668568) (lf 140752589668568)) (lf 3391829)) (node (node (lf 30239724216359) (lf 837764095402262572) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 792714906532446228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 8191210135125922136086) (lf 16175177933) (lf 16175177933)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 10469212167) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 8265096202707324796972) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 630578719991365640) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 828755800259641370) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217805837) (lf 1035937874518523976) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 9150449853951027707962) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 882780299124572168) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018081) (lf 972868784883367974) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704425491) (lf 9150359765465805717532) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702576) (lf 13422510152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 8191147079233580695564) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 120956816408716) (lf 1116987273641295912) (lf 120956816408716) (lf 120956816408716)) (node (lf 7896134315035445444742) (lf 8855446079352376918102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400238163494748198) (lf 882786896194338836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225))) (node (node (node (lf 1335443) (lf 131950455947304) (lf 1335443) (lf 1335443)) (node (lf 11879686315) (lf 1080958476085919788) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192721) (lf 675614713043927048) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 855775192826560544) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515669) (lf 131953878499386) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061472918) (lf 6493920523659648335884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 972874282441506864) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 7527136358968959959068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034719) (lf 675621310113693716) (lf 53332690034719) (lf 53332690034719)) (lf 3547567)) (node (node (lf 12819095703) (lf 954875276826345512) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 16107044954) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136355549855944) (lf 101165136347158) (lf 136355549855944) (lf 136355549855944)) (lf 3211631))) (node (node (node (lf 1220741) (lf 117656804573238) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 12885426230) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 101164196823048) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 122058139484192) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 94905178115550791936065562) (lf 8486457142587358347328) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973385289) (lf 7453160222693544607756) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 1071965575314260038) (lf 3408153) (lf 3408153))) (node (node (lf 1261056276323024916) (lf 8265060165114212745244) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 46734412161093) (lf 1080976068271964236) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 792714901499150356) (lf 53332690018337) (lf 53332690018337)) (lf 3375437)) (node (node (lf 1466531) (lf 1117024657037197352) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 131956831289446) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 792716003158392854) (lf 129757540335786) (lf 129757540335786)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 12482723847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 737334) (lf 62125695672361) (lf 62125695672361)) (node (lf 990910679573217476) (lf 7969786148149640167432) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303956054201) (lf 7231889380094826070054) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879456905) (lf 16643981323) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244527) (lf 126456722931776) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008925627905638600) (lf 855760899175350284) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227943) (lf 8781623061066245931070) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 1008892084881145884) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 918844288368394372) (lf 1008922871475208276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778806339) (lf 7010555462912068419604) (lf 6778806339) (lf 6778806339)) (lf 3539285)) (node (node (lf 88858040197222780681601030) (lf 7527136367765052981292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 104461456883744) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 891795194960723990) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 109960223064075)))) (node (node (node (node (lf 1106053) (lf 9060139048) (lf 1106053) (lf 1106053)) (node (lf 12550774955) (lf 116559775957036) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 6124985639985762959368) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 7010555466210603302938) (lf 16175177905) (lf 16175177905))) (node (node (lf 81000834017453136398098442) (lf 963882479503720524) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1080969475564880016) (lf 7896125300132025040954) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415303) (lf 7969885227341442498568) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248821441) (lf 855785096081817648) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295408787) (lf 900805692213346332) (lf 14295408787) (lf 14295408787)) (node (lf 1441187618913386528) (lf 13422592072) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241820701) (lf 7453340366678639755276) (lf 6241820701) (lf 6241820701)) (lf 3359035)) (node (node (lf 2214846491) (lf 442408) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 14362116182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577847527) (lf 8781541973183208931348) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 872488965) (lf 837764092583575563) (lf 872488965) (lf 872488965)) (node (lf 15906250925) (lf 9150620983040286703660) (lf 15906250925) (lf 15906250925)) (node (lf 101553901350691461298454544) (lf 7010438362724686807048) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 101166881308704) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 1035945571368353878) (lf 1187979) (lf 1187979)) (node (lf 65424633159703) (lf 8265042170506912530496) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 7305577262904345001996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 909831590682116158) (lf 3244301) (lf 3244301))) (node (node (lf 117657878806662) (lf 8265006121918684200988) (lf 117657878806662) (lf 117657878806662)) (node (lf 13356277955) (lf 1008918473160212556) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393488019486) (lf 7305586274501646270484) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162439)) (node (node (lf 6509830173) (lf 13690830888) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 1117015860944076896) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855944) (lf 909809593067241494) (lf 136355549855944) (lf 136355549855944)) (lf 3408241))) (node (node (node (lf 73735) (lf 9060515894) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 963882476215304246) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 909801896485847048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 999903577189629984) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 136348502524004) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454634) (lf 8265105220901695832128) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967257) (lf 6125012663782550487052) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 122058139484240) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 9150503880653881835548) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 9150621000632472748108) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600517664) (lf 891794094777696276) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490125)) (node (node (lf 15235080355) (lf 864785690750533676) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 666607519896076296) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 882806692101259286) (lf 7584194637) (lf 7584194637)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 900825483422728203) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695639569) (lf 15033172022) (lf 62125695639569) (lf 62125695639569)) (node (lf 990910679573102740) (lf 909828288926007304) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 918820090991149084) (lf 1812111379) (lf 1812111379)) (node (lf 34638576148527) (lf 7822338331533634011208) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454554312) (lf 1071933684510359564) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424553) (lf 909835981749305414) (lf 3424553) (lf 3424553))) (node (node (lf 33537319477275) (lf 1008892085149630492) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 855785094202769428) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 1035923583015338118) (lf 9150449846254446313516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 101166881923120) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 999881586957221910) (lf 16175194343) (lf 16175194343)) (lf 85770967105564))))) (node (node (node (node (node (lf 90117) (lf 918820094950866972) (lf 90117) (lf 90117)) (node (lf 162730942472230) (lf 7822338316140471222316) (lf 162730942472230) (lf 162730942472230)) (node (lf 1062970472097415308) (lf 107760394567748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317645164718) (lf 855768595756744730) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 352267) (lf 12886040640) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 1117024657037197366) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 7231979435594699227144) (lf 47834326425623) (lf 47834326425623)) (node (lf 761917) (lf 972878685722574886) (lf 761917) (lf 761917))) (node (node (lf 10403111059) (lf 10469310492) (lf 10403111059) (lf 10403111059)) (node (lf 105565935583406) (lf 7896161336625625464904) (lf 105565935583406) (lf 105565935583406)) (node (lf 104576584816600607743361050) (lf 6494019602851450667020) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391789) (lf 999910174259544138) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736230924) (lf 10469802012) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768159698950) (lf 9150621005030519259220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603345246266892386) (lf 7231979442191768993812) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3539291))) (node (node (node (lf 1138823) (lf 112159246352424) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1116987273641672748) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 999900282681540634) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 13690830859) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466531) (lf 8265096210403906191418) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 8191327221019652587528) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 7453340386469849055280) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 7084387479601361141788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272048) (lf 7896161338824648720460) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 909804095912099852) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 6375596059) (lf 1008911876090232872) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 123152013983834) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 8191327227616722354196) (lf 131407143526599) (lf 131407143526599)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 11543085063) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 864793387331960886) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8191029983444245594120) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 972874282441244704) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 136348502523994) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503480342) (lf 8265060184905422045248) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 8781316788803793485836) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 891820490707484740) (lf 3211535) (lf 3211535))) (node (node (lf 2214780937) (lf 7527172387765978988572) (lf 2214780937) (lf 2214780937)) (node (lf 14161600707) (lf 13690945612) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926440472734) (lf 6125012668180596998164) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342663)) (node (node (lf 53330676293649) (lf 737320) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495625) (lf 131956428636256) (lf 13490495625) (lf 13490495625)) (node (lf 16040878283) (lf 747680006884605974) (lf 16040878283) (lf 16040878283)) (lf 3539313))) (node (node (node (lf 1237127) (lf 131950724382774) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1117004865827602486) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 828753600028393480) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 972886377069330464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 1080990363466727526) (lf 3288473609) (lf 3288473609)) (node (lf 4094124077) (lf 12885639232) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509769) (lf 7453178237092054122508) (lf 123709622509769) (lf 123709622509769)) (node (lf 3391773) (lf 7305793463174249873470) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769747) (lf 954848889621086236) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289283) (lf 8265105231896812109908) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095064) (lf 828753600833699860) (lf 123709958095064) (lf 123709958095064)) (lf 3293521)) (node (node (lf 11544051844) (lf 7084387488397454164012) (lf 11544051844) (lf 11544051844)) (node (lf 59928820162629) (lf 792710508485935116) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974509) (lf 1071957876451164182) (lf 1974509) (lf 1974509)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 1035913685262712860) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 8855355984270085161004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 828739306377019400) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662171696) (lf 972862187813208090) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1400971) (lf 963880280480464968) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 7527136375461634375738) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 8191210127429340741640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1941725) (lf 7969876236634862157862) (lf 1941725) (lf 1941725))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 105015844126878) (lf 116561655005256) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241869909) (lf 7453277316283856453644) (lf 6241869909) (lf 6241869909)) (lf 3178801)) (node (node (lf 121506572181645) (lf 131951865233436) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 1008923970718351446) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 8191210134026410508308) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 1204363) (lf 123151745089547) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 9150593961442522431532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 8191020976244990836744) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 999883785980477466) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 1035944471588290644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515699) (lf 123157785346106) (lf 1515699) (lf 1515699)) (node (lf 8191327264458147414166) (lf 666609712812425228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 8191237171017337569328) (lf 3482023) (lf 3482023))) (node (node (lf 3691241495) (lf 837755299309240348) (lf 3691241495) (lf 3691241495)) (node (lf 140750441873584) (lf 8486457149184428113996) (lf 140750441873584) (lf 140750441873584)) (node (lf 1826911) (lf 1071933684510752780) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 10671579287) (lf 963880277192015912) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 819290) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128777) (lf 7969687076654419230742) (lf 16175128777) (lf 16175128777)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 105562176487478) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 954868679756480566) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 7969687068957837836296) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 111063023042592) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1138778) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 7896161332227578953792) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 6493929530858903093260) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 108863999836230) (lf 3326223) (lf 3326223))) (node (node (lf 5972959253) (lf 8486403079600620503068) (lf 5972959253) (lf 5972959253)) (node (lf 8338874188302428700867) (lf 9150593979034708475980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122609909481630) (lf 7969687075554907602964) (lf 122609909481630) (lf 122609909481630)) (lf 3244363)) (node (node (lf 6644097059) (lf 131948912345128) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 1117024657037197412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 828759098526138390) (lf 130857723248842) (lf 130857723248842)) (lf 3375481))) (node (node (node (lf 2751537157) (lf 442379) (lf 2751537157) (lf 2751537157)) (node (lf 35737416622125) (lf 117654455762998) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237781) (lf 8191102041038283653128) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775325369) (lf 999917870841004064) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436219409) (lf 16107044875) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 1080969471202197568) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930389) (lf 765688905285763084) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 972881979022901310) (lf 3277089) (lf 3277089))) (node (node (lf 711654513434574986) (lf 8265105201110486532124) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 1008922871206723668) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589652184) (lf 7969741118750436147220) (lf 140752589652184) (lf 140752589652184)) (lf 3424597)) (node (node (lf 56628003282983) (lf 9150422824656682041388) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 792716006044074006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 7305793441184017317910) (lf 16175177901) (lf 16175177901)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 954857685714108460) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 5534689829625983565832) (lf 7449731147) (lf 7449731147)) (node (lf 17248952559) (lf 7010528444612839030810) (lf 17248952559) (lf 17248952559))) (node (node (lf 80999653353768227677749252) (lf 1080973870792310856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880044) (lf 105565599039546) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881991) (lf 7969876220142187741192) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249018049) (lf 8191327237512327004198) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704491029) (lf 94568469331996) (lf 5704491029) (lf 5704491029)) (node (lf 1441187619047702560) (lf 8486511190180933402696) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321741) (lf 855785093665898508) (lf 6510321741) (lf 6510321741)) (lf 3408183)) (node (node (lf 990878240020267148) (lf 11543085096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 9150593984532266614870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911075) (lf 7453376399873705295892) (lf 16040911075) (lf 16040911075)) (lf 3440993))) (node (node (node (lf 1597587) (lf 1105960) (lf 1597587) (lf 1597587)) (node (lf 11611234445) (lf 1116987273641754668) (lf 11611234445) (lf 11611234445)) (node (lf 101553310987325458780586000) (lf 6124994647185017716744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 972868784883023904) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 117656804606038) (lf 385055) (lf 385055)) (node (lf 12349489300) (lf 136351925076026) (lf 12349489300) (lf 12349489300)) (node (lf 9076798001593970114710) (lf 828743704692031500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 8191327243009885143088) (lf 3227913) (lf 3227913))) (node (node (lf 118208171532435) (lf 7822284264148849655836) (lf 118208171532435) (lf 118208171532435)) (node (lf 5033746499) (lf 8265105227498765598796) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 6493929535256949604372) (lf 53332690001999) (lf 53332690001999)) (lf 3178821)) (node (node (lf 14966579351) (lf 112156226453544) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 16643981402) (lf 119310502125765) (lf 119310502125765)) (node (lf 16644964582) (lf 855766396733489174) (lf 16644964582) (lf 16644964582)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 9060433974) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 954873077803057206) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 855758700152094728) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 130854232637472) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 8855392024062220468288) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 675616915288408076) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 111063023091786) (lf 3490073) (lf 3490073))) (node (node (lf 1261056276323008520) (lf 918820092602056732) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55530505183301) (lf 1117004865827799116) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 101165002129428) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 1859747) (lf 16107044904) (lf 1859747) (lf 1859747)) (node (lf 13893214411) (lf 136354877866086) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 7969786155846221561878) (lf 130857051963562) (lf 130857051963562)) (lf 3473785))) (node (node (node (lf 110510650499205) (lf 12482723851) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446957) (lf 123152013983798) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573217428) (lf 855785093397463048) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16711884985) (lf 7453250308979743342630) (lf 16711884985) (lf 16711884985))) (node (node (lf 96766755176584) (lf 16644137080) (lf 96766755176584) (lf 96766755176584)) (node (lf 35738356244511) (lf 9150666030031676768320) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117015867454570708) (lf 882782497342226444) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 891820483728162884) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 85768618590236) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 8486511196778003169364) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778806307) (lf 7305703368091958116372) (lf 6778806307) (lf 6778806307)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 7822284272944942678060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 118755510911008) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648379043718479918) (lf 7969885235038023893014) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 123154362793995)))) (node (node (node (node (lf 1138821) (lf 102258474024971) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 8265105209906579554348) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 6493920521460625080328) (lf 13893198023) (lf 13893198023)) (node (lf 17248952497) (lf 8191147086930162090010) (lf 17248952497) (lf 17248952497))) (node (node (lf 95118293082253) (lf 112156226453515) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564863632) (lf 8486421110491804434490) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441649815) (lf 8191246156226359771144) (lf 119311441649815) (lf 119311441649815)) (node (lf 1157561459784024256) (lf 891813893100847152) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537312389) (lf 1008892084880850972) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389105) (lf 126457259802696) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241755165) (lf 7969849200743446724620) (lf 6241755165) (lf 6241755165)) (lf 3391803)) (node (node (lf 2214846487) (lf 900822184887795752) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 126458199326806) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 909808493958610964) (lf 16040911047) (lf 16040911047)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 837764098019508268) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 7231799291609604079624) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 855780690384781344) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 1080981567373705302) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 9150485886046581620800) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401685) (lf 7453151215494289850380) (lf 5973401685) (lf 5973401685)) (node (lf 3260685) (lf 104465953325118) (lf 3260685) (lf 3260685))) (node (node (lf 117658348609670) (lf 864776897073512476) (lf 117658348609670) (lf 117658348609670)) (node (lf 13624713411) (lf 112156897656908) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 7453160227091591118868) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211591)) (node (node (lf 53330676293661) (lf 14227767336) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125705) (lf 15033204832) (lf 119310502125705) (lf 119310502125705)) (node (lf 16644964552) (lf 82468741054486) (lf 16644964552) (lf 16644964552)) (lf 3441009))) (node (node (node (lf 188423) (lf 9328951350) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 1008918473160097846) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 74772159660040) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136356019618006) (lf 1071961172301299744) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2214731789) (lf 819207) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454618) (lf 9150548936441364922432) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901705) (lf 6272586616372495335436) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 130854232637520) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 112160655638556) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926090784102505085681668) (lf 126457528238156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 909808493555613716) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178833)) (node (node (lf 12013887651) (lf 918828887084285996) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 972852294557827080) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194605) (lf 891813891356016662) (lf 7584194605) (lf 7584194605)) (lf 3219847))) (node (node (node (lf 109960827576452) (lf 963875882433953856) (lf 109960827576452) (lf 109960827576452)) (node (lf 62126769446929) (lf 126450683117622) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 101164197216264) (lf 1761367) (lf 1761367)) (node (lf 1007725) (lf 882806693175001126) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 954848888546983964) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935505438) (lf 8265060189303468556360) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 828753600296828940) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 8191264204709729747014) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 1035944469373681748) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 891813891221798932) (lf 1859779) (lf 1859779)) (lf 3359067)) (node (node (lf 126455045701766) (lf 105564659515436) (lf 126455045701766) (lf 126455045701766)) (node (lf 990904631520952460) (lf 855780694075883568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 8191327228716233981974) (lf 16175194319) (lf 16175194319)) (lf 85771235541020))))) (node (node (node (node (node (lf 155653) (lf 963856091224653852) (lf 155653) (lf 155653)) (node (lf 162730472685576) (lf 918828888023990316) (lf 162730472685576) (lf 162730472685576)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 882790193923620890) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 918844280247222283) (lf 614411) (lf 614411)) (node (lf 132503030849709) (lf 16107044918) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020074998952721350716) (lf 999900283486847014) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12013723795) (lf 6862963500321660567580) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583390) (lf 8265096218100487585864) (lf 105565935583390) (lf 105565935583390)) (node (lf 104576584825607806998102042) (lf 828755799320117260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440941) (lf 999917870841004112) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 8855473069064303984668) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497987) (lf 126458065109076) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603345245797105732) (lf 7305766418486741418004) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3162463))) (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 11068316686594672508940) (lf 11543461932) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040845519) (lf 7453151213295266594824) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7453340374375221149722) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 13691347020) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466515) (lf 116560715481146) (lf 1466515) (lf 1466515)) (node (lf 135804653068439) (lf 8781650052977196253192) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 7969849220534656024624) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 7379535384781250838556) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119024) (lf 954875277229064268) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832803997) (lf 8191264172823892541452) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 4228112407) (lf 105559827677224) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1117015860944044122) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 693636808134836246) (lf 135805726941383) (lf 135805726941383)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 12482723894) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 693629111553441800) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 104465953177632) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 737287) (lf 1433739) (lf 1433739)) (node (lf 16711688377) (lf 918839883811356736) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 5682272791614206427148) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 107764488208452) (lf 3244303) (lf 3244303))) (node (node (lf 5972959255) (lf 7822320292945868685340) (lf 5972959255) (lf 5972959255)) (node (lf 15235342531) (lf 1008918473428697164) (lf 15235342531) (lf 15235342531)) (node (lf 123160269340830) (lf 6272586620770541846548) (lf 123160269340830) (lf 123160269340830)) (lf 3457353)) (node (node (lf 87046201075363972919820304) (lf 123152013983784) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270217) (lf 136354475212896) (lf 14564270217) (lf 14564270217)) (node (lf 16040878251) (lf 7969741119849947774998) (lf 16040878251) (lf 16040878251)) (lf 3359091))) (node (node (node (lf 1368199) (lf 136348502523958) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 13690830902) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 7010510420318724866056) (lf 121510330785989) (lf 121510330785989)) (node (lf 206716307144792) (lf 999910174259494944) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5435957257) (lf 15436144742) (lf 5435957257) (lf 5435957257)) (node (lf 4094124061) (lf 1008911876358930496) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930391) (lf 7969687071156861091852) (lf 136904298930391) (lf 136904298930391)) (node (lf 3440925) (lf 7969876249829001691198) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 8855392004271011168284) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 963886875201421396) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 7010510426915794632724) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342673)) (node (node (lf 30239321546787) (lf 7527109346167288709164) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388872717) (lf 999876090942701580) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 7305766419586253045782) (lf 1941709) (lf 1941709)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 1080949681804935196) (lf 286731) (lf 286731)) (node (lf 10994466657705893576714) (lf 9150503889449974857772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 7231754255613330292744) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792527724592) (lf 999883785980084250) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1663115) (lf 1008916276754251848) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 7822284280641524072506) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110882003) (lf 7305793433487435923464) (lf 122610110882003) (lf 122610110882003)) (node (lf 17181802716) (lf 8191237165519779430438) (lf 17181802716) (lf 17181802716))) (node (node (lf 7748434236364146507923) (lf 774704904525938716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 792710505600253964) (lf 6241869901) (lf 6241869901)) (lf 3211569)) (node (node (lf 86321998758028) (lf 136349911810076) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 14362034262) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 7305793440084505690132) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687))) (node (node (node (lf 1335435) (lf 9060515880) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 123156845821996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192781) (lf 8781316786604770230280) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 8781650062872800903194) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1117009264881107028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606357) (lf 12483067962) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061571222) (lf 6124985642184786214924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 7969885249331675054128) (lf 3514795) (lf 3514795))) (node (node (lf 5838725143) (lf 9150422815860589019164) (lf 5838725143) (lf 5838725143)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 8781650055176219508748) (lf 53332690034775) (lf 53332690034775)) (lf 3506497)) (node (node (lf 12819095707) (lf 1008916274136809512) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1117019159478976602) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 747680004065984534) (lf 16711999689) (lf 16711999689)) (lf 3539303))) (node (node (node (lf 1155205) (lf 109960223064118) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 105559827677238) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 747672307484590088) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 12348686368) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 123154362826848) (lf 1695879) (lf 1695879)) (node (lf 94905178124558541550665770) (lf 8265096213702441074752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288981) (lf 828744804203675660) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 972886383511928902) (lf 3227927) (lf 3227927))) (node (node (lf 5972860937) (lf 109961632350236) (lf 5972860937) (lf 5972860937)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 747678904554356756) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 1368227) (lf 819240) (lf 1368227) (lf 1368227)) (node (lf 12175202411205714526218) (lf 16107044964) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 7231916392896497319958) (lf 130857723248810) (lf 130857723248810)) (lf 3408249))) (node (node (node (lf 4899020805) (lf 1138742) (lf 4899020805) (lf 4899020805)) (node (lf 62125695688745) (lf 14362001462) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307415701) (lf 828759097586614280) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018073) (lf 1071975465952673824) (lf 17249018073) (lf 17249018073))) (node (node (lf 9731940489) (lf 16107266160) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1116998268758032448) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 792710503452639244) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 999903577189777470) (lf 3162407) (lf 3162407))) (node (node (lf 837756402579759242) (lf 9150548916650155622428) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 954875284611965122) (lf 116554944168020) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1859683) (lf 8191102047635353419796) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 56628540153895) (lf 102266124582956) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114897932) (lf 96764875374624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 7453367393773962166294) (lf 15906480301) (lf 15906480301)) (lf 9060024331)))) (node (node (node (node (lf 548899) (lf 10469212171) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 8855392013067104190508) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 5682263782215928414216) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 765696604417376282) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961229026328720) (lf 109963645616186) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653084887) (lf 8191237149027105013768) (lf 135804653084887) (lf 135804653084887)) (node (lf 17248952545) (lf 101166478917674) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537312403) (lf 837755296490635292) (lf 10537312403) (lf 10537312403)) (node (lf 11806208975238779502624) (lf 9150593976835685220424) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510321693) (lf 101164465651724) (lf 6510321693) (lf 6510321693)) (lf 3424567)) (node (node (lf 120956816359564) (lf 109955995058216) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466154191170060422) (lf 123159664394326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007367) (lf 891794095449096212) (lf 15504007367) (lf 15504007367)) (lf 3473761))) (node (node (node (lf 1597603) (lf 327691) (lf 1597603) (lf 1597603)) (node (lf 15906218155) (lf 11543543852) (lf 15906218155) (lf 15906218155)) (node (lf 101553901283135817486237712) (lf 6493929528659879837704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 999890383049900064) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 1008923973335646294) (lf 647215) (lf 647215)) (node (lf 30239992635415) (lf 7822320312737077985344) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 7010429357724455305228) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 882809992917844030) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 7896071240443822080028) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570617411) (lf 9150548943038434689100) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001951) (lf 828744804740546580) (lf 53332690001951) (lf 53332690001951)) (lf 3195205)) (node (node (lf 14966841503) (lf 1008918473160097832) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 1035951066443448416) (lf 13490512069) (lf 13490512069)) (node (lf 16108011720) (lf 882787994900365334) (lf 16108011720) (lf 16108011720)) (lf 3309935))) (node (node (node (lf 1613957) (lf 123154362794038) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 13422362678) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 882780298318970888) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 104458973855776) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 15033171979) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 9150539929242110165056) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 8191029985643268849676) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 999910180299456586) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 8486421093999130017820) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 13691027532) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 855765297221861396) (lf 53332287299617) (lf 53332287299617)) (lf 3440973)) (node (node (lf 11476983971) (lf 16643981352) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 136355548954736) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 8191147084731138834454) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 79174032212100) (lf 12483387450) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416572945) (lf 1080987063388209206) (lf 35737416572945) (lf 35737416572945)) (node (lf 972894631594852500) (lf 882806691161735176) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058410315055288) (lf 828759099599880230) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1204243) (lf 774704900767809564) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 131954281152576) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117012018962530504) (lf 909804095509102604) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 1116978477548650524) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8855446078252865290324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892579) (lf 792714903646765076) (lf 1892579) (lf 1892579)) (lf 3408215)) (node (node (lf 88859811120685952352403462) (lf 864785693166534700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 792724802137096230) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143398363182) (lf 909809593470238742) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1105931)))) (node (node (node (node (lf 1204357) (lf 102263909990440) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 9150548925446248644652) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 855785094605422618) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 112710479126669) (lf 1035940073541779532) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 8855355991966666555450) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 909801896888844296) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 101166881570864) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 85768618295324) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197744825) (lf 9150666034429723279432) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 8191237151226128269324) (lf 15101305045) (lf 15101305045)) (lf 3440955)) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 9150666042126304673878) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8191264177221939052564) (lf 16040911015) (lf 16040911015)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 900814488306286603) (lf 1409392645) (lf 1409392645)) (node (lf 15906218125) (lf 9150666019036560490540) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 7305586267904576503816) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 882802288551657504) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 1117010364392734806) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 666609716033650700) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 972881985465417790) (lf 3293453) (lf 3293453))) (node (node (lf 2214780949) (lf 8486367050803601473564) (lf 2214780949) (lf 2214780949)) (node (lf 14161584323) (lf 1035940071327088716) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 675621313334919188) (lf 123710025162959) (lf 123710025162959)) (lf 3227975)) (node (node (lf 4362346513) (lf 1008923970718318632) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 8855473106447699329120) (lf 13490512009) (lf 13490512009)) (node (lf 16040960227) (lf 972859988789952534) (lf 16040960227) (lf 16040960227)) (lf 3457393))) (node (node (node (lf 319495) (lf 126452897726518) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 112156897542198) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 972852292208558088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 891820483057057824) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1106020) (lf 3288473613) (lf 3288473613)) (node (lf 104466155389082) (lf 117660629778496) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509781) (lf 828747003226963980) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 999917876880851032) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 7896161312436369653788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 9150666036628746534988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 81369229426708) (lf 123710025212121) (lf 123710025212121)) (lf 3211601)) (node (node (lf 15235113123) (lf 94564711317548) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 675616918174089228) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 101165136740374) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 1138699) (lf 1035933476472012864) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 819254) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 972878683709308936) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007677) (lf 891813892429758502) (lf 1007677) (lf 1007677))) (node (node (lf 10403094675) (lf 85767947091996) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405487) (lf 8486421118188385828936) (lf 106115691405487) (lf 106115691405487)) (node (lf 104576584825608357357961290) (lf 7453232280287582666764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522857) (lf 972886377069412422) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 1080980466318475348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 101165002522644) (lf 1859747) (lf 1859747)) (lf 3391835)) (node (node (lf 126455515504774) (lf 7822320301741961707564) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062962225558880396) (lf 96765278289968) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194287) (lf 747682203089240090) (lf 16175194287) (lf 16175194287)) (lf 837755301926486044))))) (node (node (node (node (node (lf 286725) (lf 85770967400476) (lf 286725) (lf 286725)) (node (lf 162730942472200) (lf 918828888695078956) (lf 162730942472200) (lf 162730942472200)) (node (lf 5436465227) (lf 5682227753418909384712) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 909811792090497050) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 954873081225707592) (lf 1155211) (lf 1155211)) (node (lf 132504104607919) (lf 16643981366) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426780905495) (lf 855758701360300040) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105581) (lf 1071957877524906022) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 7084324429206577840156) (lf 14161207443) (lf 14161207443)) (node (lf 864796144299262110) (lf 8486457146985404858440) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810525) (lf 7969759128750899150860) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 1071975465952673872) (lf 3457325) (lf 3457325))) (node (node (lf 121506572230805) (lf 9150620974244193681436) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 131955623329876) (lf 118211393167559) (lf 118211393167559)) (node (lf 1603345246266892356) (lf 855765298430066708) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3244383))) (node (node (node (lf 1335431) (lf 117656804573224) (lf 1335431) (lf 1335431)) (node (lf 11068532865974057410602) (lf 1008900881242652716) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192783) (lf 666607517010395144) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007715) (lf 7969849208440028119066) (lf 1007715) (lf 1007715))) (node (node (lf 112711552966797) (lf 963886877550231636) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 5534689831825006821388) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 8191210149419573297200) (lf 3350935) (lf 3350935))) (node (node (lf 3691175955) (lf 7822257242551085383708) (lf 3691175955) (lf 3691175955)) (node (lf 140750441922744) (lf 8265096220299510841420) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832738461) (lf 8781559983183671934988) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 6375596055) (lf 1116998268757737512) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 15033172058) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 828747003898052630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301))) (node (node (node (lf 1122437) (lf 11543863340) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 900825483422728246) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 828747002958528520) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 107764488110112) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1106010) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 8855355995265201438784) (lf 16644571321) (lf 16644571321)) (node (lf 8120901719) (lf 675616912067182604) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 972885284000301124) (lf 3260687) (lf 3260687))) (node (node (lf 5972877321) (lf 7896107269240841109532) (lf 5972877321) (lf 5972877321)) (node (lf 14161633475) (lf 8486511192379956658252) (lf 14161633475) (lf 14161633475)) (node (lf 123160269275294) (lf 828747003763834900) (lf 123160269275294) (lf 123160269275294)) (lf 3162443)) (node (node (lf 2886000675) (lf 1117015860944044072) (lf 2886000675) (lf 2886000675)) (node (lf 972888033719779464) (lf 1080990361923141732) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040681643) (lf 8191102048734865047574) (lf 16040681643) (lf 16040681643)) (lf 3391859))) (node (node (node (lf 1630343) (lf 442375) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 14227767350) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785941) (lf 747672310303211528) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130777) (lf 118753162035232) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 4362575917) (lf 9150593972437638709312) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 8191048000041778364428) (lf 136903762043081) (lf 136903762043081)) (node (lf 3490077) (lf 7969885257028256448574) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 9150539909450900865052) (lf 102814874558611) (lf 102814874558611)) (node (lf 112713432342661) (lf 9150548947436481200212) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 7305658332095684329492) (lf 140752589668572) (lf 140752589668572)) (lf 3375445)) (node (node (lf 56627600613411) (lf 7822257251347178405932) (lf 56627600613411) (lf 56627600613411)) (node (lf 100344827939109294114947140) (lf 81372115107860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941677) (lf 7969849206241004863510) (lf 1941677) (lf 1941677)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 1116978478555529244) (lf 548875) (lf 548875)) (node (lf 10994520702000933650442) (lf 112161729380396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 16175194349) (lf 828753601236353050) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 109960223293512) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 864793389747929146) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748167) (lf 7453367386077380771848) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018097) (lf 7969885243834116915238) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220629) (lf 8486276978811053899804) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 117661166649416) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869853) (lf 7969786150348663422988) (lf 6241869853) (lf 6241869853)) (lf 3309873)) (node (node (lf 120956816408724) (lf 94564711235624) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023109831) (lf 1008923970986836054) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219110) (lf 7453367392674450538516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375457))) (node (node (node (lf 1597579) (lf 126452897726504) (lf 1597579) (lf 1597579)) (node (lf 11068532865974057410572) (lf 1035922479141126188) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62128917192777) (lf 5682272789415183171592) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 101166210138144) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466517) (lf 126456320278586) (lf 1466517) (lf 1466517)) (node (lf 9076770979996205891734) (lf 6272559594774731063308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567))) (node (node (lf 5838921751) (lf 102265050841116) (lf 5838921751) (lf 5838921751)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 5682272796012252938260) (lf 53332690034767) (lf 53332690034767)) (lf 3522881)) (node (node (lf 14966579355) (lf 13422362664) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 15435874394) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712081609) (lf 792716001010778134) (lf 16712081609) (lf 16712081609)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 116557292929078) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1080969471201902646) (lf 4228243495) (lf 4228243495)) (node (lf 963886882651390098) (lf 792708304429383688) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798679) (lf 118759604551712) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1035951068658057312) (lf 1433759) (lf 1433759)) (node (lf 94905178124558541550665754) (lf 954868680830386240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 7231799293808627335180) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 999907981276201030) (lf 3277079) (lf 3277079))) (node (node (lf 5972959241) (lf 7822338307344378200092) (lf 5972959241) (lf 5972959241)) (node (lf 55531042021443) (lf 1035940071327170636) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 765693303332274196) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 1400995) (lf 15435874344) (lf 1400995) (lf 1400995)) (node (lf 12175256455500821782538) (lf 16643981412) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723052202) (lf 7305703369191469744150) (lf 130857723052202) (lf 130857723052202)) (lf 3424633))) (node (node (node (lf 4899282953) (lf 864793392365174842) (lf 4899282953) (lf 4899282953)) (node (lf 35737416605737) (lf 6711623734) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 7010555456314998652936) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 828755801064947750) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244535) (lf 12885721152) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930377) (lf 101164465258508) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211559) (lf 8191327250706466537534) (lf 3211559) (lf 3211559))) (node (node (lf 837755303000948874) (lf 117658213859356) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 7822338331541218279556) (lf 14227816532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 828759098391920660) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 56628540137507) (lf 7379562415175108132908) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886871749) (lf 96765278027808) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 882787995705966614) (lf 1957999) (lf 1957999)) (lf 9060139019)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 9150539918246993887276) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 666607513789169672) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363505) (lf 8191120065332397817882) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81000834017446539126980612) (lf 954875280248963148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497320592) (lf 7822338323837052616762) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881943) (lf 891787498379329544) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952513) (lf 999900283755282474) (lf 17248952513) (lf 17248952513))) (node (node (lf 117108525670547) (lf 864776894657511452) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 123158724870216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241820749) (lf 999900281742016524) (lf 6241820749) (lf 6241820749)) (lf 3522871)) (node (node (lf 1302559) (lf 136347495350312) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093574) (lf 1117010363385938006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007335) (lf 7969885233938512265236) (lf 15504007335) (lf 15504007335)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 1138728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686285) (lf 8855473077860397006892) (lf 11879686285) (lf 11879686285)) (node (lf 101553901350691461298487312) (lf 828744803935240200) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 855777391849848864) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1035945571099918422) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 7896107289032050409536) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 7231790286609372577804) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 891817192172601406) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 864776896402423836) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6644359235) (lf 117661435084876) (lf 6644359235) (lf 6644359235)) (node (lf 105784551419033653416149022) (lf 7010438369321756573716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227973)) (node (node (lf 4362346525) (lf 1117004865827602472) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 1080987063388242016) (lf 110514274869385) (lf 110514274869385)) (node (lf 16644882632) (lf 891795194289324054) (lf 16644882632) (lf 16644882632)) (lf 3342703))) (node (node (node (lf 1105927) (lf 123151745204235) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 954875276826345526) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 891787497707929608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130775) (lf 972881979022753824) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 126452897726564) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 116561118134336) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 693631310576697356) (lf 6510288969) (lf 6510288969)) (node (lf 3162395) (lf 118759604551760) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 8855355975473992138780) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 8855473095452583051340) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 882786895388737556) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457357)) (node (node (lf 12013854883) (lf 837764092583657516) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 666607519493423112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 855785094336987158) (lf 7584194661) (lf 7584194661)) (lf 3539321))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446953) (lf 1117015860944044086) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 891813890416492552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007707) (lf 7969786164642314584102) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 864776894657396764) (lf 1543675923) (lf 1543675923)) (node (lf 35738356211743) (lf 136352327729216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1117015867454570696) (lf 972854491231813644) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3408169) (lf 972885277557784644) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 10469720092) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284611965060) (lf 9150593983432754987092) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15504007363) (lf 7969786154746709934100) (lf 15504007363) (lf 15504007363)) (lf 3424599)) (node (node (lf 95668720124038) (lf 8486367059599694495788) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886822541) (lf 101166881873968) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493358686254) (lf 972859988790345750) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 774704900767711243)))) (node (node (node (node (lf 1335429) (lf 105562176487464) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 117659287601196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 7010429355525432049672) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 909828290133966874) (lf 1007735) (lf 1007735))) (node (node (lf 112711552868493) (lf 1117004866834595916) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 9150503897146556252218) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 8191264170624869285896) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 972878686393663536) (lf 3187075) (lf 3187075))) (node (node (lf 14295474325) (lf 1116978477548355612) (lf 14295474325) (lf 14295474325)) (node (lf 141300197744817) (lf 131954818023496) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305037) (lf 7453376395475658784780) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 6375612447) (lf 900825483422728232) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 131955757547606) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 972858889278717972) (lf 16577781959) (lf 16577781959)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 1008900880973791243) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 131952938975276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 675614716265152520) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 891809487940616224) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 7822338327135587500096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 999903583229689918) (lf 3326221) (lf 3326221))) (node (node (lf 1543675913) (lf 9150449837458353291292) (lf 1543675913) (lf 1543675913)) (node (lf 15235326147) (lf 1080976068271882316) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 7969669061156398088212) (lf 123710025162911) (lf 123710025162911)) (lf 3260743)) (node (node (lf 6509830161) (lf 1117010363385823272) (lf 6509830161) (lf 6509830161)) (node (lf 14564270277) (lf 126458870415456) (lf 14564270277) (lf 14564270277)) (node (lf 16040960171) (lf 999881586956828694) (lf 16040960171) (lf 16040960171)) (lf 3482023))) (node (node (node (lf 581639) (lf 126453166161974) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1035940071326974006) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 999873890375434248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 107757508788256) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 819211) (lf 5435957261) (lf 5435957261)) (node (lf 102816283967642) (lf 1008911876090445888) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311441764553) (lf 7010456379322219577356) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326235) (lf 1071975470918910040) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 954848888949997596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 131955086458956) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490649) (lf 972858889278324756) (lf 141302345490649) (lf 141302345490649)) (lf 3244369)) (node (node (lf 1417379) (lf 1116987273641377836) (lf 1417379) (lf 1417379)) (node (lf 42336231399437) (lf 747674512212148236) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 972878684648833046) (lf 7315693613) (lf 7315693613)) (lf 3391869))) (node (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 1080990361923141686) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 999900281473581064) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 909828290939273254) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 1008892084880736284) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 9150503904843137646664) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608357357961242) (lf 7969741114352389636108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 999907975236288582) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280084) (lf 1035913683048103964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 1117009263874310228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520133) (lf 972878684514615316) (lf 59930162520133) (lf 59930162520133)) (lf 3440987)) (node (node (lf 1035923583015338118) (lf 8265042159511796252716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 972874284790382640) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 765696601867157530) (lf 16040911055) (lf 16040911055)) (lf 864776899690758172))))))
set_option maxRecDepth 524288 in
private def p29617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d62373c7990dcd1eae3df87aa8eaf1efc3ab47458f7e1d123d1c7bf0f4518c63f586308f531fac3d447238e461eda3c6c7230f191d9639187648f171e2c3da47898f661e22375c7b30dd51a863ed86a08e6b1f6c39a46858fd21a123f1c7e70d091f7e3ef86848fbb1f7434247c58fca1a12351c7e30d0918c63e28630802f1a8c00b46a18d42005a34ec69d002d3f5e0328fd69fcf19dc7f34f8b8a4a3e2a7ccc6571f313dae0458f6a9e6f015479b43d7811a0f5a058c087016102b604380ac83ef01940fb41fb80ca07ea0fcc06503f107f603281fc843f022c10f4f2781163c9a1c9c067072504d603181348277018c09d40ab810e02aa054c087015102be04380ae8273018c09c413780c604da03bc06100ed3c5e0448f1682d702240b54169811205a20b7c08902dd0e560338394872f019c1cb439180ce0e427a5c3411e9507fe03281fe8de7018c37950138af600da383c7bf0e0d404634c8f1a9b531a6478e4c49989236a40a18e068733019c1cc500f8bce08fa3a7c7230e9d1b5e35a87d90dad40360198374a0170734132859d80ca1672804c1cd03c51bfe37f820e8d8f01840238076816f1b1c05b40758086018403a4fa1817a03247d04f61808e3d82803c3bd00ed1bb6376809680f7012403d459d8b3a07e2802c7390d611f0e3e187310e5e0c623a4c7db0e911b0602c80b70d821f643588071000e3ea2801c4e30ad540061d584329fff030414c46c58d8a02da7fec75b08693fee37680928d8b1b1435980708d971b2c05b4ff988da13e279ac5531e693fde138827313513fd636080b69f533ea40f94ff3823e11da3e3c7e10f8e18c27f8c54d0a813fbe18782809f63005c05b8fb10d411c063c587009fdb018c0d98497026d1cde3e487368e871c8c3a14feb8636185414c46ed8dda02da361c6c3016d3cd605b84391e6a1b027f4c0ef0521082e165820a9fcf1424221852d09fd3f962968bba8f7b01943de4fe38106082a7f0c2031fbf1bec3e94fdd85ce09bc18c471b8fc21c6a35fc7650e461afa35ec7010f161af27edc0ef046e0a427dac08701de08dc7da4fd98f9e1ca2352c6a50ec93f5e12b81f69fab19847e9c6850f9a1f843ef46fb8f7e1bea7e8c0bd01923ee2331c641087e134c28586628d5b1ab43b747bd84ae1ef27e7cf670ab11df63f0877c8e4b09dc18847198e321fac39247cf8fa21f3a364c6c9016d3f3608782b28ed31f843b44fcb835a0c2a7e4c4250a8d3f1e03181b102691bfe05b8fb10dfd3f160238f5e8de31f2437846b38f921aca03ac0ed00e93ede02d80b71f6e04c27e1c7eb0e313ef6068830a9f771bfc7dd827c8d6f1f6c35b4f298c621a1479487c49f5b18c47d6879c9f6b013405446ef810601740e38fbd041a1bbc37ac7db0dfd1bb636087d90d691a9e3a186a5816e1a9c365469f8dda1bd434f86a50d621d047da4fc18d8a02da7dacfb500e11cf63e4873c9f7f10742a54fbd838e07ca7ddc7db0e193ee602280748d9b1f243664fb78d9a1f24362470f8d4a1c3a7dac00906fd1b6e3d986da8db31f6c36c47398fb21ce27d9c0b70db23ec63ed86c282db02240b64faf817a0a42379c0fb02691b3e36787b30de53eb63f587c49f571a9437a4fa98dea02dc35286c89f4f007401881e29f4b0f0403c41718112040c0b84fa3816e1c2c3ec86c09f43011c03a4f9f817a02fc1854f9d80ca098c3dec1cd03ed01e603080788d571aac3de4305811205c2181c305019e0c0a7cdc3650e2f148c23846af8d5e1c5a7ccc4e10ce907660eb81d90c7d198e22c876f0cc61ab635687d49f2f14540dc85588e4b1c941894f95813a100a7c9c15702fd3de67bc87188d531f3c354872906213e467a680369f1f09dc5184f8d839e01340f14f8b888a13847c34f89888a14947c3c11f08e53e1639287118fd61c427c1c1b506113e060dd83129eff04bc15f46e58dca1dae3e8876a8ef71dec3f586e08da71ab43694f7d80a2078a7bdc7eb0ef53de63f587ca9eef1d9c3b9c7eb0ee53dd61948f73851e0a1c06a4f718a4e02740c84f6f8ca613047b6c12f09153dae12f821e84f71a143f186a90f42160a0dec27b037a0c627b4c65f0aae3d9e3e787d10f253d960e881cf05bd3d8e251849f02193d8603080f100e93d7e03083c500f112c61a084b09ebb165431f4f5b8d221a542dd4721817a03042a342fb848e09fc17d870b0fb21c827acc067072619641c84f5787263d562ca859f0c7d3d4e06380cd006d3d4632185871e9f1a143d087d10fc53d360e881d30c7d3d2e033841b07213d2632b85409e8f19cc27c4f45884a03527a1c6330c7212b27a0c06100e91e163ec87849e7f03ec0914f3d8a3e100a79dc5ed0d193ce62dd85b50caa18fa79bc061078601da79ac7d90eb5151612d86028963023420d83d6895712c431a84aa8a83151406885409e671a1418887df0fc21c9a798c64d09b2198a797c5270d193cb627e8f2b8d0a1dec794c7eb0fb93c9e0ea821e9e4b190433085831e471f343cfc7e10f3d3c861138f1f8d0a1c1c3df87e49e3b17b478dc51f0d193c6628484fe9e2f042c0b54f158c8213543324f138c8219343314f11888e112401b4f0f8bb609cc30642cd8cf20a7c17782e1059907fe0ea825d03fd3c3628486770a5a110c27e4f0b83da080a32fc6410cbd3c26215842f1695) (ReplayFast.packedGroup 6 0x5d467551498a4206428a3c01b005a078a8a2c4cd228710fc22c4d2f9a5e329c0bb8d309eff194c7bf5141887a12ec22c4f778a32194c09784bb0226122c7bb8458a27f44fc15b8d2f1b4a05f466245938b2618fa89fc087011237f46a1817d19b144f62f5823e9a8b021c045808919b637fc0be8d449107220c436513b857e44c4330504da09a173a891c087011235268918d48a267193489951399b1205ec68d5123a24635540bd8cf0a26f1c6c389488385de220a6a4cd491c0544d611c8294a2670afc32f91318d5e1f5a897c6570ce944b601580c3026944ae35587c4a15342a43515129a18e115a893c6410cbe1f34892c79f0f5e189c2c14d499a9205f466f512382ea05dc65a4cf782f633da890c25703f9447e02780ac83b7076c0ee863ea23b1df488dc7910ab1419619c9064a233162c1c05117810a10443cc434389420d0c1cc45398a9e14e2763cec707563b5a1cbc423072d444612a9110a22b1ad480991138442078a888c231221f073c10f510d8bae437a885c5871e461982161c06305853e1e29084dd088a3e1a884c055207d441e1ee83db196d441617382731e65440e30591018d561f4a87fc5d30bca0f5a161c06709550aee15d862505853f8e27d83ca8d7b088c04986bd1fc543f612c8308a1f71e5c3f150f98116097c06a50f78bca173287ac26303ed43ce0848304a1e3015401b50ef851217b4876c09f047d43ae0d58103026d43a62108396a193106c86450e79a7e35042498d38a1cb0b547b5423b84760a6e07780ac85270a6c05f8292a1c7149c0538194a1c309641854927924e0ba454650df8ade160a86ec43d096e116286dc7a90f394366349868ca1af147434650d58a3a4212869c51d08e143461b28478a19f097c18450cd8bc61a32865c4250c0543261a0839286ef1a3c346436d86da00841bb50c78ede1f8a862c6910d19430e2848558a1831da43cf85810c56115a85fc44508e942f634c8560a1771a542b550b9888a11ca85bc2a1216b086416f50b3a1561162858c699064d42be17682daa15b1b9c3f150ab8ede1f5432f50a98ed61162853c25f060d429639a875ca1471a5c34650a18382156a1f4c42d0bb20fa2846c5152119427e2658457213b0d3420150838a16420a7eccfd90625426e139822aa13308642e64fd39fa6197a84bc21905b142563ab8780a1270864848c2a105b1423e042807f085a0fa2846c08100fe422e174908983760602843cfe70efe1f3c32f50858d321a32841c43f0a05420612f82d51f951d0602e87410e7a3eac7e0800d03e50ece19c83b3072141fe02780aaa0fb1adc39d500586fe4014038507b82fa024a83cc5750b9541de06e83df007e1bb2693c5210329347e693858b1a3d41d602180aa82d306ac08181688ad317b420045638ad21a242b14f3781e23cda839c1ab026941c60f182a3056540de19c84a3206d3d5e12581c71ead404e06f803f07ca025a781c047078a01da77dc1b50a913be62be90128b4b169420584151df1169678184091df5168e2d185a50c7d41be292868c868b0d141a1863e8dff020c12682cb0dfd41b62928190a0d70c843465069852a1a5c193506785920c2a832c3b50725418e2058798a0c3018c0d880d4a0bf186c346505d836604d282dc5e50ba141667c28310a0af006c7a050558bd21a32829c5230d19414617f80d4a09f08e42e8863b05653d160da8f44a09b180c825c5750ba1412626f84451f35411e2aa8432a08b0cbc1be50438bf60352820c0fb026d40fe3f48372a07b145c342503b884a408a7a2c2671e8940e62f185d0a06f10841c85035836a152a819c6050b6940c61f28094a05f0f0c03c502d8a4611ca815c673058d40a611e868ca04f00d41b850259e9a078a7fec7991ff9408e1338602a0431b243c585f2a03f0ce41cc501d85420b7a359c6b300e1406e211901986720e4a80bc0471e814056197837ea00f06c43794fbb8e5e1a12106c2431f760832800c5d70f5d3fd619c83b506e53fbe2f2868c9f733d3c2c04fa986720dca7abc0930d7a083278cc6850fd71cbc18947e9867e0cf431f47e784ce0c223f2c0451e811f861de86c68fbf126c1dc83968fb719cc2dc46ed80fe1bb23ecc05d1f511f460338f568d3f017c34f420b8106082a3e4c0e520011efe1238fee8f6f019c80346ef84961bba038c05900e1141633b85048a0319dc28044fd8cee13f22c2c6430b090576040815c83e301740f8409780fe025a106c0830419057e040815e82c302040b0437f80be0dfa049c07f01250f3604283cc86fb017c1be438380be0e0a1c0c05f070107d602e81f483e701740f9413180b604c21e5c08507950f3e04283ce812b01fc04a409980fe026222dc64508b5117e322845e88bb191422e44598c8a1162107c083041d0f4604283d08cc3190433045038cee140a27fc67709fd1ed633b8f1885a319e416842cf8cf20b3a332c6410cc9115e32284568b0f190c2c345818c8616022c1c6430b051ece0318fb88eef1f443bb47158fa21c5237cc7d10df11e863e887a08f5f1f843ef47538fc21d4a381c7e10e051b8e3f086e2802f1f2400b47998fb23fd234ec7d90d391d1e3ec87ae8e631f643a3472f8e621cba384c7310e111bf639886fc8dd31cc437446d58e621b523cbc7990f2d1de63cc87788edf1e643b747598f32)) (q (ReplayFast.packedGroup 6 0x22dc411867309ce16bc2d683bf233222ac4188c430862109c32788d70d3a1fbc42e81eb03ce018c0308057186e31d4096812906b20d3c7d8469d80c601840978c368c9f018c0309173186d01c645b8df9104619cc34984b500ae039444984f1073616bc2d69199115610f44188c430a222164216803b0c9e1fb440c882d105e01c47b7834f03de1ac43ba869d0ed2044486e464f906210f446b82010bae202c42e864f221a1e743cf87730f7212242c5860a901710f406580bb00c604bc7bb81ed1b96202c44e829504723cba418c8e3106122ae455882490b310f428884570eda1d9c3d187731ede21748868858912722dc6fc88230ce612d4014801908f6139c1b98f01111a221c447884d0fe2039406580bb00ce018c02b8019004e20840f681e903ca01ac10088910b52224c21385d722360d3c8c58ddb1b960e0414a8739046e4454666518b8256049c7d8511b8a223764860814322353c060338eff874a0eac7614e93805200641b94df9904619cc032806118c6208c032867300c6370403281431c5d208e8cb8df91046018c6fd81431cd537e64118061232e328a6f9d1971867019c0308ca3074a3c02414c06700c60e946f981431cc5209e21e8456904722dc033806300c230cc41491970956209c25b84bd104a20841e385af06ca20c42168822986730cc162918e986730cc7498201029e051c05d80cb00c636fc6d78df9053216bc77f4e93986622dc033806300c2462c61e8c310746155443b85ad1d25462e030918f028205141588c16986701940318061231630cc0a28c4ca31701940318147029e36b2782c2770631238e43081ed11c5212e425827710c1235e42c81ed11ad3bfe8c58f051dfd22de8cb88b6a33730d40a08c1aa317462c45a84d71115462e26084c511193c160338063088a12ba77fceff09a213344464eff9152135c44348ab915607b44274e9390aa07b44674df9819a032432b8548916f462c7828063116e37e2621c855119e07b441448b780ce22dc2408efe916f462c03088b71946018c0308c43028a317a45bd18b1d26018c03384ab104e214403781ed111616b445b4e9380c601940308e9318d6051c6e35199916e21440f68826a32f03340648546a31f018c8c79197028e053c6d85197a31e018c6ef81431c9d463e8c7806300c2465663e8145186d464669a9191183a018c0309193827a30da8c8c0631a6a463e0308c509a6b463c0a181491a69463e6a9813f1b611b3e0fa86cf0261463661f813d184d462e3398f84a313018463d5187828639428c2c06300c2460e6218c5f027a30aa8c0c06300c2310c15b8c8a9d9f3b3c2c58ee0a2ff21540e0884a8d3f1a7c7b74877911a070443b517d8286052469e517b916a070443d517984620a428bbc06700c601846ed8c7722eb050c7245173904e04bc40c4f8580c601846ee8c7b0286393274dc2011d351a7e3b9878e83e71a7c0f946d79f0a0c4a0aec0df034605ec27d90310dae05728b8c32f073e0df28b6c25103e53e9629284708d6710cc359875e8e9b010c8b6473780923e92380c021005200bc01a8f1108e91b7639b874a8d7b108c1c9422387e2082e19d83d682bb03e40bd815e81270f342f8878b0e99001616582230126057400280110d79024e36e86db0e021aec1058007012545be0548f2f0159058627d81608d7b090c35e4349869218fa8b6c0ed00ed45ae7ec8664a2d3064469380fd0609459e3e6879f0b0145963bd8180a09717748255163808a01e28afc44706e145762768f9aa2b714842b3504b86a61602806c3552181114e31584530b01369e1758da69b9306440c7804b01591d663ac87a49b4f178404887c50eae0fb2476c5ed014e08fa45cc01d201921d62ef82e704de08ba42fc08d0116412a42dc837228e23b443a885f10b644348a3915d11da21d442d85d722b61a4c3cf87b910120314061830b064a09a43054875a2ba1a4c8a3913d101221d466985b490eb44b4404915f018a21d4061808b011222e40978dc91b4e0b2c1858dd6a2c3318c73d83a11cf9457e8a381ed0ca20234043808b0bce174411f85cf0ada09a42f7858f0f5a1bf410148eda27a23b28aed147227a16ca3ddc7a10f75456e046808b0bde179c2e751599b9639d415b8e98a2af14640899140a2ab147c34c8feea27f043c22c512388561822794c56f0c863ca2669c4e7225d333e8918cd307b6333a891c3dd07be37ba7eac63d0565351e3498809018a030c18583269a8b1394897486d811a021c2f283fe90c71dbc22b48478a4e0ffa40ec5d10ba6178c301480d9aa6351c0bb8cb2901344b416288f31faa2074423886d22a62034062802d03ee0c6c8a885e70c9a023404582b10cc21f343cf8d451012175c2c1856d0ba12036062802d03ee44f4431913d06360ac40438089031a20346a2cd4522460b2c89f5153810e022c807483b89d211c240ecfd510760ac489682c511e621248a887fd0c9a0314043808b005a02240fb881d0cc21f4c37d85e7047e09a418d8203224644fc15b8d2f02ea05ec663513d810e022c145913ca2a30ac40438089031941b6043808920d9452604380892291453e28e84dd217145363c586c8a0af02e482b514b8036078a89fc087011244fc8914fd58442451a6a7c6411fa935160458d45229605dc0bd8d4ea2973514043808b195e) (ReplayFast.packedGroup 6 0x1a9421b422390c20e9442a827d0ce6004c1ec8415073621dc43e80610572018c60981a7019a015c60b80e9086e1d6c88b8799184a01fc1118c0490ef218403083a50026154c60b486190aa09f4009806710c2365443b85531ab121de0338061184621ec33980631a72069c20580e50736015c014801910ee1b2c3b2837107b210dc43ec6050b7521ee03280671ace091412782511ae636146cc831b0c2a0ad243bc0cd00ce01fc0428cb90446364a430c2b110a91ab6356866490bb019c03186390c6612ca42cc52d117d215613e806700c218c42368c1d1af60e946be484b8c7a18dc259455f8c96197a13ec27d0562019c2af884b1b2e0ebc6ca484b874e0e946cf455f80ce01844258c2284fb019c2af827d074e0e9476b427d9d9a0ebc765401390aa2164009827d074e0e941588ed690b3004c13e885500ce21641d782b11d95216603382b11d99215613e80130562157a3f9c51f06dd157e033806118ee31f41d18c7a892b17ac346427d892a004c030827d056231fa15ac0cb01760a6213ec01304fa12543f9839b0aba157c42a839d00c200a400c8859056a31d242cc68d0ce6178c2dd4855892a018400982b118f520c664e83df18211fce24a87f3002520be28591428fe7018403382b118ed12560338063092a0eac1d08df102863982318c39b1d251256009839b00ce00a400c8495056a3bfc76244958562004a243ce4d074a392219bce5d074a397a15ac46d06e509f613e88d283970e6c2dd4013802601840338c2300c634e40a18d5883930e6c038c02900320dc2009c013074a018c8be8d5c802701840e4801300e21394425401383920184615827d00c220c423d8061073630a424684950026453c417401380c20e6c4688c270812072c15a80130b1216da009c7f30026233a15ac06101d2305a0e5c06300c2304c0cd8c168027018460e82b917b2019460c806318262f5c02b82b5002630b414e8592839301840328c1900c6304c60e80cd00ae305c0a28c27025210241ce80e9117e0dec241848703920ae40e5807f010a30141118c24857301840328c19019602ec128824f048a30b460f8feb1835072e0cd86c91f560ae20e4c061185230743398bd900ca30645eb81cb03921e743e585850cbe236215cc12f03e907260e581c90c61004e7e0873d0706004c19b83351f6e0ae442642b58b1609447e0873d0706004c19b83351f6e0ae415a884d8cbe18c43e5484b985220c61d18c26905f309c749812884fb01842a687ef04fa309c2a682b10fde09f48c4482d8c7218cc25748298c3216ea0f8c24500ae1b247d5918b03e120962b7858084fb09f415888248fdb019c6ca427d8fde019c13e8d948c37148c85c427d8fde0e6c038806500c6015c0148019004e0e841d38d3d1ad236446cf882908d20dc40f185bb044217b4302868d0c36184c6ba8da11aba038c100824504fa105c0cd87ed1f4520a61cd83a11d263642412c7ef1afa1fbc41287ef1dae019c3f783a71d9520961cd807100ce13e42368820904737640a18e4690433b2c40cc3a11d891fbe3f78819075e0e6c03880cd019213dc2a48c328fdf20641d583af0fde0e6c038806700c620844148ff91bd6050c72e482190320ebc3f78063103e05240a190e6903f019c0318db7027e356240cc7ef00c2019c8cb8c9a901717b405384028fdf10bc47483a3074a1fbc34b86130736033406480610a8e328c06680c90a8e01c427b806100ca31ac652858b00ce018c4059181103212cc32c885c9033019c03286350c72169c42e480b8192032c18447ef873a0e9406680c900c21fbc2a38c94900314947f947ef87361fbc400807109f120061d18df28fdf0e8c6f9839b0d3a1fba3f8c7f1182e30140bb8c148fe31fc4604817b18891fc60be8175180d1a7601480190bd20dc2038c8b710461a7403847ef88d21a3234ec67300c20e6c0939177074a0e7463a846d1d25193e77f8c7680e301c405d88230ce6032c32784e70b5e16b414c869d22fe20644258e388d3b0194031869d10f6207c43e86b1825e1a9e0f68dc08d3b0194031869d22f607040978c431b811a7603280631c5e36c409791988c9f032403888230ce622dc033806500c6018402b87f110ee21347248e2f18a236c420482b701ca04ac0978e450fce394c12886a72231001e00a8007200907ae2ef858683cf0a2c195412980ce04a41d283ab1b1904a6033806118460e74610412780c601848c84071904619cc45b8071024e04a41d283ab00ce018c6ed8ec3027e11b46bd4129824e208c03884ed09c219cc426888b025e079c08f812883cf22340318801025b06e46d8412980c634d2093c8230ce601940308c63104601c427684e1024e2134094888a824f208c03884e10ce622dc0338061024e10bc096812910c216a442e837b18ed04a60978128825b22ec2d491988253208c339806300c230da093c8550d3a22d2038c8230ce6018401480191bf201c40948373024e2234454812d1199049e411812909e211ec0148019116e0dcc339812710420184412812d1059049e0f385890b52049c426842f10c1049e014801906e6019c031806100ae079461b8c7518ee049c204832f073a0e043f88887111e1cec1ac86a083cf00a400c837300ce018445588d703ce07b463a8c77073a22420f3c061109a04b61aa8c748253))) (q (q (ReplayFast.packedGroup 6 0x142c28b8b42a2731e84394512986ae430259cc50b0a2e144459c511b82d60c2416e50a5a14a1e922c6c5170f89130e1bd84c30cbe1f4c3d5858ca23315bc3248f24a22f1cbc7ee51158c8a44a2889c7710daa054a87fc12f0ee21b540a850fb8c921982873c04d01610d261a3834892a312e42658b8e845b3c7c116494f92a2439c4a7851312c1439e28a851b164d254628b85110a32254286ec04d0155431e4b3851b165d42260dd8f18862b1ba439781bb05d20b7c16c815505da422418a808f04d208fa852c76f08bd427e3258adca11f107c30e507b8bba07c283ad0c708bd2ee65dc84b7172d41ce16c81ad02d5417e052823ea06319542d350058cb2169a7fcc1b912753fce06883089ecf15647b3865e9fd70bbc6ca4fa3802622527c9c25f035a0c1a7bbc5d71d253cae2658f2b0cc93d6e31785029e8f112c01b4f3182aa420a795c5270f9a1da484f4f278cae12a2781c45d1e031dbc3d24ed79e56420a763c03d0dd93b1631c863309513b0e0d5810302d53a4e3d78e618f9a199272fc56f0bae3ee272ec42f10c1389e32b84e70951382e0f682c09bf300dc1548df7889a18fa6f9d0c10f9937c60758ffc9bdf3b1c63e4deb8226198a6dbcf7b2105369e7b386649b4313bc2b04d9f80aa100a6ccc367080536567ec8f129b270a2c4474d8d8bae1a126bdc7cd0cbd35d6372817e9ae706ec0bf4d679abe367c2a98da28d6703943594d598a4245a2002c2470009351628d8da68dff068437f4539881614e244ec2e51139036602e80d89a7b142c8a241618346058269cc417223133de06f903099cb00f483d4ca58bb2423a3dfc0e70f7d20ee28e883a911b101c4464c9d835e21f23f9c03d0fe5202e293880a83cf1a5c0f3486d8a3e21b264dc1b50fcd318628890dc98b3040c8394c458c823cc2621c1af021530ee3488d44986706bc78b4c2d84ba3c9a44dc5090a26226a003c58b000d308e13080d4983310b42ab4c1589d21582608c7cf0cc12f660e681f697af137c2384b838bbe437a5bbc20521be1bde3cf86f6926707340fd49278c5e115a471d0ff0b99236630691010cc907ce15082da800f001c0f948d7884a06d42a348d1924e0b841728932919f25bc1728aa6919b44e4713485590aa33dc70548bb8a3a11ca45bcb1b06a62d6a45acb8306ae2d62455c0ed20e922a60e781e2913b143c7c948938af200da448c5110996449a447c6970c39223619883db0795222e16f830a910f166c35e410b82160c1243ec41d0a8d21ee0818fc690ef17942bd83d50b9520a629088218d2a12523f7c1b106111fb61d483e5007e037c204832f0fda45c439d873d0e6a1d7c1ad84cd08651fb61d483e5007e037c25d84c106b6429421946a5897613042638b768d3b03c478146318d8e01e406083ef80420e4219bc5dd0b0107c6324856f22ce1982094c5dd1e4901c62c5916c8027018c3528071002604a41d383a51bed04a6031806118820e8c61f401380c6018403886a5002630c41d280631b75004e0098149025107262938194825301840388063025230fc3f788d2825301c441086a5073604a433983ef0d4a01c4094839b0fda3d6c346412980c607c41d083a51bdd01c6352806700e204a41d081c9066d0ad62918476825301c4009813d025101c6009813d002601c415a436f8a1610fc22b42b580c204fc62d41c9827a004a049c5d70c1101c6009813d0d4a10241d2839b10522084032806103923134604867306de0ad4627824500e20f641f883f718b20ccc2db85bb0d1a16243028613012631821f7c69d0b75072641488210c620fbc0e441cb8ce616ea0e4c4690ce60724047839b07fe1a740e543ef90522084318846907360fbc346867103961a5c81543ef805200641f783708d531aa43324861a1f6156a414c013027e20a242ac17d02ea3392414c8290282004a414c061002604f462e482180260fd6087812686df00a400c83f506dd207e13982e706311a9600986a51042043c40f48218026052435247ef8a9a1fba1b7c46906dd1fbe2a987ee8fe705f406d80948fdb00a400c851d0fe51a9603080670026018c61e813d18ad0576020815c886f06fc7e0427d8a46111423b412980ce018462a8c5b073a315a06cc07f048a0374365401381b2004c0338061025231dc63a839d18f507c6031806118760e7461f41298026036415880610252309a06cc27d075603640f882b10fd907c613e83ab03e109f606c801300ce3b0c1588d8c84471f4c33241f18026019c41040d9874a0e840098d91074a0e8400982b11d89004e1cd802900320dc442a82b1002501b60318061033e069c618401384460184613827d10aa19cc0098861044603640f88485034e147c20a839b00ca0ad421b8cbd07e235a46ba8d9b010a0ccc0364437873610541ec851f03e2069c33982b50d4a35d215ac829056907c60318d3c81b3088c430801300c603642428d3c81b3088c0098861082a215413e806500c610dc69e8d69034e036465e83f507e20fdc6cd8333056a35d4042806d848a080407180571f8201b439e81f1070600440f78fb6856b41ac82f82b481b30e6c33983d9007203643528d75105221dc83580651ad2032c05d8057056a0a4430a82211b420944376487788d23d1a352c0d9007201946b480570032009c12291130dd910de0308c268573) (ReplayFast.packedGroup 6 0xa941594fd99fb21982372c50f087e044c22c86e5113915660dd85150ab14b162e68c2d0b4d4b0e043808d08014b0686483f8a52b12bc94a84ac8047030c06283090045037607680ac800b037400252bf829204f461a52bd887e1172946c525251a00da949d29315ed472601b81672391471e2fe92ad0c39464e8e38a2a9a6b34d4628919318394aee33b867915514ae62fc85cc9bef19646fb52b78112022c16f529b811a4a6a95ac547193a4ace0da82daa563059c08a8192a55f14442ad429181a60a42956c25504b61732955c04900f147068e08e42a55309bc1034faf819e3eba953c2e113d94a960a18dde852303041484cf7807e33da951c2a105654a860378c92a53f063462c9298a53b06b4182529b867600da94cd2991abe30a40a18d3ea533317462081491b79317609e813f18b90d1e1a383d6a5070b9c941529798fa3a7c1008e82a49302f4924529588420e4a949cab305de2a1a749c6411d254a4606083d6861f39ac777830f1d654a3e29383d507f1121e2438c509aff35fc63e81491c9d4a3608b8167031d49e693c8d88a5170b8c1738a92a51317841175287867249fa942c999133a0bbc4d451c389b2470a941c26f0449487e90c921ea503045401b527f85460a9401b527d893a124431f51d9945a28942968a1ea3a7188c22b518798fe461c6f04ad59d761554722485991a621644634abba4fa134c8ec4ab995722aec56a84c915cd2ae68e984cf09962ae293ecb21171213245e25279a4f2379a93dcebd1d3e0c3c7275279827e3222581c4cd1605211e0538846a4ef0b8416852758a42431207fc0ff020218fa2b4c5270ad149ce90a83d6a4e32a141778ab09ab3041425746ff838e1bfa04dc0d501363562937c5d91a9d414617e9050a4db179c842c521210949ae04d8289047d49a62688b10956f49a42688ab6a4d32b2c2628ab49b2745146c94ab789762ada933c04d0159499634c856aa4c7136c2698b0aa27f10fc285913e96132c2426884bb161d2c265b384c516114986257905d0951497e3268a84a4bb02fc05e8308a4b70ce41ca5259a39e197a92bc12f1bbd3db621e8f6c9eef190c7bb51e18d2213942b551b38a4215aa89fd1e10fb91dd6285843d0ca604bc8d9848b02aa1dd40c78769227d4956904822ea4a71a54290868ca4a30b1419347eb8fd61e9a927c5ad175d4936290924b8d2213bc2b552498182152a923c43f08862d9a922c52508e5490e2638b8ea48312fc5b2523f8cb218fc449c577112548f61b18476a477111485c847709be48e602a8371246f00d40f142238446160a843c4bf210d48d626f90b8a467015481252318e061c9a917c44b0aee4642915c69724551afe35f8432a45b3c041b747318e621ad2111c7a3044548ae2f48f2ea4530b1c15951b38ca646ca913c653172946ce09791b2a44b1dbc1b74afb86ae2bea8d9d1b309fd2bee1aa8afaa4471e9c37e8f0aa44302dc3c48536a43f2e9c2858b788df31be4103521d8146072290dc7a122194866288850916dd1e4e3d08792a42f138485c52158a4e482a909c3551661447628484c1223a3c32908c2e71671483e09f8dd2a41b2ec47f38b9ea41717a41bb52098e121e9a903c4c906aa0dba3e1c7c30c19481637b8206a40709cc78791efa3de0c423ddc7bb0c1948060f6858ea3ff047c0ca51b3a366122a15fc12f0e220afa8dac4430a5a46d47f351fd86ae0dbc8fdcf010b0d47e625684af0842151a8fbc42b07cd2c0e26b84c116052c3626884bb161947be355872aa10f192c843422784de1a14799870905da47bc11351f584de3c2a46cc27711b147ce08381388f831f042ab469f8d3e155a8f8c2ed23df082484849ef84ee27ba8f6d1b31e1947ae21682710c19445e17381c1222e1a12114c209045147a6138860aa3cf10b48f2c27111b1478e1e483f89e630f2479851e19ef613fa3e0c7970f81477e221852d1edd433e16f90cf05b54776139860aa3b705540c74b3983820c62592cb3916493dd60b28f7496d710fc3da4b2596d6144c2848b2496d72c9c2868b6aa3b32de426a8b0aa3af13645bc51d584e2089a8e9cacd09aa2ad2011c089004647228e8d1bd05b1473e32686491501473627b8470a3971df428151c985b60b7404591bca38f130450e51c58112022c16e51c3898e136c5864eeda3863bb42aa8e58a38715442a78e54a383154c75851bf9cae3bac2a98eeea37b0a9c1548036a377034c060829494d3192c3268a68a37311142708470a36f055428151b58efe1ddc7b74f27888a3c9a8d9c7770efd46c602580a89ae714546b951af888613f28d6c52d14d93c9e2708f26974b2e94286850916952e965d28513168146ae8d58ba50a1e25ea8d5c5090a2a25d28d4c5230146469e1b58402927324e42848513168546962f48523214524e65a6850d174d24de49b850912713f4e3208fd2a34718ec16c51a1869a11da8cfc33b233b014c1b851918cb218fa8c5d18b0a2614544a9518b968a146c4bc5189a3122d3428d897ca313144c28a895aa30301540288476a15f05548574d9396de143459849618bd6364a4afc95f0a12143c4b0495f96d614544af517f8bde09a430e517b8bbe1eba431c8630f4945ce290916d82d60b7a4b8c51912e13e562938f94a2d317741ab9114a2cf13241aa845692e3142c2888970a28b)) (q (ReplayFast.packedGroup 6 0x3b0c69388d69e6f4ef46608f37220e32dc07880e9080e1a747a08cbf003a411c3af873d25d245c423d8ca7277f06cc09b53bd9e6e441c07484070aa610cc3af873d25d211f434e8cbea777180c661407b8e7a4ba423d807b0336066465390eb195101ee0ea805f010a101c07487990eb60ccc39e837f0b123f140748407197e411c9c591070c0a181c1e1807b19864ee605f80c10c0507561208243048a09246578cad03aa330a9dbc39d196e01241cd8078a76b0c6c65953ad865e32da8bcc25522f1001e65e82510b16105c0758607000e30147e28cbf19564e2c9d68762800f03ac1288201074a001a9d9c40919794ec60758cbca75f1e2c3b153ad8f1617d29d5c1b10276125c65f83a319794ea662c93a799524e960cc8caaa747162c19784170705164e2cc8592a7430ed44434ef7a742324c1d28ef6a7430e741d08ca0a73f0144091539d8bbe17745074cd989a613645b8480d99b220329cdcaf1155e0bbc540449994fa2bbc1778aac891f1264247863ea73327ec4f082ef13d936fe6dd854f1b7d4e5e7278c51028e36c29cacf1314f94e4e2b785909a63051c0a6814f1a614c0e5089302a723129c31f538f8a4e0fe2411c82318e936468838d909b374e3c6cd83df19794e3e1f283db19754e362d385b6a71710242aa83a308710dd602a8374886b10d43ae87490799268e16f81ad05b125760d7816c91ff18ec2e2888a91ef23fc0e081b911ed23fe4d181b711fd251e9c5895d09a2251a9c5c4c5097625129c4ca67154a0bbc56b5387954e29b41778adc924b2af417482e112494e160dd889ca32311148c853838e0e08aa9c0c08d011640e29bfc42d0ab54df621e84b908b14dee3f186e702fd4de621f93778226116286bcf131ef20b326a5c69521ad215642a8d4aa17713a485d481d81164adc31d8cdd10394dd627488ba9093220c42453738bce217a9b8c5ed1e5d44162ed9104a6df39140a18dd6a6db04fc6bc42bf8ca60afa9b2c0c501864d929b5c44309fd4da60bd8ce8a6cf407442d5365a03a0c1a40ec0c7018a0234045881ca03b022c044901ca1a313b486853638bd60dda6decdbd0ce636c256fc9770a2a2e9a49bc9370a2a143c56f5361883e0f5a9afd2a326bb01449a3535b8bae182a904c5df045e48242c053599ec20caa9abc2670b993c8e7918584a6ab0f4c2e55353a27a451a3d6c5d722151d662ee83ed0eb2161a357c6af0f594d462f790988e731ce4399534f8ade3ee29a6c64d1fb12dce26c8b72a69740141c585baa693179c2ba85cca68f086410e81e2a4031944900534584ee4d0e17793418cf20b84799533f9ab2498299ec4931e954cee8608d7aa673169c0ec90f4a04f007c81340b1809602c23ddc7bb0b0d4ace0d792b2a5b307b496c4c3d80b2016c02f8c3c838b154c0e246dd8a4205aa06ec331079a1b741ae40438086037299bd14f0a3a1374995c05308e1492e326866099bb15d49254cd999b24cac66e53358a4a11da5ebc44517ad4cce2fc907899b305f466e417582fa05d466c4007882e001a998c19d01d21b2a997c65103da4b4a996c52308f1381632285190f5d33ce702817b02ea33ca702cce102fa38126a1cd431959357e01080769a9732fc6a581771abd350e6a181771a993376677817519b94cae0bd8e00a203440430652a585620caa8cad195029e4a92994c699264f14742b54c35986a053c0a18dd2986b30d40a28c709b5700bc1b841db83b6087a2cec41d041507560ea859c989719742dd4c2f985e312c0a18daa8b2f165c31f4c2f829e05146175325820e04da991c01d26450b3e14f82cea5cf00cc0b552bf836604ea60dd2e7257e306a66dc0830102336a991c03306e14c862f39274a37f1a442b54eed9dda46fa12ec1d504ba07da98fc0fb1fa204d298ed2eb03fa041c98dc0cf02691d0620d83410731003e3a0837f001e00543ec4935838206e449a5319a6322ba40dc8940a63307040db897c8a8b096c7ff8544a08f0e8c8235317883210342ab5315883217da989c05b00ba0b02988c0fb02714c3e0d8813aa18714b4861530d854218fa985c51d0d2a3052984c51908bf044c22f51278c86449c310861f04f5444e889845ea60f10741eb53058c7a18dc2565303942e13345154a1189b2134c50853018bca436297fc52308054bf684785fb0b954bee2fd85cca5f3113425752f785ca1eba97ac28b25e71a5c19452f180aa4a6a430c2e510c14bbe2f590a2a5db06140b546c580b21b12975c1d903f545c6204848122e14ba6207833306f9077610f81dd0b954b9e0a481431a654b9674182b71d79461603380631b7a12147314d618aea42626a0c063230a4b946b081431a814b9609f81491b7d4b8e6eb84851d6d4b8628987aea5bf3b042c58eb6a5bb0f242e54c198a26306296dc1571fcd4b6614f82bc9e9f3d3c19b4f678a22132c7b35101a202198296bcc630b1631da86dd0db0b214b561df8476a5a70a7c17782bca573426410c91a2a133179c84c4d7385d235ca6d0c51f1b41492e2f192b88ad3029c2b4515b8a3e492a672c69922b5257e4b8895e81b7036c6724ca58a263292827c2a705b10ff6118904e87f70ff434583faa5a3011c7c8517b8c8645ea892c64322490a0e144828301a94b3e28686a2808b011403b52cd8f3e161a965c7230bed4b2613b8f32a58f) (ReplayFast.packedGroup 6 0x32b408381050066017c65c87d1077a301410083cc80bf00ac012800b06fe03540068cb5016a32b402f8cc3000e0f366588cb30636497202fc0b5195a0dfc08381050b260f3465786030c2a171c6588cbd19760804602805f19550f360818105001a32d4104800b11150dfe2d093a9080a03040068cb5016a32b402e81031952020405986c90d961e2c3a786f119860dfc20d8cb90b16001c65885f10c0a4ed414c437f820632a404080b3080a02d4656805d0d961d3c3788cbb1986101404080b300ba1b2c3a78fc10e7a1b243c583cf09f633042108cb9197a162c19985f106fe10ac1e643cf880a00cc00e83d1079e0ccc19883d9197232dc1da83708de310142118425083e32e466086ff1975003605a8cad00ba040c65480810166068400685a10de210142118425083e1b2c65c8cc119761d3c37fc4fb06660f42378c00d020e04142c98033001a1bc42d08103195202d46568105020e1e3402e800b0fb218fc2e286fe8fb312942a546f1801a16840818ca9010202cc0d080b5195a01740198105020e1e34365874f0de21b6c07a8cc10fb232ec27d8161059632bc2e2863f07a20ccc65c84a70a711f66654805d0b8e1bfe37f8cae8f1b1e346608415082232e465d87c98a72170c9c8478d8ebe4ecc65c475f894614e2378c00d0b42040c65481a1016a32b402e8081020e041405980b70de2330465e8409080e32e465d84a30b461d02378c40b1979003600685a19abe32f2006ccc3020632a40d080b5195a017404080b304a2165c05b8fc10f121cf42d0847b001a32e42c593a31a720e0c65b839b002a1f64955806f1809003623d810319520684251849b1982003465f45a1820632a404080b3034202d4656805d0b2e1b2c3a786c90f1600cc95f8cc10b42162c65c8741072a32ec1da8cbd09f6223465b45a181664c522cbc1050206106420b8413198232e465d8f630e81094600582510cb204ea128c107020a092e2ba863e833b002c09d86590b2d02ce0598241016b00c40fb40b3995a092c657824f196a1bc416a80330056009400e91bd0b42094466180310b8a02cc6609035089a37e4252810c816732b41258caf04a2330c2e38cbb049e32d437882d519520b241228cb1001600ac12085a1033a30146558cbd016a02cc07a855309f6058436f874f0f1a0f441e785370666441c23d8cb90766053c65f46f1995a0914658800b005609042d0824f196a009406a824b195e00c47b58289214d1686656824f196a0904005830b04a2330c20f8cbb084632e419984251982092c657824f196a02d407a82c905aa32a427d81610dbe1d3c1e841d9a0ce058203bc0590a9e102c6af87990eb61f2403b81d887df067c3af43bb8c3244d20eccd5f1976366c2038432839711ec09d400b8de2002c65e87df197203441d58cb720ca166c0ec8cc2801732f4005840b198206cc6538cab208e32f400584071976102c66087df1972072c65f83bb2679072e65e800b081633040d993ad194d01de1ec84b0801732ac2d08c05001632d40d88ca70fbe32e405e8145197e0eec363400b997a357c0e585a1180a32ac3ef8cb901a202f40058ca71e6e0eec24d807680173fb46568cbd1abe093c3ef8cb9001611ec1f78145197d168665585a1010232a40d590f08b433fb465692e90fbe32e40ec8cc30b3632f46af81cb1fda32b40cb86c1040232c465985a10c2a0ee43ed4d5f81d232aa0e5c5890fbe32e40e58c05077a1f7c65c80d1017a357c1c941cb8b121f7c65c8cbd1fda32b402e819701a24edc7db839321920ce465d8085220e16847fe860503954ede7f68cad25d3093c9748cb49f6f3edc2d0538ba0ca32da7dbc7df077232e23efccbd1fda32b402e819701a2033c2048fb7194e06c40d581b3196a32a46608cab049e02040748fc10e7a4e2c60283a50ebe18149db93c108fa32fc9e18cc327761f7a9e1d38b03b230129e0cfed195a3edc65381b1196a093c0cb81ab1952020465e8cab01d206cc660805d271630141d2875f0c0a3cdc0e5c1cb19654eee2c48602a76f3fb46568fb7194e06c465a824f032e06ac6548081197a32ac07481b3198201749c58c05074a1d7c30284091f821cf406880cf276d4e2e9dd938aa77b0e7482253bb997a10247db8ca7035632a404081971fda32b402e8cab01d206c465a824f1f821cf40d98cc101a2033c1cd875f0c0a0f1465f847d276f0e0469c858927753ede65581431f6e30129d6c14519554e2e05e86c6a5d306c48b8ccab21e3050c6534fb7817a3edc6555047828630121f7c0d1017a0eec03bc3ef00ed3fb60678bd89f6f051436383c5197d3cde2d086f19f4230120ecc1d90b4332fc0a78caa83b332ac0678143194e1bc465681fd03ea07dc2d0849103b11bc606881d50286329c070819700b206c465a8253035632a404086c90f1606cc66086f126291f7e1df93ad06fd1bc62c4858b0fbe32e2367c607197914e6211839883eb07dc01881388023101c19883cc801b14e465e400b834a016c15b800b1f823edc378801103e9002e005800d0d9d37c63038df09e6b050c09a8ca68ebf102c79a41d5881a32f20cec06101e203520cdc083049a3f0203dc7e921e1017e9db80e900be101c0428f371962075403d875f1f8206740cf819b033232d46608ca71952040c823938b1fda32fa823c6071986)))) (q (q (q (ReplayFast.packedGroup 6 0x418e3038e52a08f2e0c89c8fdc986730cc25747478bb21d1a7bfc29f1efd410e32290a8a0771a648d9502fa206198280ac43f228613fc08791da9ffb145c89446a58c8a1a927f6c355254134fe09784bb1a7d159629085649fc715bc9004fb785d6176c3514fb3898e495a7d5c2e925913dce17486a29dfb04bc666440f881e3bf27b5c5db23a93d8e5d8815713153d7e9b78c729e8f394c6f1814319013c7e32c84ae845f0bac048851b1e3e08ba79bc65716c70d1c31f4b0d89a62da2582c5d10b9609843014b0396062c3458284c516c52b5656a8ebc9e6b12bc07d92609e63096414a80bd21c13c6e7178dc10286318a6f6c25d21220b7c1318d5f835a0c2269cc6370ce9330e0ab82ce998315bc36f4cbf888a42e4238805306e200cc19c9260997b179479747c78cf20a7c3e34cbb8d260b146694cb9897e157a65bc4b7050132d65908b17097e2c3a659cef92071248e34b90cc8c2f1edc81d46118c2e184434649078d264942482c923120e0b84482492385ce0b8c4914cb185d60b944f54caf80ce4a1a656c64520e9323e64883dd191d32ae6678dec99530d141c84ca7803e00c40914c99823604544494c6b80a640fa633c67925ed301625883c6973f0bbc55e4b7388223f8a5b3c051009a064a446c6a3108f189c2c0410182023d1a357d2d90d5e48023f0c5e721b11f7e17290ad11391f6e07e816a8fb3012c05547c9854a04e23dfc34507291d563aa87a120951ede34a90cc8f334c64727478d806a087c13088768f13011c03c475fa4aa160a3a7c67905ca3f4a3a3c42d0c111c36291920a8e1717a434a8f1a8dff31ac2a98c668deb17e46b046f18bfa410a36fc357066d0dae1b582b48db7189c79246d98aea008400f85a703ee097406988e28d9f1a2420146cb8cca054436987d48d8b193453846c38bae2eaa360d1ef0c151a9628c86a48d770e2c27184aa8d4b044c85445a18d4a168426984d916c517c62698b728b4714b488e45a18d4a2e4c35284cd16cd165e2968b9e894b2eec2eb8bc2882706bc182440f9dee0eac64c43d18926108477d43cfa32a4e5a116c2eb0bc2024428d822c879b0d9499643838c6618dc10c82551e620b7a1bfc4b905010b2e29291cc850310f41ab851708ad099631a811f266a096e1a6858684af0b9c8bd42558bce08642e842518d0e0fe2107c6770c8a44fa0ecc5ed108d06a620581a90f310756077804d015a3ed42938fdb21460a520afc0fd25d9002620580df07ba13ec0af86df0db61d3c35d83cb001202520e5c689032906760d6818c833303a483141618c06107c2e8410387a603d62f29078816f0fc488f405f86720e42005c2ab00f5001e02f8c05000e002c79a8caa816b0a2c7b980b3804e00640f140778e8e1c2a02fc05f194e4eb47e28cbe80e30124817405f800e002c09a401588120e7480a400d86724e82003c007194e00740068c05195605147af8cbe801b45c4003c0b301ea00cc0818105020e32a4040800d00ee001c661825b04ce09841328cb1196a32bc65693b105960174128801519721d7c66087c9197605842088fb2802b00340038cc304ca32b412d8cb1016601749d88077020632a4040801527661b0a00ac00d000e330c133810304c232a465a8caf0596099400a400780ee00340818ca90102041c08280b3000e32c412b805f016a01c47aa8cb880e332b402e841700e102d600680071962095c656805d00ee040c65480810166017c2cb80718b421b0a02fc103195200340038cb104b232d412a8caf0596095c00accad038e02cc37a820e800f001c6568105020e00c40ce81fa800f003405f801d002a08040038c050f6e32e200ad3b1001a017c6608419002a30140038cb9017e1f8200ac07700ba040c654808101663f0439e86c91f56002c05a8cb90b1601c400a81cb070502d603b810319520204059800d01a6041c0828033016a0e6c3e840b58d821b142c4803b2715017e0ea805d276201dc0068103195202040838105016600cc364870f1f56017c65a8cab0d9e1efa02fc0d304be32bc0e3807100be32e203bc103274d017e2518f5507310036655805f198607540818ca90332003402f8cc300560094005837f01aa035c05a8cad00ba020405980b6801b076465c800d19760dfc0818ca90102041405980330b121d041c9849b1ec60e6c83283bd197e330465b8cbd00ee30120ecc05f198600ac012800b06fe035406b80b5195a01740818ca9010202cc2c584171956066405bc6c90f1617da007c7890a75003602f8cc3082600ac012800b06fe035406b800d196a02d4656805d020632a40408105016603d40078cb9016e3d8c1858cc10592068c7d98160816f017c661841300560094005837f01aa035c0068cb5016a32b40818ca9016603d405b854b1981003e02f8cc3016a32b42c5800e80bf002c0068cb50206041c082805f11fe18fa02fc37f079a180c302800b020604140068cb503b232ec02f802b004a035406b8ca9016603d4185830905920c347b98cb105021c3436c81611982129481a43cd8016040c0828107001a32d40ec8cbb0b12168c0078cb883b3171c445400f80be00ac012800b06fe035406b800d196a02d46568103195202cc07a840f016e33049d293ab001d02de02e8081034602dc36d81d880bf00ac012800b06fe03540068cb5016a) (ReplayFast.packedGroup 6 0x203c09186dd0a3e044c0558d2e87eb032c05d806500c601848c784e308b60fd445e812f1b8230dc1008dcb052a08dc1df89d1199a37746ec83e5113d116e0938699019602ec2ae832b226a1a321fac4b51e261f343b484e909c60e6c09380cb01760194031806107ea04bc6e08c3704020efc6e58ce51bba376414a823713a233341f2880287eb1f5436987cd0ed2018c45383f51a7e116c8bb4d3f825637840cf815088b715340318061230e105422d47758a561dd244cc4bb104d15960938565101e018c0128019182a22b409181131a7d225e13b935a9007225c44c92d910054a862a188591a81049e093902b25414ece344861ca543049c03180612542483e15892989aef483c6bb4d33829a051c69952a1824e018c03082b125424ec23c3cc4f1b5e051c721453788120df222dc82f0a6e1e1c39e904506fa110422d53b180c6018469893af9862050460b53a3823e4df2967c5e70d193ba633b92ce9bd33ba46f448478bae211c34252e5884e3ec2881c5dd22053d3e2ee856f1e9d4566170923c90ff4b946ef412790fe22bc8ac8127021e21a43268663118d45668ac88ee9b2b134c457487f9f46456443f80cd0192018c03083cf024e45dc26f84e9023e234c0e08db11b2a22f42428549230d365603188d3038236c403083cf096a45dc0328f1b1b2a21469d1865f0faa1e5c42887f9090a3e5a6cac12f056e20141748d94a66b047c7ea93349047018c0308822a2b345647d153ad8caa19d28acc0cb0b5e02ec14c887f01920194031830911d221a4419827722b14eae9a39090a7531a5430e4c158a3a30529d3c50f18cd037606e9082a74b3ba46f350bb8a3a42ea72fc6431cbd4e8e325864d10a14e8617182e512214e5e02a9070a727172c2e8826103b54df62928478a247176489152d98a32044c9be513185de4b6489890faa723106c1a34ce380fe0214671538b85b20c129bfca3f04de2bd297ed2490ac517d697e93af081a092430385f4a6f709bc13b8a3ca6f3190c3228b7ea3cf192c8f348f584ee09cc47a536f89d24db628e8478a67b3c4423b533b827a35da757c48108fe3aba774cee9090a11fc7734ee99dd2120477753379dca3b9c68d8e951dd54cb623e8dda841f0b941075063847e37d6343856a85f703ac30382fa999f418c71c4cab999e32ac66883e51be927462f68f3c934f27444c88273134d4c6e212854aa5fb10343038438a4434884582520384aa107c84c50c78cf22aca856c5e70afa085c2e6507d828e38ca834d36d18e53a7610c900e9d2b465483e90129be3480c4974d7d8a5a2c3a68ad0c70a32145c4ac4169881a37c206dcb89099a2f12002cd7d25fa4a8c99b81691c4203e404082b3225a0a940028e9d1f6a44443de8d151d2a3a040e3805d01b604d4196c0cf017a06c48348fae81b700f4031822103c249fc19680170d72036c726400585660a9499b80051f8e3aea002c2b3054a35f497e92a3266e05a471090ad265a34540bd80051d2a4c6c88750ad85660a9499b8d7d03c204d405e8f4121594cb697e804d265a02a299bcd7d1bba04f472652fd9afa393497e813d1bb94bf697e92a300ea05c40c652fd9c9a4bf46be529da53a0632999d2a306054cb66be80ed21594bf60a48c7aa15b31ec0a48e4c9ae735cc28a90aca14b145c1ab90a50dbd4bde174937a9bcb11f423f8de4a5db4bb45a985e114654bb62ef85dd14193ca62ee8f28a5d332a42d346e58372133437251378c86175c633505985de416499750a9a47a44dc997420f887e055c33c820f215215443ef471985de1c6491e52d1885a1832964c4cb105d36ae00d8daaa2cf25f426589688d5b1ab48b346ed81be1bb295acc1f028e34da950cd310296304e0a28c12a50f17642eb8b54a4c7492c52852218c0241e2257c4b1068e12ba7fac0551fe9104604084fb08224882901d20312811bb61ee86eca4af111486946ed880e1bb2844c515211149561778f18a4a32f544ea827715ed48f617782cea4070bbc49051fd9d763a643038ec0a3df35e4722813d1bad093e2e4863e849b093c1268e6e821304240b751e78c9a29b28eec52320a9194e3298a86a3ab176c8ee4ffd8bba3ff28e6c50b26f1459e2889166a38f19249c9508b8bc64bf20d0c515211500160d0800480230f6c00845658d3215928cac40927793e361198f8ca2e3148c91e50d18a464342011c02f0045450e28f8ef49b431a446d0513f8bc64cca66dc07f19b544e6222933682e306ac0b8477589761dd27bac6971ee944a603092d0883b107495a511f85ce480a88ec5e123cd130e32584c2a00717748fe4c5d82823172011c01b00453e462f191c69613498c5844ef78a3e400a1f4c51307d13bd634c85669de7153c75d4c238b9617442118c22992f01447c841d5846e0752128c51f04a215aa648c1ad21f132360d780fd030e05aa18fc31f0d19103e2078ef7074e0e8c1cf8c90881f103c64683ad0752325a646cef3075e3232207c40f1de9193e3278ecaa20f098c0fe51038a260d5c265933a9b4f13646d38f969be737cc33250f18a264dfa65fc4e1197d41d62f5906ea0bf194c1bd856f03da16427e7c65125b10b5e2f682d720be46f2443c3b9110d157e7e7855ea0cf14945eb41799fce05e48614f67887a192c26585110cbe3d9c3e687cb0ed21dcc9be813d0915)) (q (ReplayFast.packedGroup 6 0xa0a009c01310620f6c1f28c0e9287047c9be88bb00aa457a477c11f25451b5e17781c10dae3dfa474c1b109652396875818e918f047c46348dd8c7218f497448d3835a063a463c63d2451230e7d3816a917f2e0c1379222917b06dc823400380064cf2459c003192d22be0018c22915b000c64842d780060b5a450c0031965040600181009127000c449489f800648fa44ac00319311bc600186f080f7000c03d400b8006002a434c00325e121960018df890bb000c8e8428380060a0a42cc0032391214e001928c90a3000c94d484f80064142419c00324fd026e001809a9047000c8de481380063dd2403c00321f11fe60018f4481ab000c06a4037800600da3fac0031e211d0e29087b68e7f09dc39ac2e9036e0c6237fc0cd21311b0616392a28abf14b42af46a786ae250a331cf4b0b4d0cde28b8357220618843118863066d16467fe8d7a8ad30d34405435b89a60d6a2b2c3c9227d115e053856903260f248db4437a27e16da204c57525890fd6293930087771e84315858287031f1c2bf836e82b719346a7415982b2056c7d8435b9ffa398219ac1b725ed0b0e3248d4e852f0b8472f42818cee2c4211ec219234609520f2c2a7043a0b620aed2ad01de0a5a096c33b06e1049e31f80cd80063be2064c11302fd02ee13b86c081671b7c780828080db0d5c55a40678bc61872032c6771e59018e1b1871680c3121474a40578006046c94040298aea179c2e98c2d2061004e6478c0c8007049c00182c500262254014812700061a4c66985ad00ca018c03091991e3500a67d18869025e000c2d688e51066019403186a6804f08ec0ca4025865e0d6a00cc43d2085000e0018832802b3b34741858b1dbd003e2ee8ee880073e8c00a800f0166234c65c87d50f2e1b4c25f847b0006009c00c84f310a6018c09785651bbd006628388d3019a032405d80630052009400c85230a4a02ac1eb816b100e214c0dc8f97025e46140a88cc71b7236942ad846902ba33ca013ccb90faa1e5c3e58773097e14b42218f971ede3d9c3fc8525109d0056007847b000602cc46980cd0192018c43284c1025e230c2a1852d1bf613cc2358d40801f23bc00180b311a622fc434864d188a1f343ea87690efa1e5c007852b0586137c45788c709b2473440985271142400c46e400f89b2141c7b48f971026149c29288a1115e231c21f836f07b613f2001c0b311a6003c03681e5266a2f5c03384b500c645dc00188650ff2214409640038166003c03681e5266a208c8bb832f11a62f5c7c2840900c601940308f1b08a20e6c02b81ed03d2005439d873d0d6e1cd401383d906b6000c0358c3718a204ac21b40278176006405588d3019a032400c802703c60884809854919de154c68b41e580da018c03083bf079d036696687cc80cf019c03083c680db003c0368bd701660ac406480cd254101b600780b311a60334064806300c20ac41df90b90a8601b494c85511a8101b606480cd0a8621649d88e6a801f02cc03684f3016601b42d0800f00c60184012801902464a62065cc5118fe154c63d406d801e02cc469839b004a006423d81e502460cd415983f5019601b406c806300c204f461f40d980c2316a036c0250032048c03083bb18be102c03680d90ff2044c42740d980ca018462680631862019c62b81270032009c15b81ed18a60e0418e831b0e861a3462780d9181208f40f143bb8aa63502065c3f502920fd422b800f03ca018c09380250032048c19a82b307ea02ec0658201027e0eec6d7445780ca018c09f8dac87eb003c0f28063004a00640918335056602cc469806500c20fd422b82011a8216442a9917c8b23049c06580bb1aa20eee1dd906a88af35b46a685531ad10fd660b8c2b0aa6309a19ac06700c6212a0f2c52b001e02cc46988131b4e23ba007c0b307ea13cc23d84b511a60e6c033806500c6018444f885d11de21a44578f130c9a14443e687d30f961f543b487ab0e221e5c0f285ef262e401447281ed1166164422b8dad1c6a156c626812b066a04fc39f8663001d115e032806108ae050c37f445780ca018c6e385531b85079678987cb0e221f4c35587ab0df61f343be87690a2219343fa806700c6015c45681e903da07944728659096616ac21d88dd11d2115c22c88c70bae0d641a7935b02224054298860901d614bc7d848ad8ed2019c03188b32402239432c84b3087622b422c48b380ca0184315862d08b20b0409e813f189922b60328063040a04fc0a48dac914f179c2e6489f8166465a407c31d0d1920162f490a285f30a7c0f482f905790cd68ca8537066a115a1fac06300c20f3c05988d30aca136426688ac8167049c34c83f501661254093828b0196032405d80190a42147c05592f51d3a0c2a1fac3f510d1200e269811321491b7634c832a88b709c488043f588b614ac1fa84b509c613a4477864d1e261f2c3b988bf1eda22ba1fac3f50dba365447746dda652049a1fac3f50acb018c030920e88b70fd4093869908b60b0c36e856511791b76161806300c222fc263920e88b712d427184e908b63c4c3e687690dba229c0938ce5100a473445946dd896a3c4c3e6876909d2138c0938699025e0efc6728567019a02ec03180290032147c1eb8803015632aa22dc4e3117a04bc27488ad024e1a6406480bb00c6009400c8ce50ace) (ReplayFast.packedGroup 6 0xf1a9e1c96b0a1e2e2a8ebc4d323ad34be292811f1a5d4f0631b93bf89f2488a567c7cd0ed22b3c49d53bd8a4e029c0f092b1101607640ef8850a7771d348b1819495c33e7412e9090959f2b3c8e68ae0a72f080474c52c7901621440ec4a8b823e4e5c99a49e585c20b9c4f249f193e20b8c5454ecd8cb2111426e8ecc9ff343ac988818e9aff4c446bf491585d20b8448a4ae5a58e06dc7fc8ae486d718f41b54c918bd232426bdd01d1af51b5e17086d68e3b197438e50a985c242a219bc4cb066d44c632491308ca7192c32946db8c3e1b6a0e2c0e903894a6e836929a99c7020467153798c824de28b8c44722e13cae2888f2a911b190c44647df8cf21f7a357c6510d5d0c5628a8314997f195c65f475f8bbe1d7a47fc26711fd05a612481689027207440946db8cf61b6a0ccc19f033100260d18008838b067c0e2485da38a2172963c93b038225e2546d311258e04e24f3c9e713e60b8c54649e785ce0b844f34a4394860b9448b4931a77624c417589f0a7770b9c1748908a347468c4a082eb13f54ede31a88dca76b17ac6a553b193060ba4577539f8cb20e2c22284df24c120ee5d4883aa6eb299428d8920a6d3250428d8ac8a67f096c99a4c2ba03a0a8495181191855468615891a10b0d4cf6497850f15514cae657889e95bf2b7c284850f12f93de67bc82d0a653143c6a753018a1214544b952e98c7a45c41b55243923a143c537523d80660e3491e436b854637841b5883297530da41b08de10fea4dd2495c471125611e24f4c38b0cb2111479a90be9257111c6f04457869a115a486c90d12560bac4f4490d85c60b944864b7d96fa20bc5d4513589b2490a899c5252265231e274903b118d0a6e11b829aa20704e49888449117535666ac863e936744d428d910291fb2d7c28d898a91f326cc47c850d11f926ce28d850f136543e687c92e8a5ef192c3268a6aa5e3375c0a38c72a5d32cb428d8964a5c3137c85f52d9a63201867288e4d19de391c72480611b614b160d687e6a55b0da40288478a0a342444d183089bfb19741634d4383e642440b2821b01a92dc62f58f74951f18e425941759a8605d49b48dfc92c74144547495392a6258a4a8c95116e144ce08f92349ecf134c5c04f4589a62e124b1cf4512c524f67b391331275243e956890f05ce24f2956c2e905d627da953c2eb13d94a862929280a537047c99a928d85664a2e1b4836110654a0632c838b09be111479a9234a4ff299428b8a66a4af2b241778aa0a4832d5428b8b80a47f0cb419381b5096548f62259260a44718f499f51d194f2132c53351c980ae20cc15951bda5164a9c4fd49d9836a06c425549d793b20b9c17089d693b3290c17189d8a36f46dc4b4851712b546de28c851b1661254e28c851712a5468e17491a28d8303f436051a385ce244a2fac0eb0be946660288036a32f0acc8c7cfa7273d461617f90909f630d5c56448fb91f614647d8517783763f728b2c5151299414e2f69052a2bf49242b34f639ec62ac2766d14f1d9a0e3479a513592e614344a9513385d627d2881c50f167543e628c851712ad42e62f5823f10524372828c2e105ce27a280ac0fb277d03fe07f81229fd70134028819496eb134c26c8b7491f726c428d88fa9f63145c47c4df58d1637d27d1c0cf017a0a527c3c4cb09722cca7c2c90305d226a27bfc67915493dd686e823e9edf14b45df4f6d898e134c5b24f6785ce0ba44864a8f93ea0b8c5474ef98bba4b824f1c5df0d4524164828ef905ca0bac4f14f4b806a00840f14f458a362ca2796ca3b05c62aba0eec1dd0b9d3c46372899c96e349045b84f019f4e113a77ed0eb03e537860908de09df30ba44824ee980ae06526bac2e9036e35d2766d1391d993b7e99584729d9b0dc492b4b0d898e2c32730c4c709b22e5272fc0fd02dd157e284855e9a9b19e46a64e3589b2131c5c84df986be0fe2117c5e1045d378608c80368353091c0d44ddd8376157a6ecc2e91c09370e225889e9b7303f40914da5837243c26cac79f221935ee15081e1216a059c37f4cb986ae161a587c71d1641249626e92568e3b295432685bb0e3a2c3c1408b19129a32e44928d6d162e14546a786970bba47745804d6d8a3a1eda1c0c43f070132ce2bf87c6924b2c2c269894d161619346bd8769239a2c4238eca55161e249454a894d157a35b491e871d0f9e32ca6b6c1571621350628f856a961f2c3c2dd8d411ad31a5c6224d418b762c3c6a08a550c9a0a0454a8b1916162aec58b85110cbe1f346a68a010d2e0cdc9b88b009a9b0b8c8bd4d41961e16ec2908922961f2a2452a8b0f1a81231e08f88c711752c3e54a8abd161e2c5c26c82e103823faa587ca951a9a131c5874d4d853e44cc0978b0f9f0e2c3a6a0ca55151216ec3268281152a2c645858abd05c21d0c55d8b171e2614443e68fd30e3645ec2ee82cf14022c040aa8d3f814e149c0c84d2f918e11ca679c69b1e5d32e654a82e51299115e2938456996719843268a54973f17fc30080d4951332a45238ca9173e2a22654ca9505de295264ccde71912050c72b46638cc641e264bd22317053246147861c991f024477e4c5f884232a262bc5151a9d311629290cc8abf12fc2af4c3fa2ca140a615c445113d309e23b8c238892111c607c1e11813077c01b423b832a013c11d483182ca))) (q (q (ReplayFast.packedGroup 6 0x9c32b85a90d2e3e64190828b232e451c31e82a108c23d2c21b44619f7a241a21bc28b0d2e02d41c9923e864343d411d428f85660c9c0da84f9260908ee11d828f0a520c82147c23b004e1a5c0bd828f01a20c9c87092a300a230ac2db428f847605ec0138445051e0a2c8a382870d2e035421b92a30566444431b923f08c205ec159863b2546444481c446b80aa32ba230ccdd219110de11d817b05160a1c147914701aa0cb41e7846b06431864851423b8d2e05ec19541d5855a31aa0bdc1d50642149c402817a83ab118419081d5086e0db4835811f04750756162802710120c8423081d50b761ef467241d588c20b14013832101f213e455d85bb05620a1c30c81d5253d03e62228800801303e4004475f81221d7a45dc1af09551f86175809125111ef629f853d01690c8623087bd05620aac19082c5004e16dc2dd828b0c3218548518fa70fc2477438584f915762bfc31c900509424a623f0c5bb05163e9c30a85b70cb21ef491c87e1117615d42d347e1a17e2bfc31c87e120092bfe32c863f0b2a498246eceeb07563b9245dc595091d1f86294849f0ac5198e32c8f5d1e69167e19c8f5888c30b142dd84610e161a5c8ee84f90bd21a342db82ab004e0ca4447859f0b36235c2268fc70955183e2ba84f488c3009c16282ab08c1167e3458593111d13d66fb8dc3006d11862db85bb0cb244fc2ba869721162d8a009ccab002604fc6cd8d911b1d0d2e2ba919081cb00cc1b940278f12039423083f5004d0a5683693c72669009e0728461004e0b1485886dd04b21484349834b0d1a08e414a402781ca118427a84f10a4a1a4c162811f0d1a4cd402a802721e913d623082c527d511a62a08d7d194637ec09f8da288c30d2c2dd4395963a2bfc2168b1486970d2c072839508c211a490a836c88d310dc162906d278e4d8c91c446181ca13d427b91a5105248e21cac34b0d2e03942308469023e0e54239446986961a5c82a836c88c30d2c07284378a4a149c1b6434b8d2e433407285250a4213c41a580e50a4a14845818697086e4a8c15986370cea37ba21bc34b01ca1a2c34b811502360cac0f3861526710d2e0728525058a0ac415585b70696103c2ca859f0b3618fc1a289611e010d2e16280e5161e3bf42928521039b2c0c94c40e58f120d2c34b80e5058a2c2415881cd096a32d428e88bb08f20e56223805523ba0dc20e6c0e505560d2c34b82c51612073486685b70a4611941ca9238839b2c2407282b1058a0d2c34b843708ee11e4346869708c207346bb44618c1e13dc31c86350b6e4e3446e84210acd10de07282b116120b1428e84f708ea112409c84f725310e562c98960852b457c14a434b81ca05ee16285ba81cb1e24072410980aa023419d93e881cb2c240728697219a04242378469056618dc15282a30cea21a421b410981ca2c242f18d4b021213dc7ea812103ce16dc4548cdc82132c2407286970bc6352c2d48a8d03ce3d2c1ca81090cea103c7a48d7d230d04262f191dd219a199c230846b25460acc31d8f912726076c97d83d681cb2c2407285bb0b6a4eb408484690fc103962dd8b0901ca16d4084c6930caa4eb49ed8f3081cb2c2411085e703be078486a85bb0b6a1a4c86c857526e619549d693db27da11849f4863f08d60424331859b0696171c87a85411f6a00143278d7d1d923a1463f8e971a2e388c6c0803b01ca05ec7ab538d8c1e4e329fad3f518c54fc62a58560a7d72a341e751c380aa0dc257ec58b15f932d68e18cb4a7d320cc9f453ad8d264eb28e1d1c327d53f567ea8474a31f36e416f4f399d06051c6e04b098f123ce434b918f058a0ac427a8b0927e23ce48c782c5161213d415893f722223bf494c53f799ba16da8c7c6970bc6079c1958615231e4a8c15991110c76173299cc8a927e53f5e349903126723f5c19253f59cfa0e947404efda61e3bf279ccf390b7616d416285750caa4a8c02880fe82c305849f9c5cd0b9e023406653f1a7e20ca287ac2c50d260caa79cc5bb058a1a4c87a86750c6a18dc3198f38a1eb0b1454686931e62199c16281e10b6a15d407f8d349bdf37bc5874d779fae43d4194405380a60dca6b5cd6b040235da6b5cd6b027e37129f8d30f25314fbe11982dea7bf4f7c7265237a46e0dca9f6c7bd1f3a0c9277fc0330042048a107c645041d35f65888d7d162d20665858b191602400c5884809a03a2022327c64f1dfe206463d53c788da0d8c9e353eb89ae13145c94ed1890a3b429edd01d05424a8c2bb93da8b2f165c5e145798c760d2a2bbc63b0aee15e49f4cde105654f9e0978a80a7cb2f140dc898c94ef04bc53b53e388522d722cbc59717613bfe77f839d18e93ef60698fbc8f831f0430653e1810e02341fd53df8756391a79fc2b300a23cfa9eec789079d4f6e231863e8777175c32282eb1f6e0eec35253d9a32e0a84798c32b1e620c9a9ebc51d09de111491a865723720ed479a53d582264f4e2b790a49217242c28d8a02959b2b0c1ab8acca7a313642698acca79f299c28c892094870ba44904915922a290a446c6610f9a1f3c3cf888c87031da41c0482f89964aba22bc82f06de043c22b406d86a601b2593c2ef0e4925e65d1850f12f12c8e59384bf16450a9e1538215279b0b7c4d187da9f7f06bc7df53cba6de4f260ef8ba8a78f0dac15953c5870a) (ReplayFast.packedGroup 6 0x14947a749a79dc6269a161c2c31d253fce2f3828e8b2b165441642c3858617c27f7c0b9018a0a648a944c7898e464a7f2c0751ec208fa7ebc7e906e93f5617490889dc74dec579937b1dc53ea61e980d49ebb176c4bc4f5985420b7c4d188c29eaf41b408f8c2706d20d846044f4f9f4e3c260ca9267017a0c140c7429b809a0a6a5a2cb490bb22d12697c8c7004d1c661708718852b0b1c14a8d2e9e0719440f690db17053c06326829f22752f1e5ab85dd178d3b8e13889f8958b17642eb8ac49d9317ac142861c96832d044ba850d12b12d0628d850f16812ee60dc87d50f2e43c2412c8251d921e725bfcbb916fd377610490d6953b0e6c0134a6f86ae3d3a530c5dd0bae2982535c5dd0bae2a72526c1e103be4fa250dc93f149a29cc48e8a6f1bba29aa263c4d9098e286a764c7111f9d2a460ab90a8944f3e9c99c497984e240ba49fd30112f1013e0ca804f031d24b6496893f05ca2a422dec5bd144d3a5e10c93cc8fbf143c3ef4e5ba4361a8a0b0c3a102c1395626f8445251a11d26d7c6390af60dc423b4d51a2fa4632627cb4b14c62cd48da8b40925b0ba4170892c983717342e7857b07ad2ede60d8d51189e04fc6d74b49976e17745a44e358de217322f0d39d0bc1388e310827a9bdf15bc2c74dc3884a2c125b2c4fd235e2cf621f8b64944f2edc2ed8a26809f013c59e4db3838206dc4bd484d8c82134c21f884c9b472a4c17289408bc32d542f08a3496bb19dc5d94aff95fe2d744fc4d9b8c864d3a5aecaff16b936462f48d8f86ca4bfa6c5ca93053e29426bbc3571e061b7a68bc6610f9a345c6a74d4798b2433c0d882da9a2f45ec2eb8a3e921f44644874c8da56632348674cb58a2e45a21afc0a706be2742658c14d18dd32b6656814f028a30e2656cc53028e36ca655c6370716488a645c65909be0e2c911834a990b38d43d69134979711b45144a339be2143c571933d05de29c24f5cba1025e2a1a143c287147a175c5194949829236224a2cbcb13d50e9e6be83a68d4f2514353894894533bfc02945bd8bbe175c51443ad824223721d3cd8b1cb2052464543a18afa16f21cfc3a7073e0e821d3cee319060e9c772439f875a0e7c6424ca789320d549c445bd819a16f404593f2967b329c0ca4b3b967a446459d4ca7815a02f41824ca386be17949474c2b9766142c5c44bcb85c60b9c5484b6383822bba594c0d31fe5281e9068bc293d727ac17089f88af318f42bc49f1940e2ca45e544538f8a32b488a87a308a51ef65558ae905de29e22dec0cd0b8a16f406287bc93cb27944f84b5d85d224425a9c67714e1284e50985dd0bbe280a594c5d70bba2d72509ca130bc22ca25a8c15b14f9253e2838fef129d0e56784839496134bc475e4aff85d60b9c49f4a31837206dc5734a078bb2175c5a948dd8fea20ea449c8dd19111e3615088330f1a224a13dc64304f507761c986bd2192034c0ee48e9a7be31421d0cc8907423b9a44fce3b1cb6181c72a48938c7616e441948199fca2eaa404c6370c7a06d4474480197662d845e7900317111ef62bd93f31ea6180a2dcc3d520b508b65ac822d130d11860b28288886f19e4556438d871a176c2ec85d7140d0e361c68a310bc22d421c6c5dd0bbe282a144c2ff03e50a1e2ed85df179505ee5e28bb30a5a2e8205ac4ad077212ca017d1cf0cc1009e3c4817b016a079c013901d1a8e16ea013c02f004e16ec05a817b0cae076c01a80330042112c2da889f11260e341508fd70cae43d4483843705121fe447441db83be07848e440b583b605ec05a86970655076e8a380b51e9600bc0bd81db0566015c0e9811b115211820edc0b5054218f4143863703b618ec230c6150c32173205ac0b5005e05ec01384610566046c0f1923703a616ec349912f096a123c3278cbd1031118615282a1055e0a8c0f1804d08c111ae8348dd688c300bc2dd929d120d02d6017817b151500be017869902f602d41954123854a04d205ac123051600bc013817b016a1a64193919705420abc870832d1a6902d634c80b4824700bc0bd8027187616ea05ac4dd264d00be05a812302f600bc0f380270cae1a4c7cc9197054218ec31e85a926ce17a49c990c907a6200487a443788c243d2190c055246d00be2da817b004e02d43498f9902460c842f6802f0566329c0f0828e805f048c05a802702f60c840f0802e87fb26ec4ce89c913861b94481402f804e195c349863b06423e6407f83fd005e0dcc9f043fd90660f541fe90f486431a4c7cc93d8851f217c30740b582f616ec34b80b5065508ee9d08cb1125902d62dd8321024605ec1459147016a432421b82b31f6a11ac1fd40b58b760a2c8a38697064208ec0bd8027071e02d4196828f086f048c11d83210f7a10dc8648fb500a216e23dec01b010e02342dccfa907f510de11d817b004e014415785b903be183a190c17b06421a5c195823b02f6009c3de843690030a2c34b923f01691ef60bd823b06420a2c2dcc2af232d10de9e082b2864310dc19085b8886f4d4c2dd4321804e08ec0bd8437056601446538320886f009c32c93be8643196408084f91e6908ee0918523100a16ea091c32102f608ec87a80270d263e6421b82a12546014409180fd216a3e9a21bc693004e3e6421b82390a524362230d0e1120d10de3498f30864316ec11dc23b02f6)) (q (ReplayFast.packedGroup 6 0x262c48189771e4a44644bc91df0ada26242f7934b12dd257e22d8681004e19742d588fd05d644644c449318d9224c433d86db8db6353c4b8896918ae2de233dc67b0cfe345a498c6610f9a1da43cf86c9004e19744af85ab20aa23f4484c5df1c4523f69818913239a289247ac51f23191b268aa80768be7190c497896912420e044bb458f8bbe353a29ac2a1041909b62f78d60841b086484b920301c743bc42740778d920784136820d00ee2d34532895b159206ec174934d05da0bbc9d58aa080ef01dc34091190d9209b44ad8b5b05ca15d44844077841a14d42eb8027061a1b24110826d1372299491c864d0b5619845ad87d303da15bc37d87ab0b1e080c10291c70492038c20b85f300ee09fa364c26d041a1b2449888f48d9309b436489db11fa0e3410685348d9309b410686c911eb4e7429a46c98d02446447a453384323584300905084db083413685dd223214cc36489550aea23ec4abd0b91b45255657882e913111e2e57482e912f91b262ee8535a312388a299c20d04da17748c483e1a346388a15fc2eb04f509b6013820d07c225544ab85dd2312388c88c826d05ca14cc150909705da0afc29a856d11f514d62ee84d904450afe2ee911914f22efc3268c8b249604a45ca87cb0c5a0afa299caab148a2ac492584d9177109b64be898b124220444c48903102a10b4925864d191613648808f690fa625bc13682790a6614d435586c90e8e1e2c98a49578bba255c2b686210cc21f343e9879f0d56161c1ab90db170e4acc5bc49558bba08341f080272312388c83592f10c9a19843e687cb0faa1e7c3b987970b0e0d341ab845b1eb24d7c15892e11cc24a9c1758a3f23b228b21f0c95507c1276e2d5802692af177409482230c9a47424aac0271246141c2d591cf0bba44647118129131215b417288fb155d200e5df833717090f8601385dd1246141c2d591191c4628ec1758988841b083440189551fde0f840f081df0db619745648a6512b648e432682e91a9e46dc46e85ba92ab200c1f085e71a961a5453289b916862cc432686610f9a1f4c3b486fb0f56242c58085ab16b623448bf8f0a92170d548444803841a0f8449886db273a29944ad815b0a1e2d0a106c02707c208340ef81e11006229446e4803900608341f086db14ca256c8db864d1a9e3c94172856d121323ec5504803841a0f8440185d712ae497c59f91d31bd62cb2106c3e11006009c1c68fa7223224242748a6516be2d6c32687ad1d9a0d3459b8139041a0ac47d9490990060e341f086db14ca256c8db8a0f0c9a0bac6a748f594120bac4aa480390060f8488c88f491fb256c1758a0e91eb009c2f185ab1a96473c59d89551bd62caa401c02707c2200c4b085ab0bde473c33087d30f5623465328b5b1fc626e2401c5df07c2276c8c98a05121219346f58a1287c30f8446881e110063fbc0ef88f511ba312a47ac5dd236e388c47a83570b0e1e8c3e9866124c6193452148f592d20ba456b48d187c2200c2ee91a31c46146c47e937526d2193447a928890070f8434a85e3100612546a585070bba388c485812911a21982485c64d239e1bd448a48d18f9a15b43cf88fb0b0e0d5c46848038bc6352c1f091b723464a021f0c5dd1006193433087cd0f3e161c97d802707c2388c485851d23a613a495688a91eb241aa485c5dd10064bec32686610f9a1e7c2c383e11c460d5c094856d08b6436c47dc2a1043242d491b89a325cd116e4b482eb14310f8632680270d32141c1f0868d0bce463487c88fb08b6242a97dc8030c9a177433087cd0f3e161c1ab9119004e178c2d58d4b1709200e2ee93751c464bc48e98802a5e3248417589e0a5bb0d5c96652b3a6a21d1a953c97d12de4a7e8ef8976841b14749b787b71895071e0e3820ca53b0d5c22e4c118c821c9c3948c110f5d4a360488874a513177488083e10f594a062ee8e22a4df146c71152678bba0d5c44650b985d20b844974fb984ba4d22446c641111a188430f8fb883df07bc10650798bc6033c12f8e349693175c5a44f7982ae3de2766c51d1d99242e48585170a322422781c56f1e05324634b8c908b7315ec2dc4063888e018a0acc08102b1211e3d388469ae70ba46b94c3f8a42063a208c0bd21710fbe2878c3e8347068c20840e981d20fba5b8c28b16e10a5e33c8296805300a483c46ad89961ab216bc08905ad48fe138822ea47317742eb8b5ea46f095490183d6a44725f46338aaaa4372ec44c593a71561436e86d920d8c9a299a8fbcb811ece42ac8e64831843208f416e92b9083e20c28e9c5e721a9388e36d8e22a2d3145c1ab91d30b2102be8b480aea32714748c951d9a3b230628eeca2d141e0cdc50c51c986ae0d4c585519392460e32510c97305d62882891d12323ee17bc96e518d89d215aa8becf63140d45de292811d032945a634c851d0ace15ac26e9248a2bf08744295153877e158217ec2fd111544ee9c38a8906f64e6a608c61f182144565528ad7170a26ec8988a66a1b746dc5528b3112d22e1c33c82e524dd436612c8298a193138c81d50a995ae28644b4917716f14226267836e90072484533880309a618842c849db8bba177c4ed506ba0d64a9c4974e239c46353a766d2811d9941ae17182e5122541565c29055170141a6481850f138541565c18a189e9f12d41e34ee3823e) (ReplayFast.packedGroup 6 0x88c2f78f950ada15621a7d119139d09e62f2852720aa15d42af81eb013a4272114c0e70f9a08a45c38bc310222ac2114c0e70f9a09e42ba85df0bca1f4c35587030f3e005c293834f102e09c40f5935b069a100c2f7808f045217321a7c0e70f9a130c55242798bbe1e7c8e7905517063cb44488bbe832f179407387cb0e221f4c3559147002e28fc51689e11432175c2888df3069a065c2309119147615d47ca855e832f175c2888df306b20d3c3268843108a264c2f289ed05f220bc31585730ade3cac8598a3b013a028c0888a270bde2e7c8178609032e09e4972482f853e19e4326884d1449169e1dc85a6902f27244c9899d102314446a64803947e2e0c5e847c78bca1d2e1e9938e8db73e7c194411d823a4872364c7f5024d0e262dd85b307120f1a073c6650cc21934073467b90623a7230fc3bf101517ce1c383c68b1f21dc87b821d006d157e5cf85598bca43dc2e5821b1f5114ce2f285471f924d52261d21f1a99117e17f93810bca213c378935484bf06d4185825f04ce43da20bd26b109d0dae26c84d31545038e071885885ef2a84179c35b154909d6532835b14cd05a64018b5a81cf29e48e884d5097e29548248a6c80ef177c13d40178cba005c0738077054214cc2f94077802e255c03b8643257605a4179864d0cc21f343eb871b0e5e0bdc2eb82750f5d0bde5588f6322b10bce00b895700ee2a144908a710bae143c711416980ee005c528864d02d1071e7dc934a81cf197400b80e70542163c00b865d0be6039e00b8077239e19843eb872f0f961c443e6895701ce4aec0b481c70bae353c13ad06914661c920e3c9d317a24cbc558416995ea250457185d72651039e3218a85124229142eb93a714e101de03b80170bca0f6420b82210e16039c42f85f9227e1bd466e8877079208242d5871d12ae05a40e384d50cca1f3413a871b0ed21df486b8aa912163c34552845f05e30dac1a541c792ae1ef453c9319269905a64ab894115c62ba45498d8b1ef23c52073c017239e19843e6879f01ce1a0486f895481cf19748e786610f961c443e987ab0f9a005c03b84170e16088430284c3038e0bcc30f87d70e5e1f2c38891cf002e0bc4073939b1f022622073c7d70e5e1f2c38887cd0e36039c1cd87d70e5e1f543cb87d30f561f3438d86e3002e01dc1ec8df105ee0bbc84681bb133a2aa443883190abe3f8c22f8169209220bc9c442f185e22efa179c7d70e5e1f343be87690dc6088453c8a7110ce24840dd83130632157c176824714da424c8248a45271247440ab82f316d6420c1b781a10a5e41da0e3cadf0efa473c03b80170bca190c57889a914a225045718ae90ade07b47f185ef038e0a848498219216a0bb42e78155057a0f247ad41c794a21df48e78a9325b61f1c56e843f20924452073c3110626039c0dd81c7125d0bc63de89c91f9e2aaa13acadf0fae1cbc3ea87970f9a1b8c53c8a711332219c4908a4509aa06ec9c281570ab245ac18c81810a5e14c417882751d8d188e1638a4c8c3f0a842c7ce972451105e2c785ab0cba005c20b86118be6241220bc61f239e19843eb872f0fa61eac3e6879f0c0a005c56f86110cf6188c5168a3b1326244c421884503da3f8c0dd91c7269a0c6420b82f704a609d4810467b95e22e0c4fd41c7859a4b4c7e781c68c3f1c2c03b458f802e01dc261913f19ba0f24385858f2346082400b861f15be19843e687d70e361da43be872f0c220b343118a2d140228944c989ed1e1a242c1508a1f069642a2311c5df224918465a9917b13c1163e00b91a3002e24dc57189fb0c3e19dc2c745f39eb215fe163935e898719742db42d7843216e495c909705ba184416b445fa70e2a9c661896e88b715bc26143fd84324142071c21d10b9005e03b8027002e188c32691e7124241249e78a6701c6474433287cd0ed24dda071d1e70d323bda00bc6610faa1e5c3e587730f9a1b2400b80770a46009c1b2845b0bda4b0c613812102324124730877d0c86248c0668adf0a6a4aec8be8f770bae233c91180e3226e05e455440e3a53e248200bc6610f9a1e7c22d807708be1a0400b901d0a6a15b42c1401780ee116c364845f0d021a0c33087cd0fa61eac071867d004e190c90d86430cc21f34911801718ce2aa46f58aa4802f0ff43e587730e221f4c35587cd0efa1da403b8921125e205c408881512d2459c4bb829f05f2430442691df259210fc1ac834f0ae615bc4b78111002e26243a5857f0bde18242188427002205660ac85028aff19641c58877215a1b644198ff281c7009c32189610b56038c2f7922307fa15fc2f98c6711fa3f8c55745f392423f8c4c4445f8cc21f34364845f0db61da42eb8b8716ea262c8e68bb088bf1984364845b004e01dc34b89610b56253c2f780e32576117c6a740e392c217ec89e821901c6424a22fc7d30f561f341fe85f30afe117c8e88fe31e8915fe5338fe31709117e3e987ab0f9a1da4321845f0afe19ec47e9201155e0e045d748fd948a1b94538467b94f248045df45f3a2ce17ca22dc6c908b6187e310861f0c9a278453c892125e2177c28a827a88b71b24013845b11fa19ec835807706ca148c2f28f591f1a100a33dc67b15be388a47ec45b234a01da22dc65d0d9219843e687691262257c22d868120d64bc43e587731eb2097447e82eb12fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39695f85608113103c62f856080f732342b1407981a63ffa00dc07b22a201ec061901d004e0314180802b0272006c03c808701120b1c1588673253232b469887f10ff61ff417787fe80f7009c16385b50d1e01ec622807b0b6a009c16380e50dae13c2072c5b5004e0b1c03d921506da0aac3c4839f01ca16d401382c700f63bf415887890dae2c0c23446d78bc649d2072c027058e19cc2da8027058e01ec90a836d05561e241cf802706062a242da82c700f648541b682ab0f1224cc33487bf01ca2c0c36b8ee519123a2477382011d4a0a6c30a8d1b1dd63bc41f28afc81cb1a3c8d9407b804e0b1c33982ab004e0b1c2da88110e1a01ec1588811004e0b1c0728efd05561e249b6839f032f1e240cb481181ca3bf4158878906f7009c40840e5804e0b1c33982b105561e2401382c70b6a0dec072870d00f74c8c813866900f50396072813910210dee15882ab0f12009c163837b26da0e7c1d3ca8906060e9a1bdc2b105561e2401382c706f62c0c1cf8a8906061a9e72b894919110dee1588789004e16d4385837b15120c0c4198c59027602f486e86a71a92251a419ca89060620ca353cee5119a1a9a1bdc37b21d2158a419d279256a05340a08c38874f15041d348318d223c72072c01d01c9065e2a08196905f0d241eb481785b2096482841979afa065c698918286f70c0c1bd439f881e19a43df437b873e37c49cd9389270e0dec08984d11b2d204694c8ab71a62251c0db93ae9007357462d813f1b751b5e4d68995133e266c36b89aa8f634b5423944159cfa1054742478d8f1a09bc7c7478d931e09cc4e5473983764aba36dcd871b06001c74a8d848d4314748c6462184123c82309c5db225647a22f8c41b115d169e33b8baa8af334547a8827b0ade22d22b9c3c9114115c63218ef888a7190c229455f945606e44884559887e32d2299c6430a2e29ba298d02d06e211d2261c42b0f75114e22986270c52218c2c0443196c20d5c5c44427a392484a1cac39517824f8c58e43819f0e2c8a1b9cb9f21ed0dae2f18e3482f32ebc0bc8988804b1ce4012427983be09e49f443638116021c11f4359842a413a1a7c0a122ed0be6052836713a10bde08a92c6852b1bc44b0412d8bd636bc8668613215a172c096800284f3148c2dc836307aa08cc20042758b0a161c2b785d7178d088e00b8111000a19740ecc1d907aa02341114111802e04442f28f2f037e184c51342658bca0d8c947405386e6014c90e422986e64b02088c005002e19740888fef03b20f54111c2c703b504460888005002e197414a41bf8a4e028c6cf4111802e00140888fa7037e12d42f285270ac63fac4548a2719364244436865d161a14fc1828f71173e16ca0f4c527014636620dfc005002e19740df8fef058e312c65181da837f001400b865d052a044400281bf0526005c2b1865d058e17942938fa71fd6289c82e9009193621fc93d8a50837f312c088886d0cba179400b85271946138c7d38feb144e1e3422781270b32196a0b4c16705bd05666e185ca822300142f280170cba33ca073c3d5006d001600b80050d2e039c29090cc81cf001400b8d6923ae001434b8017188a00140138017245616ac8e7865f0fa61eac3e6879f002e190c13a816921be17749ce8b31168623441c085ef1af60bda002c017022249b4073811103c2077c0138017000a4a6c8368525023e1fd40019235069a479c3d686610f9a1e7c11491a0800b475c0f480e7022207840ef80172472088c2b6800505ee35ec150909324063fcc811400581ce48e411186210c5a19943e5871102221f343cf8587069a09d498985730ae218ac88c8b2503d21f543cb87d30d561df43b481e103be009c0df916906b211645af89b916b62d344528b43021e0be41c5860f055620cc2bc80050792109c2188158837f2c945bc8b31170e26ec4588b6f0e8e43c498b8c1905f214c42fb81bf229908a62ee8b5e83d3039c33287cd0f961dcc3b4827503d245a45a68b3723be2d0a0f4cb7916d2477c5b741118cba039c00b811103d23d2c2908feb115211840f181d31a5e3e9c01390c9089e339481293070a96196c2ff85d283d314847f586991e620ac469380ad05361b6a088c01701ce044425a91d70a4a047c91d93a323ce0d34642411181ce0e3488c8017004e088c332856d0c421f343e5879f0efa1dcc2c3834d0222149408f923b274609940c781551dc62b8411482790bde169c5d78bbf210e2e6a088c0e70221065e90783ce82230e3433287cd0f3e161c3e587110fa61bec3b482230ae615c4316862b0c4244648ee8b2504ea4c4c0cb916906b211645af89b9114604448f2897904e21a8420682030f6207a42fb419796622e1c4dd911d16f1039e00b80e7023b029c29390e30322045408d80890562076c01a92c681cf455400b8527004e039c3e687cb0efa1dcc2f28197023e41248f3811d031e289c0aa85ef045209e65038f5d1392270c84389c08453287c51689e123be28920cbc65d032e4c0c114865d002e168425a80e70f9a009c2ba8cab071637dc261836b08c204d429984aa8453197498180e70f9a1e7c5c185f0832f039c3e6879f228e005c0cb85df0452118413c8559069e200a2acc5e50a4e15d42af809d243e100c1a68df2869f005c23085df0bca039c3e6879f239e0d3c0f58979069a) (ReplayFast.packedGroup 6 0x2e44118e2f0aaa03c42b1889106461ef473c42b99d02102c03f80d705720f641ee84b11cfd21c643880c110fe39ec1d9849b1f8a3c6a448c0bd017e02e4411830a90ff3a041d58fc518c521c61cd8e8127ea39f41ce92ab1cf51f6e0b981770fb6383a436cf1b0292125c80a8d6290cf38bc6318f1b02921bcc6b1416b82d607ca431c6430bae1f7242fc7a1170521661588e98909b19742d9484384e2325a419c5ad004d16062b485808d670ebc35948198bb644148f88f20902f149408f8c26883b235c20e85ce90270a840b393ef256120465fd93408423084411f48018bda07a496347ffa192009a3fec3fd212e099c6bd47fb803633723f8ccbb004d1efe7708ed11bc51e4e949822309311e3642f8b9e88fb3afc75b847d1d791c863288a868db70a8482846cf8542205a125c24b27490f7e19883df16e61cc404a46bd8c7218ec08646b1837214542ad41b5836a201a354c5db23d11a867c5808911dd16763c68aeb134a09c44fa45618b3a15822bcc2192235036e8eb80da8abf2cdc5ad8a650d6226e229cc027058d129e3f488b288bf1a1c36742bf894e0ac4253845f058e009c1e284a708be0b1c7b0832900ea072c34c82bf024a31646a481f3008e3d0429c891b12f63c0449445398e423bb2253cfc500ea3af40a58d79094e458a22fc78908be01d47e284a7877a01c475e8d131d763ad43f68eb688bf19cc22f80750562129a263c7210955129e15f8c590319117e03a845f0d22011c3c48f4109de456c05e86a10ac60ac415582bf257e04d423d865709463f5c7d382210db6052c99b445f920e4c6222ec14b029e307a15fc2bf027a05146c442bf9a6e052c6f34261893604e2027c525248a4df4224804e825b001432e82230aea16ac9c082c7023e149454581e10259044602a88a880cf1a5486686950222019c00d868b0b5622a47a58fa700aa011c22e8c05078e0afc76182610c3a44441a1cfc703e5098613085c50bf614e48878343094e4c3215fc8a900a2011c02a801b21ce0afa22ec8a900a2011c02a85af00363e9c7a585ab0d161a54088806721ce138c227845d0c3a09842e3910f1dfa0afa22ec8a900a2011c02a90e722223bf4150865b0c7e172415fc01316a908b663f84fb188d044600d806721ce22a47d3805500a216ac0ff811121764b842d785412312005c9768b5d02f608b42af8a2b1472288c2638a1d21861e4c86f422d802e04e411682eb057e02445ac856f04f50afe4f58cd4845b247c4c3890112da07b40978dc68223019c00d85ab1152011c02a8643041216bc00b92ed16ba1fc43d2876f0af2044411682eb123e25d44ac896712023c0c80183791e9d04465a08911141a285c5118357087e044c22e4067803608242f488a9003a0d9c0268f3d07f6364420183c90b8e1a2428385af0b5618749bc8269222217240338111057e001452085df05860bac4c642c38cee3c8215fc67704d23ebc0b581f305da0afc1618a410bbe3c82161c6770586177c98186a913f50afe340890f15fd04460888b5d175a288c4ba80c98ade177c15f406780ce324422f81f302aa2f3c8e78cd90cbe1f34371877d0be628844b98ba316da06e406445f3a1062e02033c93d1f5e05ac0f982ed179e2b9466c866522d62b3a00dc0670bc622a4028801d039e006c10f91111e1209849d9401b91520134028818d00361efc2d785ab1152011c02a81cf21ca3fac34485250d7a0ca440982690be61fec5e792590fa61bec4e68a7d1e162f223fdc5f3000a20022f9c4b50be616823f8d0df116a161a35ed35f0b5e0b1a1c9c8191731006e454804d0036019c45480510b6e3d2c2ba913f004e0f5c14881cb2115019e2f181bf115100860e7808b115200840268ee8803722a4010801d0f7e019c05f80bd0182443c9af85a900360e4c09a87210ce612aa033c051004e008434781cf011645e435e821f0bfa019a35ec68f2546178c2d4801b0c3a19cc2fd86bd0de227646a147bf915201440268d268df3175c72d46d7a16a18ec12a458d8c8a1632235c30308d50f3627483cc8b37186c8248b15138e458c03780271f122b9c6d982c718a114c61c586591e69002e6d59323204e002a234c5750b9a0fde9af9110874f013481481e2872f166c1cb439f827204ec00e80bd1e810dee7598eaf1baa11f46e74197819e065a1b8d2991a620dc462e814b18610dc66988c13182d0c06180827704e227ca180ca1504de2b4a0e6c1cd1b9e374466587ed1b9907360a281cc853332b464c424b9bca37a20e6ce4119da38f43f68e3e832f02f414c40898562009c16381970112149433786730d1a49149d1844700aa0dc41fb81948113009c163801b0caa0aac8848027058e19cc337801b05560ac40cb80891dfa1e240e692750a421954013824b1652234c9f8424ba12207cc11a81671e96113c12540898caa1e24013830301122c0c1808a8910664afc6be8eee8603009c181889309324e247f69284811314844728521004e1e24044423984720a4a0cbc027058e19cc3c48027058e006c2d482b106f60c040cb839f027247cc00e80330a610e7e94c8d31098a135c56c8b8f27862e2c5c8896b137a09dc32186770bae1be47b941978f12009c1d38efd032d0dee01382c70cde4c9c1804089811220ca180c027058e006c1558789056219541bd91f30495)) (q (ReplayFast.packedGroup 6 0x1284536892122ae299a3f6c9c1228226ea2afc69301620064897855f139a26644e089c9221a1e743b991df1385157e9d689330032157c1248a788abf4eb4499801902f21a4c33a93ad016200644978635225e44343d284a10f2e1dbc499802714da31845338f9b25362a342af892109823692288d0f50d2644bc33a863705663e8c8209359079d05e653e8249139902c69d68019150a24cc12489d280334eb400c8b850d26009c2d786750c6e0acc9d693670a2240ec0bc863521a61fb4126915d069a02c4498893514f625fc5178c8f169d24d613a87a70e12273c5ad8989147609c43f0493194fe2d5c4c28c8f146d1fb6349912f220514469d68bbf0d2605e49d6912f15022a3409784c11bbd05e634993ad225e2e6a00cc693275a44bc5cd93ad125e009c2d7801902f10fd61ab91fb0fd905e65e88bc9177e175c81d89890a3205e43d2876f228105e62c3835722aa2d6a00cc4b70a2231843b687670ed21e8c7bd879117a22f242eb85870b060d5c3138b5b00320fd40bc492f8d2619d431b8fcc8d3f110c34f4929a20e4484192491b8e1a41b49e44917869a4e8a487c97d12de14b44bb490b9216466c638490b9a6635aa480c98104ee24ea47ecbf71e650c8e49a81b9064523e64d78b1f04e227ba35bc2e30cf21ada477c4e109da022246bc67905c24952468c2e91f761cd2467c4451e6923360e68e432676374a02cc0591b5922d61708f0490db36d462a813f1aad205e815840e8fd3277400289de8d3f130434f470da0da205a331c657055a1fa4635919d0e1a21b433185b4915f059c2dc80cd0bca217496285cc914b190c80048938a0e15aa448c51d175224aa43fc5dd25b921c613b87368987175c1a984c290db18d42228867811219d230bc4eb10ce26e428d886d1206158627586910a3a41b408f929b27460aac95693cb248a15840c7804f11523e9c31c915302ca4e2c30b85d290db13ac2d68867928623e2423d2170d123e623f9c5af004d096e12d93a2899f133c6f9400d873a0032196d2b706591fb628b929c8fb7031483c47b38a4a3d5a1b5d38106d51cc617387308bff142c95e41038bfe040a1ddc51907751d86045915e8eb7190c53747558c86211a107c50b041d17662ec91ea8e6f176496847318bb6426a390c5171aed0e862ba83a08dd7137c4f446df89de009a361c4cd0dbe0d5c91643fd8d2a0ff22fec2a10d1e0ff61fe85fd1d911afe2ec86ab0eae1e8c82583530ada448a0cdc7690efa066a142cb491689084614282108d6f176c3f144a786ca412427488f508be4bf48d844a3a6fe274a250c933049112763398c6c892f15b42c2439181be0e42248c0910a36176421583531a8a0fb4313875488af29dc5c94415a3da477a1f2c4ed07bf0b1c94d43cb822606dc88942ff85fe0ca21d6c29121150cbe9cb8c72865b213c16c42b98cb2195c2db42af9b662bda135d31123e60ad2130cb9f1ac109369e581df0759070e0e192af01d60c62124c1ed000107160db8ada833f1c944e6419985da424c24c417d8bae176c51a85d90bae2d542eb8b8102fa066433f86650f9a1da43be86c3033710fc22b417d8bae05f40cc86650f9a1da44c191cd175506662eb8f6682fb175c5c04177819a41e2083d1790d9d0286050823e81c3147c86240a9990208047504099a5ae320204ac9330001016683e8c4c8097410409b810708e900fe324872080731cc41e54025803a0aa485a80a8801b465401f83e5004900067178001001a318c01c8dc1027a1f946b14039801a318c0008fc51d06052c3d98d62801b01a40a4814f1e36358c74180fb04c20034034814f1d06092474281491ac63c6c73e8415012a026401c8f3f08da39ec8b0803b036239e47078081033e03ec070805903e6012c7da832d222233ec110824d02ee3fea025c32f0102067c07080591cea091c7e0873d06fa11ec09c40398362030c742819f01f603840b9813909221274253806922c239ec20a8e7d01f611ec248849d007233ec0258126813301a4433409580d2316478d40399c1e39e401c807f1d0a01641ef90451cfe1cf40cd8fc11cde094c2e38e86801b05241574001817a000467d80ed10cd000615c8e851c5e3a042a9840b001a035c03f849708661d743ad87610d6e1bac0be81c5012a000401c819918c63d8473a826b013105f60be8d631c5e02f43ed44979d020f9424b8e7a82fb3a0415c8e851c5e154c205800d01ae00f40be83911cf6125c35f8094892f3a0406083d907ba082c73f439187ca1afc67b42b985724922191c12f122d0ae61c88e2f057239f424984a311223a0a15cc2b91cf603b467d803f1d020f9423d91950e761adc1914391857239ec7408c63094239f478d84971d061fb41c88cfa8943124c2518f3885730ae471742af855e358a15cc2b918c6128439b8e82894302f40a581451ac61bcc6e0439181da318c71782b98572053c741432381da33ec71780d7017a1fcc43f80948573125c0a18dc0849338bc4368c6281e31d24008400d9d0203041cd88711d060ebc1d483a318c639ec73e80f101da0ce40068e7519f638bc1c88e870c0e155412488931d0a0c8c0cf87d10572128402d8dc091273a044388e83074639f41d48e7b073638bc81b8891828a370243fc7db1ac50c8e74088711d060ea473d83af18c601241d18e7d0672) (ReplayFast.packedGroup 6 0x3dfa178d21f24cd07be2ee911883870954552416ba266005a0adc1310bba001400b80f902b605b483392a1069a07c44fb415b826200140b58ae8826300141118ac9002e44cc09880050446005c07c921f02b6473c5078a6516622d6c26590fb0f9a1f2c3ea87d70e221e5c39782830e3619e417082ef25a64cbc16688a5038607bc188415b844603e40ad8a0e85770a846f6415b8b56088c91c82bb243e005c111800504aa4aec0ad8a6485770014111801705c20a0e550825585421ff2098c223169903e611180170262177c07c834d01b2199425a8f891cc103e6098811f04aa14942ef93a301f212d40c789390cca449c0aa87cd05ce00143be8ae31fce2b7212ac255026214942ef8b4d177e04b45e1811f139209c42618b1722662e540c7864b02aa24e45d386610f5a440422187cd07b6472a12ac5df2231090608f83e5009d08c613388e283530b1c5454131800a088409891a30cba04c417393d103521a6c5718ad7200632f456441a9826206a433287cd0f3e0b9c5c185ab15e106a632e8abb0cca04c41738abd0f9a487c2ef900d15ad05ae19b8ad68263487c48440a38a4e17949c784030146039a07bc0f70bba04c40b582eb24dd05ae07b897d0bba144c1f0413181ee244c2ee851b07c103de51a89cd17762bbc4c181bb04de3f7491887e0818b05fc3bd936a812f35bc6e5813f18d9021e045808d018a031c826405b8a3a1edc02d808d09ba002403182f1005616c202dc0090bda44e48a7805b010e027c04b853d0a7e0354910857d0741025e26e856280b700242f6851d07fd00261638009046205b4015805b01ee11b4991919d08de025c8cf833f0262090412a816b03522c3a12acb2924ba276440390fd20c505ae2b1853f02d506a618192930351090600b825516320c0c24c81a99d6e3af41d18eba826305b409940f780b605b4492813280b70024118816d0056016c58c80171641016e0158cef02da088423d8e4d00b639241d18e951c9e2f2c723405b9c9a037c03f80971c8e23a480983a90d6a393c022849b09261a7492e8db11ca238e4722805b0351025e19c919c8073037c1ee8039012d002623d802b02da453c14182c70266354c1188cef0012392407b8e4b066600f41108e4d01be0f7404b86b90e7a14dc3c4848681ef05b48a7828302660b1c11880091c9233bc015847b08a203dc991813081ef00ac0b6914f050604cc163823100123924677847b08a203dc098ce47001a393207bd02710a2082c02480d301a215e42438b0e801311ec110849b092612c47258db11ca2069c6a980f700b633bc01e80091c9a037c37683dd0482025c35c86cd02620aec6af91ee85770bd45644283805642fc14182bb069612aa15dc02b217e4c8c0b684450462453c14182bb02690d2e19c91c28577034410582bb18b204cc1638009901a354c7268e5119de38040048e4a857712ac2cf84ac8507453c0b6828303660b1c0998d531c9e05046d842838056453c222854708420a0c78f85b6850700ac85f932320b908c60b688ab005608c43ec80bd24ba0b1c3798283124a04cc4748b0f054208cc16c428388da0f3a118c2c7229e05b401588ab046204cc47492a3161d08c6455932320fe02f409a8d3482db047c0b68525031d05b608f802b004e05b20bacd51100505b60158525242e0b1c62c81950e9a34d2099c2af002e2b92086d053005632fa05ccbbd03da29d2015c36306d2137c222810d005602e4061901d273e3d0409a885b0c2a030c0158135058e0f3a086c36325160d2c49981df06c60d846f08e552266137c8248445107646249458369006e0d3414182310466086495d810d058e0c0c32b85af0c7e0ed42e288b50a2204940ba813315ca066471d8d49120104ce18184970f3a1c44099939b1a922622099c13303da05b20bac30313a623dc942889e82db05d46f882ba826724545308d9a821b137c00c882d09be0064141821903be0d8c1b08de1226611149458369006e0d342f785c50c7e191c1da813302da043409284a9000a2ab433087cb0e2229f45e489cd053e382a254cbcf17a615bc2c2879d0f5237bc54381ed13a904ce09988bb02190a0e0ef836306c2378491a868b1caa111441d8369006e137c899904907821bac163882d0b860a0c06780bd01a22dc482642838c6647e462c88ff1f924bd425493b9070e0a0c7ba482d92c216ca375d2350d160d8482483c109be0ed44168f2702664c1c7e485ce8c2b195c9eb91f886c7137c4928bd725c21a2c344861506c61bac49782c7149a0e141e39017263e131a375cbd70d1618541b192e10d12137c1588a4d26b24f1230ad2e117ae1a2449782311ec21bac2d9904917ae1a2c26f83c7070e185460d492f8562334a10bc035042d22d67a1895d0d79085e2f3857d042e0f022e6c69720e9039e04680e6878317349b085d0874315ec08c8de107423d4c0618d4b0a8d0ede1db83c125f11fce0e088b480ef15bc03b47ed8cb248f2329c6531741080664a8e8d04023aaa240ccd5090234820e8c1d1039e41cc7b24631877a18c22afc84f05b5006616280188a23316461984aa889b11346ac42ffa7224c1c2554105820a37da0bccfa305fd02c67458e9119fe3a5474740198fe600644978693275a44bc058802726ce24cc288855f20763c741268179236e44343d2876f0fda))) (q (q (ReplayFast.packedGroup 6 0x23ac4408273108905060b185c90b8201142e3810b031206140df868d11aa05741278185028219b410541418a9e35740a081711b7d082e733820b2381093e2a885530cda359c0a480751941058e08588d502c6171c03f8d2b0aa633e20b1c8d50b82171c0c4868d02c6154c2a8866d1e0d058e734854f0cda39b2085c10b0b8e042c022808100fe17042e4816319ce38b471581bf02ba386c105c60711d5058e040816311aa382404085511c5219cc71041bf8d1e18747c88fe882c7042c2e485c1008a06fc46a808100fe154c0b188eb0c3a3e447f48cd6837f1a3c46a88eb02c7154c422888100fe020c136410b8102020c70b80810106385446a85531bfd01161a7810b008a021403f8d2519ea348c2a988d4821701140df834f00fe058c06980d1083e106c1838347041643cc08583d30b9218fc19f8655049e239a0b1c163068f01fc1a78083008a342466d8be1037e0d6446a888110e6232419f82e10a120d4c90a88df10c623aa0b1c045069e01fc2e381630cae19544738741049f07fc1ac82f082c706fc0b190a7041643cc085824e841706fc1a7808100fe337c0c9c88110e60bbc43541638b8e0d3c03e90ad0416149c43b816300ae064a0b1c877215a0d3c03e816323320722105c045037e0d3c03f83470962082c417834b02e20cfc460835917ca33546908d1d0902120c46a808511360d8c3c785571102228c43988c905c20f8c032434b808a06fc1a7808100fe339c670834b06b3230446a852d11910d2e040807f1f1620247138cdf194e2a22022c34f010201fc7a4834b017a03440d781b319c634fc0c68cd7198a150425784e7008a050c603434b837e0d3c43e8f4919c60c148798c43006218fc2a3807f010a034c21284210aea0e8c47341bf869634fc1a58cbd069e01fc04181bf05aa341443d867119d633240a28d06837f0d640b3834b0bca06fc963434b86fe0d2a1d1cd1f03f233f21d0c19507030ac40ed434f814e0d3c1bfc68f20ea487c040808500fe232445188b121061e043ab837f07d60d5c46f437f8bba237a1a5c8eb0102021446a88c911460d2c6528f8b0ea236dc458436391920d4e7e18f7b01020214041850310e622043179276869f23540538081010a01fc451834b1f1623ac46488b107d24254841434b8102021403f88eb119223041f490951fcd0cfe0b884b10cae212c259882f01a2042a165d32105950bc66808d2d0b163482165c0d9249a0b2c29082f109ca02247f5907085e314848df42cba49a0b2c08f8691197a0db2165c11f24ea1754290924d27760b2c1788185066e20d41a5833f0c320a4a1a5c07f0f6e0c042ce806f06aa303219fc08500fe020c68585c11a050cde03f8083050221e441e89af11122214173826f27061632178c521249a49d4348856b09ca0224040808305e2170470842f18102021470f42cb8d2232f2136c7312462207a11ec6df0031070e90185e70432105a06cc0d911e105ae42b82491055036634982c5106624a4473886b049220d2036c65d000a005c111813100da149406c85dd047a0024836815b05960d34991902702d62c3c136851309aa10a40e1866484db04c432e8005047a01b400b8223001241b40ad82cb01b217741a68a69221508f6002801700da07be32e81a883871f343a983ed011e47fa06cc0f90446283c00b806d0262088c002865d001241b40ad82cb2646409c0b580d9161d05ae434812d8432179c11e86d7258a173a06cc017044601b4002906d02b6149432e80090262036427b8ede81b3005c32e813100da0014111800920da056c165812d09aa409c99185e710a203342e585d10bde08240b5845b1592036454d90d714bd036603680170a4a4b3c002865d01b105ae5608a9921ae29620adc449088e085c1a78036825b001403682230cba002453486610fa61eac5998a5b025a417c4da412d800a005c03682230cba14949678b4701b304b434d406d844601b45a6822300da2de40988afb243e03e42ee907b099e27fc6258b130dea1c72036c06d066e04c41118b0100da132c35683550cca18ac791406d80da04c41118017000a03e406c8af914ae056c0e191311361056e26a822314ae3c4c3eb872f0f961c443e986ab0f9a1c6c3268a031656056c59685d7085e0a0c304826d152d056e37a8cdd1bba2a5a06cc0d9026203e4625871d13fa07bc37a8b0681b3177426a835301b21992036d21f0262088c00280f90cba2ae40ad816b157e27cc5258ab50bba01b42f3864d085207c432f8ad10f9a1f4c3a986bf07ce1594569416b8446001419b8ac882b704c4002865d1572487c1118ac3159a2de42ee8df28263056c178813104460014564800502d62b5a098c0050262056c11180170cba2b041ef8ad9066e2b2a178c2f1002d056e00b815b05e3001432e83de85070b8416692d3164e1bba0b5c64b06fe12e4855415b8262056c90f822301f219048f386610f9a1da40b58381141e0a0c33c8e9314ca2cc459b8827087a32ca141c223002e001414141c39406095454b416b802e00142ee888d1a9e0d5c19f415b8446005c00280f905c2479c33087cd02b621fc0e1415b85c20a0c50741318262056c0b582f114f20cdc53342f18bba001400b80f90c9a19843e682f105c24b740e1c1c314310bc600280170c9a487c2ee80f905e2353c19fca1904aa) (ReplayFast.packedGroup 6 0x57c588416b8b5e03820afc3550b522ebc538856f03da16143d386fd00de08120aec0e108a2487c28387b681c3011422888c51762175c0708bb3138609dc0ae86832432145c3628661220240bc3eb840d0e5e06f4782872504a64cc43b2872308660d540f885f682bb2ec44e1827701c22ecc2eb815f168605744bb82e918221cd20afcbb1138609dc0708bb30bae0d5c362888d03e240bc17082e7175e17bc5548d61144905760b98bb1138609dc0708bb30bae134c3328df311b21f343e987d7069a0d5438186ab0e5e202c44b8a25081a48441c8887481c305745d885d7061a270c0af867d0c4e17940708ba702d625dc0e081291e0a2894393879f0b0105ae5d392bb05420c340b981bb025228940898e9717cd057e0ae8451119617940af89770a4e49d490f816b05c20b9c5548a250432029c2dc83a082d7179493a8ba71762270c13b88a50e4e2ce20afcbb1138609dc2eb82e91c0a1c9c39a415d968645140ae897705d2057c588816b0eb6493a0b5c9770c4e18a40b1c1130e41057e0ae897705d22d0c1ab91451762175c2288643073610ac248836d144a179c35f8c030b190576186815d025228920aecbb1138609dc5a183570bae1eec2169321174d04a6571822105262ec40948ba70bb6270c13781c11c72057456f8bed17de445a0aec2e7138609bc0948ba716721cb43cb87270f3e07042ed815d16de487c32284cd0f5e43c45ff8b430ce232f20aec11f11de149423c834d0b0e2eaa094c9c304de04a44e1826f14e205745d788431755057634885ad162219cc5d584c31a822d0a094c691138630ec0948baf0caa16b433a8b1100de1e2424e4129971a270c538812f049204a46e5413d938605045d98833027a07b45d74141800a2eaa09ec2c510660252094c13b019e07d2088cbf911f9043611a88a882172ed44e281ed14e503162878677005623cc0ab80c50a562f3c0bd86430a3a13a498593cb17aa043c2eb8335217a2bda062c15705ca143c33b802b11e6042c2a0924909d24f2c3f2810f202a30bc9da80c5113a2e5c5ce86e900ad042e0ab802b1c1a06e40858bc50d323052085c1b702ae0b94287867715da0714518936b276a3dec4318af281cf149c7f540d98e4e207a042c6452079020e171861281030b9c03b407f8a16206203ec357259a1ee44384045808a01f43e680e680fb020403e80850e061b8c06c807f0106042c08680d9107e42343fb410b81b20c340f78044810301f4042870301b201fc041851d0f6e020439888448103036403f808310824a0c4e9407d80fa0214040811125450206150811f1d2d01f6042810b10e61c6c02288df0bce1e7c06c807d0102020c17082d10c5a0a7431281e1027a18d42c28129069a228c15a82b104f104f60f0804500fa077c2c281290fea1b241a688a302320ad2085c70301b201fc041810b10724a0c40d410b8e06036403f808305c2042c422411181b20c346fe8044810b22c43be8081010a420c464410d85ce042e0a0822481cf492c43540d99102011400288de808b0364440804501ce2112022c835008a0ba4040807f010609bc086810b045619fc0c086e70e5a3f72086c1b70089042e383872b1fb90116022881481cf011406c8081010a01fc464881511020ba407388b1087e042a073c8f101ce23543488045102a036444082e911920204042807f0a3a04344608443021706dc1f740e7808a205406c80e705d22202073c51511e20364040808500fe2324440908d03761b841f78f7b06c610ec21f84430a020a8445888c10a56195c2708d470959015e3218d8c808b23c406c82cb02160a84022807d00ae059c07382b3022219a409e41118542149435088ef27464ab40888361019a0b6436d8b29046104f608580e700ae01140ae82a102ce351c03e815f027a01340668f8d05b2416c92e80ac827b021403f8cd1027a33d20afc2a10566059c03e834902be07240ca81cb105e12c47eb868b01a6030414886db202e423c2e48817071a18fc19b844f09ce30120afc2a1069201347c680e3115e2ca4417415d8216039c02b81670542351c03e807f000e0134066812702be0d2401b80e302ba113a0afc07f000e01d40428d3b1ab6050c61240e78216015c0b282a11a8e37b4440815f01cd057610e8b29115e3cda073c07f010623540e08ceb19d2331c16a8cf1056e21aa02bc10b0542351c6f68881008a01f4040808500fe07cc16f90cf24ba08740ae81150236015c7e8816302d6381c66b80e7015905ae32a88e701020704617866b02d5058e0408085069231220aec8d3033a1a2c344804d22dd042e4398045021622041818081010a01fc04182e1108a21ac17782cf1c4a346438f81890e0e1cc4475868f2199042e022810b00fe020c8de8881108a057439387030e62006c475415d91aa20d41378b388217042c64e808101062204439830310d60bbc709414184de20d2085c10b11aa22040c983030106070471b410b821601140a088d502e217040c4868d0b8e17240b1815d1f2619b43378881061e39442aa8ed882e301142e385c10b9205040b1807f1a5a34a44758607052634420b1cc2d00fe1a3c2d48f91037e239c10f85af05e200d40ee41418b9201140a0868f1f22087c01a83ad24e505060a08163008a0a4c02288d500fe05c42a988eb0c0e33b20b8c07f1a1a)) (q (ReplayFast.packedGroup 6 0x1bc9548c7d146a13e413cc8290b7509b615f8e4484a7193c08d42438432179c16c90511652099c60d420589ae046a100c28b25de086474e9091230a062415082fc83bb15a42c341d18856046a0ddc3550235057604488ef02b9067e69c82b28333129c1e6403180620742070c01715de077400b93b1130603840cc8a35040a27320cccb550a36067c2c4864d033227344998fd9226207b400081bb155a0aac1fe8bba833f2f349438c110332067a070c0e1002e260c9d8864d033206dc7ec40e1802e260c9d8864d146a038492587d70e5e27347ee81bb0e162eea070c641179a176c33087cd041e03820eec64d002e19843eb872f0fa61aac3e6877d0402236c9d8898317920c4418c82ed09320bd40cc81bb03e628d45dd815504862f348ea8f0f081a4b2c0ee42438bc644fc6a583c90be60382100c64d002e19843e6871b139a2f2413b826f179a28d466e86f504120b3455640d7880e0f6c1988434802327542f5822105420b7c8488605061a428c013869705163e741cd823f12c2062412990dd1156035c952887b02ea23ec5db83710b860efc1dc8c3d04da15342ae8279080e10e43ae8749002201165db886d0402011412182451ce109e62d284390ec61c3c13f8243048a39ca136c2df047e062445581550a521074015817b0402313c1ed8c9f1b3a05247324253854240744d1896121de1bc2124d2531eb108d61d4811a83e325445bf40f999b203e450841cb8bc21eba08dc235129a009c55e81f1049216a458f8b1903961a4408d89af0d1a141c14081c8846b072c08d927503e1072e0138abd049207c42d482531632190c0e589af14aa2c5c12481f10caa2c7c13b85d7046a4d0c54a82a10d420784585903f00fa202c580425383960c340f88507243e094c3508ca8846b26bc58c8b1f04ee190c0e5830d03e20a04500829305ce08d4350921f1031072e58b8249129a2c640dd81cb0a2a26bc140805704da2c7a02bcf050e5e015a136c5a903e1094e0f88f8b0d42047c9dd80891ff211aa124c2491635072e17481ca8493009c124858903e229544d781ed04a609e4181826c84f317f42da426d926602543c482b1205631946b2814d1d11094e1769093151109261248b1903960a040408a00849316244d78a5503da141c08d81f1012a022434690c50ce2487c58b8f8922c9046e0f8868b02362c7c905825304922c02129c253163609b458c802705020a440408a4684db046c58f85eb140109264d7826d02362c7c2f5868b03e2482c28b851b04f209240f68291000227f465f8088852326bc58c88bf03950926129824903e22c1c350894a84f307c41248a530d422462136c249004e0aea129c1f1023616a458f411b849240cc1368253023509b60f89033004e092415080890ce6351c2ca811a84a7407415092a30aee2254028810d231d046e0f8865504920a8431f80271bda26bc302868b0bce179414988f904a60224339922f1a8e0bfc13c81f3023616fc848411ba03a0a842e9821d09ea09b405e8f172776046c4854279a4ba09b636381be84a74d7c36d8f4b01a618044714249935e09240f8868b26c62c7c013825304ee2af2129c249004e2a2458c86430bda17540e58b01152a4d04127c50d025109262f1802711f20a4c11ac1f115120c0c74c88590ce61e246b88cb11d4907c65908c4b1642178c58c81f100d908ae1fd834d044b0dbc094408b8116023482d421f8a424b3a107c6770a1e1eba105c91d0fd2490c7db4205a3ea3f7c87d41ff896613c20fac5e303e3494c00b41ef8cee04a2074cbbb01f228b2022c04501d10776022933083af128c7fb89fb04ee264a0e5c027157907262eb864304ee23420e2c193079d06fe61a8786837b03f4604419385620dc20c2c1f903fe075c445418197122f144c6820f156505ce22583851c4d05c65778fb115ad05ae5948efa82bf0c941fb9090827b13ac00c409b817e030404d4129938629c409e8baf025207b41558094827b03845d981710b5a2c42094c933138629c45d7813d15c603845d98171162204a455482ef05c24cbc38a87290e4a16bc5d84129825228944e18a71175e07b404a813d15c603845d981711622232c6a38bab02be2dbc477802b171a04bc6e284c1174e22449e5891b054d04a6538813d01c22ecc0b88b110b5e04a2070c0e102e22c440988baa828307843fa40e18282270c0b58bb115c609dc36286610fa61bec10380690d5619740b88b1111962eac2eb80e10f5a3c9444b8b6f069a15b42f784e90a3a434c4958389088e073c471416b975619740b88b1102d62b8c07090bb16dd05ae5d586c50cc21f343cf816b0bba45545a1416b82e22c4486f816a82e329c45d58171176605cc33287cd0f3e0e6c3268223002e2d0c2ee859116de14e499f417182e60e6c5d5864303022ec42eb8a9d15c6057c5b78185011223bc7c5817112ee2b7c98c8ba705d22fcc72e4185938601bc5d58a9d15c6057c5b7817307361e2463e84eb09c22e9c2a080ca830316a44e1806f1756270c5d78173073629c40f6802715c602543c4815f01122dbc32b8673088a4bac6344173896a0e6c93484db09ae13145b78bb3174e2e340b8cc3b02bb24948a786910cc503860ae817101c1057e0ae80e102be05c65d98223168617741ab84cf22322c440b5c5ab175d057e4e180e102d6) (ReplayFast.packedGroup 6 0xac49ac41a78a1e04a204dc2cf130501b6015839280d7132c33287d50f2e1b4c3e687690a2a00146d381b9239a044c98491570d62054c3658459081601ac0d3844106ba14ec3c28732802f00145dd400f939a0016002865d03ea01b44638016800b003c00b81a900da20a41118b5f002e06a40028255001e088c00282a71492026c4d042a78bae003c00b81a9000a088c1108a650c9a19843e687cb0fae1e7c38d87110e5e095455090df0505003e00b81a9000a095400282f3001e145c93382e1054e198443f87cc801f0bcc0028ad705c2190400782cc857f09dc4dd400f8f9e003c09440038a464b0c00142af8a3e0f546fc419b8a12132c0cd429d8a46469a13ec5e322aa0f020d4c005035108ee0fa820fa0da08ea0e9c20f025106a603681a9002e14843db827d03ea44cc111927f0c9a0a720d4c27d025219dc0e981a90bae3ddc4468d4f069a193449284d314cd06a600b85210f6e19740d4925f053909f600b827d0a421edc8f3829d84460e340e981290cee364c6a7427d802e19741ef81f4848305540b382d50ae6420a0e9c65d058e090415092a326be3d2c02881e303a6414442e80d304610906111824113ca0d6c4f3424180da09f40fa84e90482096a13ec1f50c96468c899909f05ce287a12dc1f509d2452c44842418d02007c33087cd0f3e096c4548f591209026e326822303ea001403680170a421edc33087cd0fae1e7c397809b04820e342c3827d053a0d5c4f2817105960c4214ec9e706020c4456b427da7120d5c92b409b8c9a001400b806d0a421edc33087cd0f3e07d41118fef0476026c9c4826b24ad026e32e864d0446001403680170a421edc33087cd0f3e1f2c3888fef055e0c0c15e827d056216cc04d829d065d0abe316829f14d6160a04dcfd10136405a14ec5e7032e11a404d878c84fb1974326800500da005c29086610f961c4418182c705660a7415e8195046e01d4197426b8bba32e211dc4e9009d08561769097093108361a8811a841713bc00c41dd80c616ea0d0c2e7044e0a1c38592ec82ff044c8ab84bb21fd013e08f92451846013a06fc5ed047e09a484882ed02a22f3c57b80df131a0ba418887270f3e035a0a8c02702a2149c40981df100105466d4815081bf2bdc47980df0382438c5e2870b0b760d7c1c040df979e029c2938af701be1c2c5ea92510bae05fc55981e125620a840ee87a70e5e0c5c17682d9042a4b1a0bfcbcf01be1c2c57b82e102fd037e09485ed19e6037c57b81a105c24ef455941a1978a14242938af71712036c0cd872706260bb416b929282ff2d743218bd50bae07743d187c51856037e08f90e281af2bdc4c689d502522d7428780d70a3e1edc0e48bd481af26340948af7178a0abc06b8ab302ae1c6454340d7931a04a42878b5d13aa0ba402b8bd50bda0a8410c90931d2e42d437a831505da05545e987830ee21e6c1898fe70ade16143938ba1069a1b8c13e817f03422e2422a87392106481c06f80d682a30a845e28129131a17b4479802700c6036c5438b8902264f948e687670ee23dec3b986d523be05445d081250432424c106838321de0cb420e8639070e12ca0d5c1e1025217b40d5823b156506ae05e82890356009c0318f411b72082c1b8423b931a009c0318b890dca40445e2420b804e018c2f6901109e6009c30f8063171204a42f69011178a0a844c683b9096a23cc08993e5239a1d9c3b887691ef61b543c881511f2e0494295820d07062a3a0ccc40f078e046a098c26d1611018e03185af09da00640988da106ca412413590d1023e457422381990bca0bc20ccc10f0252397c0cc820b121e0e4c2cb852d2632190c2eb87df154d082e181820b1be24e1c0dc84c11cd506661818aab0f7a0664105d3191cb10666094890f0532055c15f8e028263018c2768523209246fc2a0406380c60664098832505ea04a41b285232092479c11d9135127e0c3c32f87cd0efa082c2f683f9079246bc5cc420ba3ce44d432f87cb0ee61f3c3e68bcd05de24fc32081290cee243410587af1732477c2de423ba092018c0cc8131064a148c40282ee8333018c19282f502520d942919049235605ec5e28ba109822e840cc85d50bda08ec17f8643179d06668f184150b4606e448f406380c61a1c47a40638a460d9496184e900c60c94808862303310c96463852306ca047c23b843b08f212d482482f5025215041878325245606540538331178a14243298ba117aa2f3c4f58a411566122c32187790d6d0cc609893950f9a1df45dd91db0f690c961818324861f0c3c0bd4325858e1e4c75f430f82620e4a17ac2f5023e0d942f28f950a464b0c23b91710c72112418780030e96038c7b2858f109e4b12187c5e503d10c1e10d832c85eb179417a42ff8cee1ebc3c88bc51f2e263217ec2c7055e394217ac52306ca4b0c17e8c2705ea3d6217ec2a1279a0bd67c68d8e85e3148c96180311bc10bbe0708a1a85a3260c5a882cf85d628d2166d20d0cc10b2e1378277141507d632e827f00da07d42dd42b5884e046a153c64d14a10a468c0902484ff09fc0138291054e0ad41408525023e05b48f386610f9a1c6c53e818f02aa456455642b584aa0a02153c0270502009c32e81a904fd0a460138aee8503038453e427f8cba009c08d84db272a1f4c37d82c714fa2bbc07089cd0f12)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc3b4879706de0f8c0028b630ab5003e00b865d0b66005c01785e7004241bc002821f19b249643e587110086003c1458bc925e60bb45568fcf14f900be017806d0086001421b8021002e003c5e48bcd14fa2ab42f1913105c62bbc87d869724561f34837806a805f00bc036c005146900be0078271002e003c0028bc9005e29f2035c0050c8249040e54043802e19742d98043004201ac03680230bc63e9c00d90910db62ca492e82670fb605dc60d857d00aa028a036c5e3004248ac40e89231f4e3d2c00d82a1230a0f0416f86390c66062489480f30de2223a035c043004201ac491801b0542424416f831b030e4a8a035c0430042006c36740438042010c100825480cf034c183404184de293a017c1ed1fc243ea010c017239e07d41cd800f000a008411085e714fa260c5e480e1061a01045dd802f09b2369c3e687d30f961f543b486fb0f561c443cb86b100ce01b45c040678372136428a81ed00d6044c98484590d960f8c315862f02561d3c101920105f60af2020c00521aa47dc094402183ea010403183d9000a00841cd800f01d2260c0358b808083008400b91cf001e0014165893321ce03a45aa8a350bc2026c4c18bc918ae02440f68bde804307d401080410087005c42640418bc6092485d80668043001400b91cf03ea197402082c722aa451c7d38f4b056226cc01090bb00ce04a413e86390c6644a402184b51306197c3e68769239a2e02021c56320ba0dc2020c0170cba010438585b2808307d400b865d0082465c85d85b280833d2c14081f5000a18ec151825b12a60084033827c80430e340d44017800a09fc02080bb002e16ac1c6802105420a8c21b825b008624344a98b508087001413f801700420a9415086370c7a010c1c584e324c10086002827f002e16ac02080bb071a15d432e80f501f219641c591910b4e490407b8b5126961804864852112c6008436d40f9800a09fc00b85ab008202ec32e80f5118e3db49ca87d30df61f343b480430a423fe497b838d0aea003c7a580f90526167416382b31b96043c5be8207205e44042f78143199d03e629084611fd6339498d9347260e174a021c0410176001413f80170b5614847fc92f7071a15341cd8589001e10dc1078f6d0cc21f4c35580f91d26258c34c80431e620ac40ca81750536088c2fa8bb681f302ec002827f002e083c05d8005248103d600280bb1366010405d800504fe16ac1c680050b4e0b4200bc0bb0082001413f857501ea16ac1c680f9231606a41509191002d06a60028437121a2d4207cc00504fe03d4950801799b2003c02080bb000a09fc2d5801681ef402480586d881eb02ec020800f000a03d40748b99097e005a07ac00513b61fec07080f714b902ee020800504fe003c32e806301f202ec0f893950f9a1f4c3be86ab035203d42f7913f044506a690f83c902520e4c5b240bb800a02ec2f281a9202212620d4c51f000a09fc2d580bb0bca010432e81a9038e2f340fb821723fa3bd418142179dea0a4a0fbd011058d071e02080bb0aea001413f85ab01f2040c12f81c70a9506a6002827f0b5602ec020865d03ee450c1818293035107de002827f0b5603e405d80410aea097c98d81c79f46001413f85ab008219748aa81a98b3a0b1c74c40f98176001413f8575008219642d5838b01f2147c271844d24ca126418182810526167474c856308260ac461f40f98082001413f806301f202ec2f280410cb2001413f838b081217bc2d5800f272a1f4c35582228177001413f80630bca01042ba800f0cba0a840d4901103ee02ec16f825d19b216ac9ca87d30d56071c153934a838f001413f80630bca06a480882a1008207dc05d82df19b24e543e6877d0ed204a490f839316ca3e341e4822b170102ee002827f00c619742f2901102aa022c0f893950f9a1df40e3408b8aea022c08180bb01aa179480882a1071637dc4618f95026a0efc26341f7800a09fc031865d0bca06a480882a10aea022c0208289230a055410e825d0b5633640bc93950d121f343be81c70c1e4d2c1b3804d0b8e10020e3c129243e0e4c27f936b167906a605d865d0afe1b6a06ec5e503d2328c07140bb8aea022c05f80cf04360dca020c57526e601046b086010176086429a86da817701046b08601043215d49b990930db6070c47d4041800a09fc1cd80bb0352018c6d48aad14fa2eec5c0924b0f9a1df4020812903362dac0ab898280831df43b484cb07b20014094852f03360dbc96489830082055c06e41bd8aea071a0d4c00504fe02ec2d585750cba085c0fb81a9269617bc2f38bcd14fa2d54943924b0c9a078481787d3051e09a435582ab0e8e1b745dd41a98252001413f80bb0b5610dc97b8bcd155a2d545cc8661250e14342218b5105ca260c93681a9097e2eea05dc1bd000a09fc2d5821703ee02ec00292f70442162433087d70e5e1f2c38887cd0e3600145e68aad15de0a0c53e41f78aea09740fb8601114d02ee00284990aea19749a585ef017506f6002827f0cba0a049b881bd0b561a6a0ded3730bce0be415790e3037a34fa140c005050102ee0078005179a2ab4577928705c202ea165c00514f9005e00b800516aa28d488e8bcc854f17bc111ca350d522f320d4c7d50f2e1f343be800502520e4c27e83c9227e2eec5aa8c191799010e34c80431a4e) (ReplayFast.packedGroup 6 0x28c31f8033022e23fc05a80a707f20edc3a640b5870e08a2056c10300461504130865b0146045c27985a11db9028e01b8127067a1f1a050c0c100060f4c6e4409d80063d94094802303222d9c05080a3017a0274076854707ae00cc2bd83410676066415082db05be203c2e380ad04c204dc8c340ad851e49f41578185014f3d1c00080990b1645d46ed40a39eca02dc056855f0552028a050c0a108c2151a050c023031e2d9c0c88f650252028405e809d01da07cc40780a702024c941309186814f003c82682d316ce063c7b281290046029c07d9187051209841478b050c6602d2053c127019a2c142cc85ca8143008c007846101a9008e40e8086801f086c16f82dd0c764d5a001c00324da029c0b281672126003c2f3802321fa1f9c05040a7800614840c882a127dd000e85b800302ca08642f3817b24d60952001c08d05a2000c09585dd055e03d410f815b0516029c6ca87b8814f086406285e70c121cdc2f782690143028437f40038432179c0538527197a000c476869b063e04b2145c15b085a03d2144c28905163b4a001d3710a4e1a3c00182d6851b034406080c70be1082e21f872082f31a640bc40ef851a009c10580ef01d106be870831b2545041677e8c59020a0d0a077c027041603bc089809a81df1a6429085670d32043c69381af01de0ca406087ff206906be0878521031e06bc840810f0a42063c81d8d27035e009c2718fbf22921fe429086990ba615f41d341af920e1d0c93686990a4240ec858853909c6043c0c781af065246ec2a5428d8a3a1a648c6802685173b6427d8e2084c70b1c1e7846d1a69098607a852d01ed07d6284850d03e9090e1cd837c82370ec408d423f873a046a119c3a5023508961d5811a80df01bc08d421389a2046a108c3af0235079e262811a836b12f408d41ab8992046a0c2c263030906862ee83f48073101c01c419d85c241620c5c4e9112105ee9b9826080cf02fc033413d827a34ba0bac6430df105a62eb87ba80a7014c1b6412da38a19ea083c063004d0296094850f013502360019092808b0c0c02287bd270e14b41bd40459d46386427d8ea6804b39243398e628007011410c80110006002410c804500060044594812d07ae337432d82a10691000e00885eb0b72041c09693bd0006084436d40038062023405283f1006e000c07e8024820f17ac14690ec81c30b4406fc5dd025503161548168808b0114008809f8542090a022c2190bd6031411f809f0542268c16f801105a24ef478b8ec302aa011480e812919ba10741b586f10c66173c1e485b7016a05ec11285050efe1e8406b40c5846e037a036c0f502ee3f5404d4045843201b406280e10bd64ea41cd92530d2a208416893b51e3a181411f88ab20160a8416f93cd22e63b0c01988b9038e0dc40ba855d110e30f4153804481c301b406285eb24a608649d482a105be3c5c2c985b6818b01b434a8f1d04321042036c28d0022041a009c1770e6a026a008c0270342004410c829501a2004c2e6812925ea22b407c80c50135004e008821905a216ac157856f12460a2c2f5801325ea0bb40c5851f275201b407082010bde1aba0c5c18b03420a540d5819c802700440d08213052a034489e828b0d2e17ac16c93a903ce405c2e38329036a41842b183bf04660ac400942d987b2062c0cec5291245062e0d08011052a0a2c34b8329065608cc158819c80230a2c00882d901a2033c807804d0342248c89e869703160fcc81c92f520c23f2c95282ee83170b6406880cf0516403c0d082d1124644f434b85eb1eea17340c583290252405c8308371096a04ac80180e885df1af406642d983420a5689e82948343068497a80111f3d068610c80bd017e0c2c97a4005800a0682168c005179d037e00280de82a300140a840d7800a035a0d5c00503550b3e0028456859b00149f242cb800a0bf2008c005002106060028180818b001406242bd800a194a157c00517a50aae002859a854f001421842a3800a24b2144c00507290a1e0028b5c82f700140bd4283800a27c2140c005050d09fe00289ea84fb00144a2425f800a431a12dc005134d0926002925084770014976422b800a4a4a112c005248d088e0028ba4843f00144794217800a2e72103c00515e5080e0028b2e8403001453141f7800a2cd20fac005169507c60028910839700144e341c7800a27520d4c0051479066e00289f882fb00145e04177800a2bda0adc00517a904ae0028b6081f3001455940f7800a2e8207ac005178903a60028b8881c3001454f40bb800a2a0a04dc005131901b600289b680d700144df4043800a2642017c005132d00860028a86802f0014520400f85aa3e4a002c06b004200bc00b8005179243ec3e6806d1702003c0cd8128801f00145aa800500d601b45c084cb0a9a487c00b8bc921f61f543cb87cd0ed219240218aad086e003c57782e121423f4c1f18224801f005c007865d0d2e16ca036c00511c2003c34481f5004200bc031811f02b61ec2035c1f5008600840028bbb00d6018c11d406b800a008400b8bc900862ab40178bbb24da2bbc0f08829179a0b84324843702fa3d9c7e9924103be0bdc871400f800a0084017821f1776003c010802f0bce04a410f906f243e4dc40218005086e005c3208bc9155a2d545778b8121f60b8426587cd0faa)) (q (ReplayFast.packedGroup 6 0xa7c2d582d102520abc2b790df087e00fc7d6401b82b6133400d81130026026c34b8cbd025204ac80182d08037004c01385ab055e004c0088017025234f43b687a317060b42009c01b02b603a4042809b002605da019c1570141004e3228085014a006c04582e9022602d402680130526096c01981c71f5604441588be880670bb40f98155010a029401980f6816b022c12f8dd90e4e1cfc0e34085810a001407c408582ee021405a824f0146080a05ac2c9060608ac00d808b058e30041249340810b0b24181822b0036022c03b81d904b60a4c4084077814603a2017c25f001603da00dc01b00b603e400d802f105200bc094801b05a2016c12f817701d2076406d812b05c21562017c12900364de4168805b0546097c04580a50fc61dbc074809b087e055c089802f030217fc82183c9069a0a9c25a82508037006c385921f02ee0214045801701d2071c322826f00ee33740948209058501de0e38017243e05dc04282af05a201dc823825f000a04ca053c1d30e4d028e2858128810b1844002827c8037006c30881c7002e026c095809102ee09bc074808b05a20a9c94692090e12189c042401b800a09f409580e90a2e0b4415380e90116006c22987b701b5022e04580e0811b1774168408b8116023400880a7059208ac05182d10d0205dc0ec80d7015b04cc3f540a785a2177c00b808b0022016c07c40a38e16022a046c2d10bbe005a009c04d0025022e0ad85d705a1008e8738022810f35fc1e7407382720f3a035cf6f1735016e046804d80b6424c92e80030432179c043806b1eea013401885b9104600dc36090b480d70864367405ba126497486c8e9c8087026c1748176806735d48ab400f8246351a005c0050016003c0ad82af038e005c010884305a1004e00580330c8a0a1c140801280670024074401384b6029430887af0e4e004a007c00b050200249bc82d1054240742ba8df7025219dc0358033041208743078043020a09749a5800f002e03a40ad809b01b60eea007c659054215d431f922f001205e48aa86bb173e0dd4039800e80870294308825b00b6022c02181f10392066a045c0a50c223c82019c2a1006501ae094867700160a040049379014a009c15d861104b64d2c3e285ef0d56182c02dc9d30352089c103400b801616ac66e80270afd00ae1508fd5215e35ca005c2d1055e04a433b8066801301ac005805b014e05b401582c7001204cc0518fc518a2022c11982251c92391c24d826280b7029c015800b004e016a053c0a7001600ac2228539057216dc148913f19ba17e42ba852309624d7c6169004814f00ac00585ba814700ac00582ab040a393a04ece4518e63d7c0a486f31af1022e16381331c9901ae013802b9916002c01582d109be0abc7c4806b0cfa019a035c00b09be3e2405282d1055e15bc031802b047604a433b827a80cf029400b80c9013500ce4d1916c8017195c222800b024200cc01590248067019c27086570016233c222806b067200cc80c406b801646e434482b11f31019e27086570016233c22285310fda0e3c03391b90d123e6415687d080cf138432b800b119e0e3c22285310232048499580c3225a12b42a3815d1875002e32b84e1108e42fc30d800b09c242fc32b8445005648ca019c0d10de64a52017c6450141008e048829304b62f8c117401b82521494074843f0a42149c095801b0cee0b4407480db1969006e00280f905c205da007c49f091a0662002c1290cee001400d8223001e00cc16885df0c8605dc1738227038d006e00180e700460abc00d81e2804700140078cbd0d36000c3fd401b800a179400d80e90252003c65e869b004600cc168801f006a3d94071824110be1dfa00dc00f0bca008c04e400f801e0014019801b00ce14946b48ff9025200bc0be82cf023e072c2a0826104e2375414d8194805f006c0338129000a35a4111800f00660b442ef802f03ee085c216806b04c209c43e08169096a245a017c01b00ce04a42968d69005e006c03381291ad2047c0538155236a080421680ba805f130400282230066155c3ca86ab005e1a7c094402f840200bc2ec80ba80cf001400785a108c204ec27981290a82098413f8dfa8037003c0028cbd0bca04a401182610a82041c01384f30b42037418e8edc801f001400d852724561794007802302ce022c150802700ce03740f482d502c1022e00280030036149c91585e5001e0594045802680370014019801b0145029e15082df1f1a063200dc003014e0a84033901d08c21a5c49185e31f4e3d2c00d82b12122222c0d781890c3a17ec37883d701e6011c45040a7814e248c34b82a108c24a8c9af815f00ce061c44540a7800a00cc051c2d101ea00840e3812b02b6210c2168271055e009c0b492a1054d01fe7f5810c800b148409480050ffe04f467280f700421dd4074400580fe179409581290a1a19dc0e3803305a2190c001800502ed01fe051812b24a6056c019908502ee09cc17381290cee0b4432181dd00fe03a2051c1290a1a494c0ad8033210a05dc13982e70cee0b4432188188143142c76b409da35209944298761115e3d92019c003002d003e001800f1eca04a4011809d018202840c8818f16ce372408181f905420b6c40780ad0206401c0198633051a1f1c0ac84ab08da0efc27c4033a00e040408182af01a2) (ReplayFast.packedGroup 6 0x4f743c48192801711b48844007800a4c448f98472800b000c34480070cea18d431b8005002211bc15940058006001c00481290a3a006429280050b5e148c149800b262204647a58f7d006205bc00e83cf0006150400c83bd202e4a44022400b80061a240cf80078012005c1cf80171f42005c82b80070892111c60780030a4a001c2338005002e0ef429188ab002600642d78293003a2332003c003000a005c1de85230a4a22ac00980190a3a16bc0048451001611d414987e50182150c00e81cd1d5a3aa47588d0f1ba6001c759401d800600640eb401b898214b473540178562000c00480130e0200142d68017073203440258370802f0664009c0030cd2149400285af08ca002c91940058042000c34480090cea18d43c4800508ea4c441e7400b8006006428e800b002204a433b846f0a46141c1a680090a8200142d6801321d64c3c3e482db126604ec05e80ab002e190c13a87a100363bb46f893870982215200dc2850f7a2aac3518d4905c2250200bc00300322b9410a8eed021638c2009c46f00e20dc2002c46f00124aac00283708023434c38b84751f4a0044004854104424c4400981991156000c00c92d880274c4431883ce80230ac423a400b80160da4008400b8016004602884748017000c76f80490d1200740048867000600243348072800b148c99181388007004c09582d10bba001404d801101ea029400180430c86006c00b805b04be03e4005800901ee1f747bd806480370884002801300350046008800b217600140098023007e005a011c0050442008a002c00500160044009802f041e03d2017c033000a03e4170825f00160b44009812b001203dc2b88791005e13048618128805f070401940118006004402d807700ce00ba008c00b001201dc0948261002607d433b800300220b44321823b009a0af430886a301ee1ddc2218083091100be12f8077005e004c16886430006037c03640778b7635b400540238046004e005800900ee04a413085410026000c1654083836a03d203bc00b00c61c2c2dd40138016018c004906d023e4ba404482b280230044005800900ee004c54540778016004400183df0022002c08f906d03be0504922800909ee09e400840678016047c83681df0282491400484f68027004c044404d80162a2c010c0090111004e7d380128023000c010805b01f20044095809b0042013400593b50006002c16886430042016c15180a504be02343ee8f7b001203dc07a8065a5b604a2026c021002200fe019800300b6026c00182a305060b4432180a504be1a143978003036e092418c4033800605da011c00305a2190c04d802302550086008801b8136005c095800302ee0b4432181ef045e09bc0e34011814a000c00886110036008400b80030016018c168817702b609cc88f8311047e1cbc3aa40218022000c30880a505a200cc00b802117060aba010c2d10bbe190c0058009227e1c2c1e4812904c2019422180f680370044010801a80671e840f780030c220294168864313c6005a00dc00b00c6006c11f80030022184405282d10c860a0401987a303de1f12019c2810b0e0b4200dc01b00220086010802f800608aa010c2ed0bd2002c84888a91f1a0a7200dc15b0022005c14080030c22029416881771e1e44943dc40118022002c03185bb000605dc02d82a305a2035c38580ac8023000c02d822a801b36048209186800f121400640038006001c0948677004e0b4400182af0022019c009c00b00c600143d98ee28023000c7d38007802216ca001c00b004e018c2ba801b000623ec00189db000e009c005806305a2190c141825f0025000e00d93730016009c0318003009e0efc386401b8016009c031801b000a3b8a00dc09b0016009c03190e7003600247d3813913b60b4432181c704fe04ac00b815b17ba48fa00dc09b0016009c0318017012204aa009c0a50016002407b812b01360b3407a80f90516130443040078016002434c802709d21474072821f04fe0934005813d0136009c031812b01de02bc00b8091000e0ac4666400b81d219140e38013002e01dc00d8021001603dc35487b90ed2455c04d8005007d002e01080e90c8a071c009801700ee006c23d800b005e00ca010c021038e004c00b801b05a2013442182ae809b004c00b8083000a026c17582d10bde071c00d82710aea021487b804d0256189c3af40858026005c002809b05d6002c07b81c701d2006c1048f6b0e0a1dac8ab4083802603a432281c70036005c13880770116097c07c82e30aea1884026c2d10bde01dc04590f7054e3d4201fc25f0067020c07c401381d20b4400d8033025609ac3d2876f002600fc04582a70a2e19e47a882e5013649b407a8cb701ee1814145879f0f7218242f781bd0b6500fe019812b00360b44302808b0a2e0d5c135879f0f7200fc07c828b0c1a1d64134808f1d3900fe00980ef034200e621f812880674de408e80130116054407c809b01d2097c1728039006604a201cc01302a203e408e809b05ca097c07480a50442022c6d480f518ce1a1435186d10f221ba43b5803f01b606e408986a526121ac40a98183088200ec01c403f81d2004c0a886e501f1006e074815b003600fc07a8013004e16ac16882af0ade03dc25d80b30e1604aa01fc6450026009c008808b08f6002c017802101f2))) (q (q (ReplayFast.packedGroup 6 0x5600180110b1207f4000800d003a00543f884e70b5e00947c18ebd0076432c96f83870a8d00ee00681b31bae051472240258006005427387f10cae00440b980250fde4d94184830326663d0c0d68f6500a22192012c0030b12005401284e719a61fc4004801103fa0004006801d1d823af496f8ebf070e0ef4832841918e63ad475d803b0a9e2de408583570d660cbc0f68fdb08be296a012c00319a61a1c2d784e70fe2195c23d801103fa000402e800d0a8a180c0688b29070e107c75d8ebd1d723afc74c8ec50ba2153c0758245089a4d7c0d183051c3900560018589002200340228025003216bc00a860316521094211847c802b000c0128019008a003400e8015008605ac75e8e45029e0ef46394043800616240228025002a1d0400c8011001a010c87587ef1c3a3ae475f84fb0251010e0228025002a162400680431d7a375c23f8ebe8087000c00881fd00021d0400c801d061206b409480131dba3b5472883bd029e08b2009c043002500560018019002216240fe8001001a007496f87ef02d60052012c045002216240fe801d096a011c54683b9078a02642a08003002216240fe80010f7e162c6ed81430049011e02280110b120034023804d0c060344212842302764b8c75f4047809a000c27680110b120152022c00300221624022804709da012c02680558c0603445948fbd25460a84028805526be222a02ac0032546031c07e8db9019a43d40e191ba809b16bc001404b800616bc2c4800d0c06101420f84231d763ae475b8333077e090c75a80f10e75011e0018011001a007400c85af0c062e5459484250095011654680110b1207f4000800d003a011c02680551d82378c1e8804480ab00042c583b91bb601161e2809902860112026c003001a007400c816b15aa2e52023c04707720ef41e7404b9d7e3bcc75e4047802216240fe8001003a3b3c5ca80450aa63b2c2c58eda808b39242c58e52802b000400a8ecf08fe4cb2020c02700160c0a008c011025100fe75b803d84663aea01bc2331d6d00460678011007a00fa008c037003a0104008403d8006007401e80371f3a00040228303001607b42d6804100d5011600187f11066010e00881ed00d500de06780d3003a151c00180cf001a3afc12c80bf21ea0c0c0078036807b00f4020c0030fe2033c05f803f0606002c80b84e7001e0f3a01fc00d04da027201ec0cf01a600742a38013019e02fc09d8037a02e461a006c00305da00343498326802746b453c400d800600dc942801d0f7a00343c48013273616a401f9387036a01040378c7d0cda011408f9335151641b429281df11ca3074159810900aa32bc110906f074e08e461b804318f230f46058c7b034a091c01e86ec808b003401b928500de1e2400e87bd1be206e46284041803a00dc3de800d007e4e1c0da8789250a13c40378c7c807f00dc006928500de000c01b8499001a00249c481bb003a1ef40d5878918fa31d4336836d007e4dc4190403f807e1ef2009c003001a1e2401b8499250a00743de85890b6a1a3c0098009225e4e240dd806f18ea0db42f48f2f007f37c45e581b90226305a009c589001a1e2401b9285003a1ef4009806f21d2032a006c037003a1ef4006938700124e242668003006e16b49cd9285012a07b4424893309ce16bc00e803f0526151400a838503b61e6201fc003006e16b49cd92851266139c94b80470089003623d8037003a1ef4260803f0082000c23d9311021e16b42d78933006e4a1404a801d0f7a13049cd8051008a00342a2929709da4e246308771148a2944542872f0fe50036006929701520ee42c58e9b25ad003600185af003a065c03c8293010e08dc7a3854904420efc1dc858b001a01842a98eca8083000c01b803f0b5a4e6c2d78933056618f431b82a5027201040f08d35008b000c2d785ad1f8a0ef47a093b90029010e74f8fc5012d010601b8849250a0a4c7a593992252010404b403f800600dc2d6939b09424a1201bc2ed26be424200ec003003a0bb4021803f03e64244951901d01fa073c02888dd006e043493a8efe807f000c02185ad126613bc2d7801d007e4a149cd8499000207b402282932732275c0208bf9150a01260018691112605d2022c003007e007402185ad27364a14499800103da212424c856f18764e1c34884ef0cea18dc78e82b3021e09349c4843d0e422992021c003003a00fc61d869100161e249c3928503ce01bc63e84eb271212640dd8c7506423c741b6404184e2010200ec01d007f08f4001401d803a0c0c9518003001613bc150869100f615aa019cff51d6d00be75a8023844a3aea00ec00318760074010c2b30f9247ba00ec00318764c4409884ef0f123d7a00bd1bf0005004e3c48027250a44ec0378c768023270429689c88017000c15080110ce64a8c028866700161e2400b801d00263d54129401d8006005c008867305424a8c333866d004e0aec80e86a1112a18fc010868d00fe1b6c84880d304ce4edc2479030802f000c00886732546407400b86a1003a008400180110cda43342da402180a2061c2908f65020213c200ec003002219cc9518017022a1a8401382a11a8e199c336901d1e9a22cc7be83450b6a12544148c8d03fd005e00180110ce64a8c0288667004e16d400985fd2049004e31c846301fd004615080271a8e) (ReplayFast.packedGroup 6 0x3cba03bc005117101b6002836c80d700140354067800a2dea031c005143101860028b8480bf0014598404f800a299a01dc005170100d60028b8680630014552402f80aa39da015c1eb0dee4aa2011c6a708ba35540a68c52803f001403582bf170d004e0028012803b001403d80e50a42004a00dc1ed008d003e0028b790c8a487c0108a79094a4d12004d2710089001e05680670bba0182002c051000a00bc01484730c7211e41b08369000e40743fa80311eca007c0b28034800f003c00380091fe1001e0178077001e01947768007001e0024052852d0251001e094802f00ee003c0328eed001200bc03b8007001e018c05284c1003637ec0e080bf009e0254036400f801e00ec054400f8012003c01d8b94801f00ec00485410012009c02e802b000e008c555867900ca092c094800f0886031c0278a79016a0a7c004801d14f20174031922717762efc5a6805f1e5100ee03f851d007615aa066cdf50115032e037821300a2322200cc06f003103262f382a1014208647f281c48113025c26680a88003022400040ab83aa0002028c0510001017e284850d169900d6055805f210208c2016c5db036e376406c400d836200340324013802625a200fc035005a007c07140c38186299203fc07f0001022603c8088818b025c0dd809c801f00140048399203e111c238400d801a003a061c00d24ad03060068170817f003419140bd801a0952001c831000502ee0069284816f00340cb40b5801a1e2a057c00d12a902b60068ac48157003459440a9801a1ef2052c00d270d02860068d46813f00346f8409d801a126204dc00d273502660069398812f00349c44095801a220a049cdbd000502469908002811f003498c408da2b6000a045d2750005021e90a8002810b13bc001408389ce000a03fc66f000501ee348800280f3195c001407789da000a039c00d159101c6006894080db0034437406b801a2b5a033c00d158d0196006830280c30034575405f801a0c2202ec5ad0005016e2d4800280ab003414940518ce6000a025c00d13f5011e0068a50808b003457a4043801a2bba01fc00d15e100f60068ae8807713ac001403780262592019c213040a2de2017c009004d00ae001800909da009e04480008043008401589bb0c8a009a015c003000223bc0024027801a000c0198037005e002c0138903135227240e08999099a05fc08989c10056139c5f94037801a000c0198903004e27244e685dd0bae177c4dc89d31326008c09485fd1e2226ea019c0210a4e26e401985dd139900ce00680210a4a26ec01389c90c8a141c4d481c11332235c4ce803305ce09544c94033804e27240108525137604a421f84cd0cee149c4dc8cb51399008601089cc805f003401389c9120614544d481c113322674181928517e2235a010c00d1352009c4e481c11332190c01789b90046487c01980370042235c9de899c806f00340018033005e26e42f680271392008c4dd84cd243e26a40e089031f0a044c01b803b06ee274a01dc00d0c8607042eb8f1900564a1201bc00300022fcc3388f3a8067000c0068027005e26e4011921f135227240e089932416274c0eb8293103e1c9c5f78256805f00344d480271392144c4cc86430382177446b899d07b2027c001800d1352009c4e481c113260b9c017868f13a6075c149842d103e1c9c5fe8570805f00344d4899305ce009c4e481c10bba43344e981d7085a1f0a013c1ef004d00a61588000804f000c0068025137227342ee8643106e26a40008033004e26ec0048029011216b40c58561120606dc78c82ed03ca4a12013c003006600944e68027137211441ab802f0b5a14cc4e740338006003434889a91f0a0b9c29092cf132500be006800b0082084c1b692851dc900a600180250c2d009e0018025137212d427284ef09d627044dd8517041a22643b687a30e8a1d5c35589cd001a000c10685171352177466089cf0b5215d44e981d101260f9c787811b0bde0f244c98379213200a2012c00322b6147c001800123c20222011c0010012018c04440218006177c2eb899326c6274a00ec00d000600043c4800b0082272404487bd00de00245bc86730033084c6444015800601bc60e86731851004e0d38b811376003456b8013025219dc0e44013825200340018ad714ce2e1c2d785a900162e145488aa4802307bc02b400d80060b14000c003004616b400180190d264d640068023002a139c987801117b2000400e81290a82004c8c3401980220034184830325460a849ae89a2802b000c008800d00321fbc92e9017079d0036013800d004200549888dd6802b009400a802727ce2e6a013c0250046005400e8bbf0006139c0068ad4804b000c2d6802380222f64001802f004a16a4020800d0f1231cc013800100463ad4019832f00f23aec02f80368067000c2d489d3001a1e2463980271d7608441198ebd1d6e0e5c1d9807923f900be020800d0f1231cc00480231d6a3aec1198032804701040068789004631ca012c041001a1e24639802f001a01043c48c73004a3adc01f80091fe90096020800d0f1200f46394015801a162400a8789008231cc01d8025007f496c017403b801a00540208589002207f4000803b25be00243c48c731d7608947fa8eb4807700343c48c730b12009480d802e804b00343c4803f18e5)) (q (ReplayFast.packedGroup 6 0x144c1400b802615bc91c800b1316058c5af400b801e008413b800a8013000c0008bbf010a0334004400380020044001801900ba008400e8bd11792175c004807d00290076000805d007e000e000804d0006007403a80210b12004400f8045008e010c26688430045007e00884cd003d008e49981ed0049007e001854d003e007403a80210b1207048238933004a07b45428027004500960018001077a0f0c02880b0803f01440108bcd000a29f413b898303da06745568ae1017a00ba00ec011096e00740128a7d0382007a012c0030002006400884b70ade02cc00e83c30a9a00842c481c1208e007c53289e1150a202c4998022803f000c23d839f025e024a00ec00300a211ec1cf80210b12011c0f6812f12663712008c03b00020174000806b03820184009801f009a00d2007c0690007000402e8002801b0174000400380020034001804d000a260c53e804300422f340288277033a2ab415080bd014201540df40058002008453e81ed0076010c0db817f173201340418bcd04ee06745568ae1019228d402a8bf50059000e0008003003a0004001800d0022003c0ef81fb000a0004010856f03da0094026898a804b00040098113036e006401484cd17860234012402980a238ca007c0010042003c45f804d147d003e0008005809a2a12001c011001a008400286050bae01440018277001e01540148921117a2782014c0130c86008445f819d122600a44f6851911a2051c15080a117d5003e00680110006077c0fd802104ee175c0098643001e008c0158cc106ae1e9491281288047014401080c7011e38cc5f981ed03922482007c02104ee181402885d70026190c002814f029a1334011802b14f2003c55581ed0542028402c402b800202344ad82e9014e1cd2011c0130ade00e439040038002004c010856f008e01c442181130096077c0fd8003099a00f40468129041601ca001c021008e210c02581ed00e2014400993d500e6000c0478e328023003401080050022008c013806b008e19440f688430096047403980c10a2e4f4c6608ffd027e1e94389876f124e0b02013c60500a2008413b802700aa2ffc01482e7010201240634029804227840f6819d1cee2b844f640278ade0474014804f016a29941ab8297004d00a608e802104ee15bc0ce8027817a0244094803115421b0c5554023829e0534011801f8c0a0084035801f009e411c0ce8063017a00c2011c60500421334011803d001e411c55580bd1459008e010856f011600e4390802300e6011c2f688430095008e0109047015a02445074011801a00842b780050022008c00c8035150a22fc0a68a3f023a0096094820b16bd008e00e800080230004008801d809a0112008c00d0ade0014008801d029200640008035178642940468b5e803b00340088021208e006451f809117850046010856f0382411c00c8035147e04745af86c302510036002800d00322f42006c009007e008413b8051001a004400e8727167203345df401d979200240308ffd002b02b45ad40118012004401f400d80422f24004803f00c2053c006801185ce0b8451d80bd155d003609486770a16015a004c00100c200fc5e48021015e262428c81b7009a00445e84005803a00542a6800918b200340f9800518a6155464340158002002425a805d002a01e402680210046007462c800d03e602a498e8c650172009463782770079009600680b70049008e0008015001212d404a801d004614fc2b1401d803a0022011c009096a316400681350de607cc03b8023012e0274061835718aa052c61040258de6008a00ec4b5038900560048015004a019400484b5003a049414c80970976029200ec02500ca002425a801d097602940148022803b00940328009096a007404b8c38804b002425a80291dfa0dc200cc04d0001005606784bb1729002e90290de80130144010800100ba24cc000800900ba00fc634801b001300040268009191200340e2400985da008400482a115c202846348c41056e2a1413b8c7121260152004c00100422f6c02e8009013a026c04b827718e201548908c6903da2914170807f0a66141c06180570a4e00940474001805618142da878900a2002c00c8097042600840378001004e1fb406280d50156014c00a8113013d0066020878900561814028802100de0064644806b006609dc63780550006321c11a806d190500ae020800b0f1200ac03580d900d60224005878901760314109806f01aa01b4043809f017e044c0288c28805700ac02d800b00420024033805f006d019e028800b001200840208789006601bc644405f80a2033201bc0d3006d00ae02f80670042002c03d81bb0056034a03dc04100161e2404e80ca805701bc109802b0132028c1e5811d013d019e01a85e900f6004a02fc06701ae008400580970076013c018805f01a2177441240d98042002406540d780161e24036808901760314037821301ab014464940d380821e2406540678042002c04d80410f12034c037806700da22dc64140d38016026c044c0410f12032c0104005800a0222019c005006502ae00280aa818b00140624037800a00da068c0050569030600280c0819f00145bc40c7800a487a03fc07f259d014e0028052817f001451440b5800a49fa056c07f1979025e0028096812b01fc77b407b80fe) (q (ReplayFast.packedGroup 1 0x6c5bb4003800a000c01e40058002017400c800f000600240108005177629e425281ed16ed00160008009010a006402f80170a3e04a4009843f0016) (ReplayFast.packedGroup 0 0x8005008500060068005007e0004001800f0042001400c808d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29617 : (runProg 6 (evenMask 217) (s29617,get4 s29617 0) p29617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h91 h94 h104 h109 h114 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,(R (R Z5257 u63 63) u127 127),Z976,Z976⟩,⟨Z1975,(R Z6533 u28 28),Z1975,Z1975⟩,⟨(R u117 Z2864 117),(R (R Z7297 u28 28) u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1207,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1207,Z1207⟩,⟨Z2198,(R Z6847 u28 28),Z2198,Z2198⟩,⟨(R u62 Z3192 62),(R (R Z7592 u28 28) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4919 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u91 91),(R (R Z5662 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2319,Z6968,Z2319,Z2319⟩,⟨Z3524,Z7827,Z3524,Z3524⟩⟩,⟨⟨Z676,(R Z5044 u114 114),Z676,Z676⟩,⟨Z1790,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1790,Z1790⟩,⟨(R Z2581 u52 52),(R Z7134 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4142 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5286 u109 109) u114 114),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R (R Z4550 u63 63) u127 127),Z290,Z290⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5541 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2230,(R Z6874 u104 104),Z2230,Z2230⟩,⟨Z3319,(R Z7696 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1650,(R (R Z5707 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u126 Z2390 126),Z7019,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3606⟩,⟨⟨(R u7 Z719 7),(R Z5116 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R (R Z5816 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u116 Z2648 116),(R Z7166 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z5312 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6760,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7439 u80 80) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4619 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),Z5599,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2249 12),Z6898,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,(R Z7740 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4990 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1698 65),(R Z5730 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7050,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3649⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1859,Z5850,Z1859,Z1859⟩,⟨(R u117 Z2755 117),(R Z7217 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4358 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5461 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2163,(R Z6792 u80 80),Z2163,Z2163⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7469 u80 80) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1504 62),(R (R Z5626 u109 109) u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2271,Z6924,Z2271,Z2271⟩,⟨Z3451,(R Z7767 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z625,Z5014,Z625,Z625⟩,⟨Z1740,(R (R Z5752 u63 63) u127 127),Z1740,Z1740⟩,⟨(R Z2501 u104 104),(R Z7079 u80 80),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3692⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1935,Z6055,Z1935,Z1935⟩,⟨(R u62 Z2792 62),(R Z7254 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z6716 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7302 u80 80) u104 104),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4475,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5509,Z1222,Z1222⟩,⟨Z2210,Z6852,Z2210,Z2210⟩,⟨(R u126 Z3202 126),Z7601,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4926,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5670,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2351 62),Z6979,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3534⟩,⟨⟨Z687,(R (R Z5050 u63 63) u127 127),Z687,Z687⟩,⟨Z1797,(R (R Z5788 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2613,Z7141,Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1099 u18 18),Z5295,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2041,Z6744,Z2041,Z2041⟩,⟨(R u57 Z2943 57),(R Z7388 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z294,Z4562,Z294,Z294⟩,⟨(R u121 Z1280 121),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6885,Z2236,Z2236⟩,⟨Z3333,Z7708,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z497 12),Z4972,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5711 u114 114),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2396 u109 109),(R Z7028 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3616⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,(R (R Z5825 u109 109) u114 114),Z1829,Z1829⟩,⟨(R u116 Z2697 116),Z7182,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4316 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R Z5432 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R (R Z7446 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R (R Z5607 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2253,Z6905,Z2253,Z2253⟩,⟨Z3388,(R Z7745 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z557 12),(R Z4996 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1704 65),Z5735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),Z7059,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3663⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1871,Z1871⟩,⟨(R u117 Z2764 117),(R Z7228 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R (R (R Z4366 u63 63) u91 91) u127 127),Z141,Z141⟩,⟨Z1182,(R Z5474 u91 91),Z1182,Z1182⟩,⟨Z2173,Z6814,Z2173,Z2173⟩,⟨(R u116 Z3106 116),(R (R Z7482 u80 80) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4726 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1516 62),(R (R Z5637 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2279,(R Z6933 u80 80),Z2279,Z2279⟩,⟨Z3458,Z7779,Z3458,Z3458⟩⟩,⟨⟨Z646,(R (R Z5020 u63 63) u127 127),Z646,Z646⟩,⟨Z1753,(R (R Z5760 u63 63) u127 127),Z1753,Z1753⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7102 u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3708⟩,⟨⟨Z922,(R Z5229 u114 114),Z922,Z922⟩,⟨Z1948,Z6127,Z1948,Z1948⟩,⟨(R u126 Z2812 126),Z7262,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4117 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z5270,Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z6726 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,(R Z7333 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨(R Z1229 u84 84),Z5519,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,(R Z6858 u104 104),Z2219,Z2219⟩,⟨(R u126 Z3302 126),(R Z7623 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z444 12),Z4935,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z6989,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3572⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5071 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1813,Z5799,Z1813,Z1813⟩,⟨(R Z2637 u52 52),(R Z7147 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4178 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1103 82),(R Z5300 u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2050,(R Z6749 u80 80),Z2050,Z2050⟩,⟨(R u57 Z2948 57),(R Z7414 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z298,(R (R Z4587 u63 63) u127 127),Z298,Z298⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5585 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2240,Z6890,Z2240,Z2240⟩,⟨Z3351,(R Z7723 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z519,Z4980,Z519,Z519⟩,⟨(R u1 Z1666 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2405,(R Z7038 u80 80),Z2405,Z2405⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R Z5138 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u52 52),(R (R (R Z5836 u63 63) u109 109) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R Z2713 u114 114) 116),(R (R Z7192 u28 28) u80 80),(R u116 (R Z2713 u114 114) 116),(R u116 (R Z2713 u114 114) 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4334 u91 91),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1148 7),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z6783 u28 28) u80 80),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1472,Z5612,Z1472,Z1472⟩,⟨(R u12 Z2257 12),Z6911,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3433,(R Z7753 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5005,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1723,(R Z5740 u114 114),Z1723,Z1723⟩,⟨Z2461,(R Z7071 u80 80),Z2461,Z2461⟩,Z3671⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5190 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1897 u53 53),(R (R Z5867 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7243 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨Z164,(R (R Z4417 u63 63) u127 127),Z164,Z164⟩,⟨Z1195,(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),Z1195,Z1195⟩,⟨(R Z2183 u122 122),Z6835,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3116,Z7570,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4731 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1555,(R (R Z5646 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2290 u76 76),(R Z6937 u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3501,Z7793,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u109 109),(R Z5029 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1761 u114 114),(R Z5768 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2515 57),Z7119,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3715⟩,⟨⟨Z938,Z5236,Z938,Z938⟩,⟨Z1957,(R Z6313 u80 80),Z1957,Z1957⟩,⟨(R Z2848 u53 53),(R Z7273 u104 104),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4130 u84 84) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1058 117),(R (R Z5276 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),Z6735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2917 116),Z7344,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z271,Z4518,Z271,Z271⟩,⟨(R Z1233 u84 84),Z5533,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2223,Z6865,Z2223,Z2223⟩,⟨(R u126 Z3306 126),(R Z7688 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4954 u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5697 u63 63) u114 114) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z7003,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1817,Z1817⟩,⟨(R u116 Z2644 116),Z7157,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4199,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1115 82),Z5305,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2055,Z6755,Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R (R Z7434 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4604,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1361,Z5591,Z1361,Z1361⟩,⟨Z2245,Z6894,Z2245,Z2245⟩,⟨Z3375,(R Z7735 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4984,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5725 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2426 u63 63),Z7046,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3642⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 Z1852 116),(R Z5841 u114 114),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7196 u80 80),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4346 u91 91) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5455 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,(R Z6787 u80 80),Z2159,Z2159⟩,⟨(R u121 Z3058 121),(R Z7458 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4686 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5618,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),Z6919,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,(R (R Z7760 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z615,Z5010,Z615,Z615⟩,⟨Z1732,Z5745,Z1732,Z1732⟩,⟨(R Z2477 u64 64),(R Z7075 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3677⟩,⟨⟨(R u65 Z853 65),(R Z5209 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z5959,Z1924,Z1924⟩,⟨(R u62 Z2786 62),(R Z7249 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4423,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1201,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1201,Z1201⟩,⟨(R Z2188 u122 122),(R Z6842 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4910 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1564,Z5653,Z1564,Z1564⟩,⟨(R Z2294 u76 76),(R Z6945 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3510,(R Z7818 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z655,(R Z5036 u114 114),Z655,Z655⟩,⟨Z1765,(R (R Z5773 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z7128 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R Z966 u84 84),Z5245,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),(R Z6495 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2852 117),(R Z7284 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4062 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4078,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5258,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1976 u104 104),(R Z6611 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2876 u127 127),(R Z7298 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4468 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z5506 u91 91),Z1210,Z1210⟩,⟨Z2204,Z6848,Z2204,Z2204⟩,⟨(R u62 Z3193 62),(R Z7593 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5663,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2320,Z6971,Z2320,Z2320⟩,⟨Z3528,(R Z7834 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z678,(R (R (R Z5046 u63 63) u114 114) u127 127),Z678,Z678⟩,⟨Z1791,Z5781,Z1791,Z1791⟩,⟨(R (R Z2582 u18 18) u52 52),Z7137,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4146 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z5290 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),(R Z7359 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,(R (R Z4551 u63 63) u127 127),Z291,Z291⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5544,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2233,Z6878,Z2233,Z2233⟩,⟨Z3321,Z7699,Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),Z4966,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5708,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2391 126),(R Z7022 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5120 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R (R Z5817 u109 109) u114 114),Z1823,Z1823⟩,⟨Z2651,Z7167,Z2651,Z2651⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4249 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5418 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7440 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4642 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),Z5601,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,Z6900,Z2250,Z2250⟩,⟨Z3384,(R Z7741 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z551 12),Z4991,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1700 65),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u109 109),Z7055,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3651⟩,⟨⟨Z778,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z778,Z778⟩,⟨(R u116 Z1860 116),(R (R Z5851 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u117 Z2757 117),(R Z7222 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4360 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5462 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R Z6808 u28 28),Z2166,Z2166⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7470 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4698,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1509 62),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2273,Z6926,Z2273,Z2273⟩,⟨Z3452,Z7769,Z3452,Z3452⟩⟩,⟨⟨Z626,(R Z5015 u114 114),Z626,Z626⟩,⟨Z1743,Z5754,Z1743,Z1743⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7097 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3694⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),Z5222,(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1936,Z6059,Z1936,Z1936⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7256 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4102,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5265,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z6721 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7303 u80 80),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4478,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z5510,Z1223,Z1223⟩,⟨Z2212,Z6853,Z2212,Z2212⟩,⟨(R u126 Z3207 126),Z7608,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5671 u63 63) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2354 62),Z6986,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3545⟩,⟨⟨Z696,(R (R Z5055 u63 63) u127 127),Z696,Z696⟩,⟨Z1799,(R Z5789 u109 109),Z1799,Z1799⟩,⟨Z2632,Z7142,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4163 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,Z5296,Z1100,Z1100⟩,⟨Z2042,Z6745,Z2042,Z2042⟩,⟨(R u57 Z2945 57),(R Z7389 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,Z4570,Z295,Z295⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5571 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2237,(R Z6886 u80 80),Z2237,Z2237⟩,⟨Z3335,Z7709,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z499 12),(R Z4973 u114 114),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5712,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2401,(R Z7030 u104 104),Z2401,Z2401⟩,Z3617⟩,⟨⟨(R u71 Z742 71),(R Z5129 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z1831,Z1831⟩,⟨(R u116 Z2698 116),Z7184,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4318 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5433 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6775,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R (R Z7447 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z5608,Z1461,Z1461⟩,⟨Z2254,Z6906,Z2254,Z2254⟩,⟨Z3390,(R (R Z7749 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z559 12),Z4997,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨(R (R Z2453 u109 109) u127 127),Z7064,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3665⟩,⟨⟨(R u1 Z827 1),(R (R Z5180 u84 84) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5860 u114 114),Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7238 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1184,(R (R Z5475 u91 91) u114 114),Z1184,Z1184⟩,⟨Z2175,Z6815,Z2175,Z2175⟩,⟨Z3107,(R Z7483 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4727 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1520 62),(R Z5640 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2280,(R Z6934 u80 80),Z2280,Z2280⟩,⟨Z3472,(R Z7787 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z647 u109 109),Z5022,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1756,(R Z5761 u109 109),Z1756,Z1756⟩,⟨(R (R Z2506 u80 80) u104 104),Z7103,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3710⟩,⟨⟨Z924,Z5233,Z924,Z924⟩,⟨Z1949,Z6191,Z1949,Z1949⟩,⟨(R u126 Z2813 126),Z7265,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4118 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R Z5271 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),Z6731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2909 116),Z7334,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z268,Z4502,Z268,Z268⟩,⟨(R Z1230 u84 84),(R (R Z5520 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2220,Z6859,Z2220,Z2220⟩,⟨(R u126 Z3303 126),Z7627,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4936 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5688,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),(R Z6992 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3574⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1814,Z5800,Z1814,Z1814⟩,⟨(R u116 Z2640 116),Z7152,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1108 82),(R Z5301 u114 114),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2052,Z6751,Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z7419 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4590 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5586 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2241,(R Z6891 u28 28),Z2241,Z2241⟩,⟨Z3353,Z7727,Z3353,Z3353⟩⟩,⟨⟨Z532,Z4981,Z532,Z532⟩,⟨(R u1 Z1672 1),Z5718,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,Z7042,Z2406,Z2406⟩,Z3632⟩,⟨⟨(R u71 Z749 71),(R (R Z5140 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1846,Z1846⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),(R Z7193 u80 80),(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4338 u91 91) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5444 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R Z6784 u80 80),Z2145,Z2145⟩,⟨(R u57 Z3034 57),(R (R Z7452 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4670 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,Z5614,Z1484,Z1484⟩,⟨(R u12 Z2258 12),(R Z6912 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3437,(R (R Z7754 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5006 u114 114),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1724,(R Z5741 u114 114),Z1724,Z1724⟩,⟨Z2463,(R (R Z7072 u28 28) u80 80),Z2463,Z2463⟩,Z3672⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u117 Z1900 117),(R (R Z5868 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7244,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨Z180,(R (R Z4419 u63 63) u127 127),Z180,Z180⟩,⟨Z1197,(R (R Z5488 u91 91) u114 114),Z1197,Z1197⟩,⟨(R Z2185 u122 122),(R Z6839 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u116 Z3117 116),Z7572,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4732 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1556,Z5650,Z1556,Z1556⟩,⟨(R Z2291 u76 76),(R Z6938 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3503,(R Z7798 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z652,(R (R Z5030 u109 109) u114 114),Z652,Z652⟩,⟨(R Z1762 u114 114),Z5769,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2516 57),Z7121,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3716⟩,⟨⟨Z940,Z5237,Z940,Z940⟩,⟨Z1959,(R Z6335 u80 80),Z1959,Z1959⟩,⟨(R (R Z2849 u53 53) u63 63),Z7274,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4135 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),Z5278,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),Z6737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2922 116),Z7350,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z287,(R Z4523 u109 109),Z287,Z287⟩,⟨(R Z1234 u84 84),Z5537,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2224,Z6866,Z2224,Z2224⟩,⟨(R Z3315 u127 127),(R Z7690 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4959 u91 91),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1637,(R (R Z5701 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u62 Z2368 62),Z7005,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R Z5103 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R (R Z5810 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u116 Z2645 116),(R Z7158 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4200,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R (R Z5306 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2083,Z6756,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7435 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4610,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),Z5596,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2246 12),Z6895,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3376,(R (R Z7736 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4985 u114 114),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5726 u109 109) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u63 63),Z7047,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3644⟩,⟨⟨Z774,(R (R (R Z5156 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨Z1853,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1853,Z1853⟩,⟨(R u116 (R (R Z2718 u84 84) u114 114) 116),(R (R Z7197 u80 80) u104 104),(R u116 (R (R Z2718 u84 84) u114 114) 116),(R u116 (R (R Z2718 u84 84) u114 114) 116)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4348 u91 91) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5457 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,(R (R Z6788 u80 80) u104 104),Z2160,Z2160⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7460 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5623,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),Z6920,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3446,(R (R Z7762 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z618,(R (R Z5011 u63 63) u127 127),Z618,Z618⟩,⟨Z1734,(R (R Z5746 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2480 u64 64),(R Z7076 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3689⟩,⟨⟨(R u65 Z854 65),(R Z5211 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6015,Z1925,Z1925⟩,⟨(R u62 Z2787 62),(R Z7250 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4434,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1202,(R (R Z5494 u91 91) u114 114),Z1202,Z1202⟩,⟨Z2189,(R (R Z6843 u28 28) u104 104),Z2189,Z2189⟩,⟨(R u62 Z3181 62),(R Z7589 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4911 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1577 u63 63),Z5656,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2310,(R Z6961 u28 28),Z2310,Z2310⟩,⟨Z3512,Z7820,Z3512,Z3512⟩⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨Z1773,(R Z5774 u114 114),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7130 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5246 u63 63) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1972 u104 104),Z6497,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2854 117),Z7287,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5260 u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,⟨Z2878,(R Z7299 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4471,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1212,Z1212⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7594 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4923,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5665,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2321,(R Z6972 u28 28),Z2321,Z2321⟩,⟨Z3530,(R Z7843 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z683,Z5048,Z683,Z683⟩,⟨Z1793,(R (R Z5782 u63 63) u127 127),Z1793,Z1793⟩,⟨(R (R Z2584 u18 18) u52 52),Z7138,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1097 u18 18),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2023 71),Z6742,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7364,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R (R Z4552 u63 63) u127 127),Z292,Z292⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5550 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2234,Z6882,Z2234,Z2234⟩,⟨Z3326,Z7701,Z3326,Z3326⟩⟩,⟨⟨Z493,Z4967,Z493,Z493⟩,⟨(R Z1654 u94 94),(R Z5709 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2393 126),Z7024,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3614⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5821 u109 109),Z1825,Z1825⟩,⟨Z2656,(R Z7173 u80 80),Z2656,Z2656⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4251 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z6764 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7444 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1433 90),(R Z5602 u114 114),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2251 12),Z6901,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3385,(R (R Z7743 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z553 12),Z4992,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1701 65),(R Z5732 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7056,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3656⟩,⟨⟨Z782,(R (R Z5172 u84 84) u114 114),Z782,Z782⟩,⟨(R u116 Z1864 116),(R (R Z5852 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u117 Z2758 117),Z7223,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4362 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,Z6809,Z2167,Z2167⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7476 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4706 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1510 62),(R Z5632 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2274,Z6928,Z2274,Z2274⟩,⟨Z3454,Z7772,Z3454,Z3454⟩⟩,⟨⟨Z628,Z5018,Z628,Z628⟩,⟨Z1749,(R Z5755 u114 114),Z1749,Z1749⟩,⟨(R Z2503 u80 80),Z7098,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3696⟩,⟨⟨Z919,Z5224,Z919,Z919⟩,⟨Z1937,Z6089,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7258,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4112,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1046 u53 53),Z5266,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),Z6723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7304 u80 80),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4486,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,Z5511,Z1224,Z1224⟩,⟨Z2216,Z6856,Z2216,Z2216⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7609,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z436,(R Z4931 u114 114),Z436,Z436⟩,⟨Z1606,Z5673,Z1606,Z1606⟩,⟨(R u62 Z2356 62),(R Z6987 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3546⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5056 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1805,Z1805⟩,⟨(R Z2634 u52 52),Z7145,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4166 u84 84) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u18 18),(R (R Z5297 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2044,Z6747,Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7396,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,Z4582,Z296,Z296⟩,⟨(R u90 Z1317 90),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2238,Z6888,Z2238,Z2238⟩,⟨Z3337,Z7714,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z500 12),Z4977,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨Z2402,Z7035,Z2402,Z2402⟩,Z3618⟩,⟨⟨(R u71 Z745 71),(R Z5131 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,(R Z5830 u109 109),Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R Z7189 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4322 u91 91),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1143 7),(R (R Z5437 u91 91) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6780 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4650 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1469,Z5610,Z1469,Z1469⟩,⟨(R u12 Z2255 12),(R Z6907 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3425,(R Z7750 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5001 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1712,(R (R Z5737 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2454,(R Z7069 u80 80),Z2454,Z2454⟩,Z3668⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1894 u53 53),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7240,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1189,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1189,Z1189⟩,⟨Z2177,(R Z6829 u28 28),Z2177,Z2177⟩,⟨(R u116 Z3114 116),(R Z7485 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4728 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z5641 u114 114),Z1553,Z1553⟩,⟨Z2282,(R Z6935 u80 80),Z2282,Z2282⟩,⟨Z3498,(R Z7788 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u109 109),Z5027,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1759 u114 114),(R (R Z5762 u109 109) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2507,Z7104,Z2507,Z2507⟩,Z3712⟩,⟨⟨Z926,(R (R Z5234 u63 63) u127 127),Z926,Z926⟩,⟨Z1950,(R Z6305 u80 80),Z1950,Z1950⟩,⟨(R u126 Z2818 126),Z7266,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4119 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,Z5274,Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2911 116),(R Z7338 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z269,(R (R Z4510 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1231 u84 84),(R (R Z5531 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2221,Z6860,Z2221,Z2221⟩,⟨(R u126 Z3304 126),(R (R Z7647 u28 28) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4952 u91 91),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1630 u64 64),Z5691,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2364 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3575⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5090 u84 84) u91 91),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1815,(R (R Z5801 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u116 Z2642 116),(R Z7153 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1109 82),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2053,Z6753,Z2053,Z2053⟩,⟨(R u121 Z2956 121),(R Z7420 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4594,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1355,Z5588,Z1355,Z1355⟩,⟨Z2242,Z6892,Z2242,Z2242⟩,⟨Z3372,(R Z7733 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4982,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1674 1),Z5723,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2408,(R Z7043 u28 28),Z2408,Z2408⟩,Z3633⟩,⟨⟨(R u71 Z751 71),(R Z5141 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),(R Z5838 u114 114),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R (R Z2715 u84 84) u114 114) 116),(R Z7194 u80 80),(R u116 (R (R Z2715 u84 84) u114 114) 116),(R u116 (R (R Z2715 u84 84) u114 114) 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4342 u91 91),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1158 71),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z6785 u80 80),Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R (R Z7456 u80 80) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4671 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,Z5615,Z1487,Z1487⟩,⟨Z2259,Z6914,Z2259,Z2259⟩,⟨Z3439,(R Z7756 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨Z1726,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1726,Z1726⟩,⟨Z2472,(R Z7073 u80 80),Z2472,Z2472⟩,Z3674⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),(R (R Z5872 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2772,Z7245,Z2772,Z2772⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4420 u63 63) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1199,(R Z5491 u91 91),Z1199,Z1199⟩,⟨(R Z2186 u122 122),(R Z6840 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3120 u122 122),(R Z7578 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z387,(R Z4904 u84 84),Z387,Z387⟩,⟨Z1558,(R (R Z5651 u63 63) u127 127),Z1558,Z1558⟩,⟨(R Z2292 u76 76),(R Z6940 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩,⟨⟨Z653,(R Z5034 u109 109),Z653,Z653⟩,⟨(R Z1763 u114 114),Z5771,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7123 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3718⟩,⟨⟨Z943,(R Z5241 u114 114),Z943,Z943⟩,⟨Z1968,Z6407,Z1968,Z1968⟩,⟨(R Z2850 u63 63),(R Z7278 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z3971 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4136 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z5283,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u104 104),(R Z7353 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z288,Z4534,Z288,Z288⟩,⟨Z1235,Z5539,Z1235,Z1235⟩,⟨Z2225,(R Z6869 u104 104),Z2225,Z2225⟩,⟨Z3317,(R (R Z7692 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z484,(R (R Z4960 u91 91) u114 114),Z484,Z484⟩,⟨Z1639,Z5705,Z1639,Z1639⟩,⟨(R u126 Z2386 126),Z7013,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,Z5814,Z1819,Z1819⟩,⟨(R u116 Z2646 116),Z7160,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4207,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1121 82),Z5310,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2086 57),Z6757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z7436 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5597 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R Z6896 u104 104),Z2247,Z2247⟩,⟨Z3378,(R Z7737 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z547 12),Z4986,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1694 65),(R Z5727 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,(R Z7048 u104 104),Z2432,Z2432⟩,Z3645⟩,⟨⟨(R u12 Z775 12),(R Z5158 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u116 Z1854 116),Z5844,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u117 Z2746 117),(R Z7198 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4350 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5458 u91 91) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z6789 u80 80),Z2161,Z2161⟩,⟨Z3071,(R Z7461 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5624 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2269,(R Z6922 u28 28),Z2269,Z2269⟩,⟨Z3447,(R Z7763 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z620,Z5012,Z620,Z620⟩,⟨Z1735,Z5750,Z1735,Z1735⟩,⟨Z2481,(R (R Z7077 u80 80) u104 104),Z2481,Z2481⟩,Z3690⟩,⟨⟨(R u65 Z856 65),(R (R Z5216 u91 91) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z6035,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R (R Z7252 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩⟩,⟨⟨⟨Z194,Z4450,Z194,Z194⟩,⟨Z1205,(R (R (R (R Z5498 u63 63) u91 91) u114 114) u127 127),Z1205,Z1205⟩,⟨Z2194,(R Z6844 u28 28),Z2194,Z2194⟩,⟨(R u62 Z3183 62),(R Z7590 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4913 u84 84) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1581,Z5658,Z1581,Z1581⟩,⟨Z2316,Z6965,Z2316,Z2316⟩,⟨Z3515,(R Z7823 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z663,(R (R Z5041 u63 63) u127 127),Z663,Z663⟩,⟨Z1787,(R Z5776 u114 114),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7132 u28 28) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5248,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1973 u104 104),(R Z6515 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2855 117),(R Z7294 u80 80),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4090 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5262 u114 114),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z7301 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1217,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1217,Z1217⟩,⟨Z2209,(R Z6851 u104 104),Z2209,Z2209⟩,⟨(R u126 Z3201 126),(R Z7596 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4924,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u127 127),Z5667,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,⟨Z3531,(R Z7845 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z685,Z5049,Z685,Z685⟩,⟨Z1796,(R (R Z5787 u63 63) u127 127),Z1796,Z1796⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7140 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4154 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1098 u18 18),(R Z5292 u114 114),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2038,(R Z6743 u104 104),Z2038,Z2038⟩,⟨(R u57 Z2942 57),Z7366,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z293,Z4554,Z293,Z293⟩,⟨(R u121 Z1279 121),(R (R Z5558 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6884,Z2235,Z2235⟩,⟨Z3328,Z7702,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z496 12),Z4969,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5710,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2394 126),Z7026,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3615⟩,⟨⟨(R u7 Z723 7),(R Z5125 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1827,Z1827⟩,⟨Z2665,(R Z7178 u28 28),Z2665,Z2665⟩,Z3783⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4252 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1137 7),(R Z5431 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z6769 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R (R Z7445 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5605,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2252 12),(R Z6902 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,(R Z7744 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z555 12),Z4993,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1703 65),Z5733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7058 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3661⟩,⟨⟨(R u1 Z823 1),(R Z5176 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u104 104),(R Z5854 u114 114),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u117 Z2761 117),Z7224,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4365 u63 63) u91 91) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2169,(R Z6813 u104 104),Z2169,Z2169⟩,⟨(R u116 Z3105 116),(R (R Z7479 u80 80) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4707 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1515 62),Z5636,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,Z6929,Z2276,Z2276⟩,⟨Z3456,Z7778,Z3456,Z3456⟩⟩,⟨⟨Z631,Z5019,Z631,Z631⟩,⟨Z1751,Z5759,Z1751,Z1751⟩,⟨(R (R Z2504 u80 80) u104 104),Z7100,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3707⟩,⟨⟨Z921,Z5225,Z921,Z921⟩,⟨Z1945,(R Z6111 u80 80),Z1945,Z1945⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7261,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u53 53),(R (R Z5267 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2905 116),(R Z7322 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z247,(R Z4490 u114 114),Z247,Z247⟩,⟨Z1228,(R Z5515 u114 114),Z1228,Z1228⟩,⟨Z2217,Z6857,Z2217,Z2217⟩,⟨(R u126 Z3301 126),Z7614,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z440,Z4932,Z440,Z440⟩,⟨Z1614,(R (R Z5679 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u62 Z2358 62),Z6988,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3550⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5067 u84 84) u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1808,(R Z5796 u114 114),Z1808,Z1808⟩,⟨(R Z2635 u52 52),Z7146,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4170 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u18 18),(R Z5298 u114 114),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2047,Z6748,Z2047,Z2047⟩,⟨(R u57 Z2947 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R (R Z4586 u63 63) u127 127),Z297,Z297⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5580 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2239,Z6889,Z2239,Z2239⟩,⟨Z3339,Z7715,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4978 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,Z7037,Z2403,Z2403⟩,Z3619⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1836,Z1836⟩,⟨(R u116 Z2709 116),(R Z7191 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4330 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5440 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u109 109),(R Z6782 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3032 57),(R (R Z7449 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4654,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1470,(R Z5611 u114 114),Z1470,Z1470⟩,⟨Z2256,Z6909,Z2256,Z2256⟩,⟨Z3427,(R Z7751 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z564 12),Z5002,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1720,(R Z5738 u114 114),Z1720,Z1720⟩,⟨Z2459,(R Z7070 u80 80),Z2459,Z2459⟩,Z3670⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1895 u53 53),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7241,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4372,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,(R (R (R Z5482 u91 91) u109 109) u114 114),Z1193,Z1193⟩,⟨Z2180,Z6830,Z2180,Z2180⟩,⟨(R u116 Z3115 116),(R Z7568 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4730 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1554,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1554,Z1554⟩,⟨Z2285,(R (R Z6936 u28 28) u80 80),Z2285,Z2285⟩,⟨Z3500,Z7791,Z3500,Z3500⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5028 u63 63) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1760,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1760,Z1760⟩,⟨(R u57 Z2509 57),(R Z7118 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨Z932,Z5235,Z932,Z932⟩,⟨Z1956,(R Z6307 u80 80),Z1956,Z1956⟩,⟨Z2825,(R Z7267 u104 104),Z2825,Z2825⟩,(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4120 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z5275,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),(R Z6733 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2913,Z7340,Z2913,Z2913⟩⟩,⟨⟨Z270,Z4514,Z270,Z270⟩,⟨Z1232,Z5532,Z1232,Z1232⟩,⟨Z2222,(R Z6864 u104 104),Z2222,Z2222⟩,⟨(R u126 Z3305 126),(R Z7649 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z473,(R Z4953 u91 91),Z473,Z473⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5692 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z6998 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3579⟩,⟨⟨Z705,(R (R Z5100 u84 84) u91 91),Z705,Z705⟩,⟨Z1816,(R Z5805 u114 114),Z1816,Z1816⟩,⟨(R u116 Z2643 116),Z7154,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z1114 82),Z5304,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2054,(R Z6754 u28 28),Z2054,Z2054⟩,⟨(R u121 Z2957 121),(R Z7425 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4602,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5589,Z1358,Z1358⟩,⟨Z2243,Z6893,Z2243,Z2243⟩,⟨Z3373,(R Z7734 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z541 u76 76),(R Z4983 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1675 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2423,Z7044,Z2423,Z2423⟩,Z3635⟩,⟨⟨(R u12 Z770 12),(R Z5146 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1848,(R Z5840 u114 114),Z1848,Z1848⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z7195 u80 80),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3825⟩⟩,⟨⟨⟨Z88,(R Z4343 u91 91),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5454 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,(R Z6786 u80 80),Z2157,Z2157⟩,⟨(R u121 Z3047 121),(R Z7457 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,(R Z4674 u114 114),Z334,Z334⟩,⟨Z1490,(R (R Z5616 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u12 Z2260 12),(R Z6917 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3441,(R (R Z7759 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z609,Z5009,Z609,Z609⟩,⟨Z1729,Z5744,Z1729,Z1729⟩,⟨(R Z2475 u64 64),(R Z7074 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3675⟩,⟨⟨(R u65 Z851 65),(R Z5208 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),Z5957,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2783 62),(R Z7248 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3864⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4422,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1200,(R Z5492 u91 91),Z1200,Z1200⟩,⟨(R Z2187 u122 122),(R Z6841 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7584,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4908 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1559,(R (R Z5652 u63 63) u127 127),Z1559,Z1559⟩,⟨(R Z2293 u76 76),(R Z6942 u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3509,(R Z7808 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z654,(R (R (R Z5035 u63 63) u109 109) u127 127),Z654,Z654⟩,⟨(R Z1764 u114 114),Z5772,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 Z2547 121),Z7124,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5242,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1969,(R Z6493 u28 28),Z1969,Z1969⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7283 u104 104),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4138 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R (R Z5284 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6739,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),(R Z7356 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z289,Z4546,Z289,Z289⟩,⟨(R u57 Z1248 57),Z5540,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6871,Z2226,Z2226⟩,⟨Z3318,(R Z7693 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z485 90),(R Z4964 u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1641,(R (R Z5706 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u126 Z2388 126),Z7016,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩,⟨⟨(R u7 Z714 7),(R Z5115 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R (R Z5815 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u116 Z2647 116),(R Z7163 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4227,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R Z5311 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6759 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7437 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4618 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5598,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z6897,Z2248,Z2248⟩,⟨Z3380,(R Z7738 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z548 12),Z4989,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1695 65),(R Z5729 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,Z7049,Z2434,Z2434⟩,Z3647⟩,⟨⟨(R u12 Z776 12),(R Z5163 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u116 Z1858 116),(R (R Z5846 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u117 Z2749 117),(R Z7199 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4352 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5459 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,(R Z6790 u80 80),Z2162,Z2162⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7463 u80 80) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5625 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2270,Z6923,Z2270,Z2270⟩,⟨Z3449,(R Z7765 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z621,(R Z5013 u109 109),Z621,Z621⟩,⟨Z1739,(R (R Z5751 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2486,(R Z7078 u80 80),Z2486,Z2486⟩,Z3691⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5220 u91 91),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1931,Z6051,Z1931,Z1931⟩,⟨(R u62 Z2790 62),(R Z7253 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,(R Z5500 u91 91),Z1206,Z1206⟩,⟨Z2196,(R Z6845 u28 28),Z2196,Z2196⟩,⟨(R u62 Z3191 62),(R Z7591 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4914 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1582,Z5661,Z1582,Z1582⟩,⟨Z2318,Z6967,Z2318,Z2318⟩,⟨Z3519,(R Z7824 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z675,(R Z5042 u114 114),Z675,Z675⟩,⟨Z1788,(R Z5777 u114 114),Z1788,Z1788⟩,⟨Z2566,(R Z7133 u28 28),Z2566,Z2566⟩,Z3737⟩,⟨⟨(R Z969 u91 91),Z5251,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u104 104),Z6519,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2863 117),(R Z7295 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29617 ok29617)
