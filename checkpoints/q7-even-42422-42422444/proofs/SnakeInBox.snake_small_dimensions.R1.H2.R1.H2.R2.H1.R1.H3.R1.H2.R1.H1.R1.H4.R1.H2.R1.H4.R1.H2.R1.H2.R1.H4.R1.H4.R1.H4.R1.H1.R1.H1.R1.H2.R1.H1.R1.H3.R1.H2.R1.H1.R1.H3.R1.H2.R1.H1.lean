import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 101166210400294) (lf 57349)) (node (lf 88859811084653856798556166) (lf 10469720092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 7822320312737077985344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 1130494776001740822) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 1071975465952673862) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1053952271081750600) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 1130525565012131902) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108525670547) (lf 1035944471588290644) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 8855392013067104190508) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1008922871475208276) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 7453367386077380771848) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 7822239228152575868956) (lf 10537361557) (lf 10537361557)) (node (lf 5570617411) (lf 963870382527004726) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 15704342628) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 7969786154746709934100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3318163) (lf 8560262121186212380714) (lf 1597573)) (node (lf 1333122667527872550) (lf 1116987273641295912) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 42336231399437) (lf 954868680830386240) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 1130511268944838682) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 109960223064104) (lf 647215) (lf 647215)) (node (lf 91882494649641645491159056) (lf 819240) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510599237781) (lf 9150666034429723279432) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 1130534362850115672) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 737287) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558541550600218) (lf 11543543852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584816600607743361050) (lf 131955623329876) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105581) (lf 6493920523659648335884) (lf 2105581) (lf 2105581))) (node (node (lf 1302683) (lf 7379562406379015110684) (lf 1302683) (lf 1302683)) (node (lf 117111478853827) (lf 105559827677242) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382426180) (lf 16845832309) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326251) (lf 828759098526138390) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 909831590682116158) (lf 10000343173)) (node (lf 128654538793122) (lf 117653516009512) (lf 128654538793122) (lf 128654538793122)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 1130534359494672422) (lf 7315693613) (lf 7315693613))) (node (node (lf 139277) (lf 963870384875814966) (lf 139277) (lf 139277)) (node (lf 1466531) (lf 1053936877918699564) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 1008918473160212556) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763))) (node (node (lf 14563860617) (lf 1117024658043895920) (lf 14563860617) (lf 14563860617)) (node (lf 96111964126363120197550110) (lf 1053942375476838454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 128657222615126) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7231817308207136849932) (lf 3350935) (lf 3350935))) (node (node (lf 1286289) (lf 900805694092541980) (lf 1286289) (lf 1286289)) (node (lf 98531217821735768226848774) (lf 112156226453562) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 1130514566271811592) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522875) (lf 972859988790263830) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1044946176573243466) (lf 1368199)) (node (lf 1433647) (lf 13422362664) (lf 1433647) (lf 1433647)) (node (lf 6510190665) (lf 8855355999663247949896) (lf 6510190665) (lf 6510190665)) (node (lf 132507192090831) (lf 138000521019440) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1080969471201902603) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8265042159511796252716) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 126457528238156) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 828759097586614280) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 6715389547731715719196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1008928926440472734) (lf 16643981402) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 954848888949997596) (lf 1368227) (lf 1368227)) (node (lf 5973286921) (lf 128649974726714) (lf 5973286921) (lf 5973286921)) (node (lf 66527500754985) (lf 137998105100300) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211591) (lf 855768596293861402) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 1044936279760633894) (lf 548869)) (node (lf 100617059360931) (lf 123155772080156) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 8486403099391829803072) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549880520) (lf 1130507970141470742) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 95118293049477) (lf 112159246352395) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 1117010363385823272) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 8634085142770878251080) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363561) (lf 1130522266879852612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220741) (lf 14227767307) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 9150548925446248644652) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 123159530176596) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056427) (lf 972852292208869384) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 819740900799725596) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 100062269751350) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8855491124144743727206) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 1044936278552674324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490145) (lf 909828291610361904) (lf 1335443)) (node (lf 58827831877675) (lf 918834384642424872) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 9150539929242110165056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1130525562596212762) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1433745) (lf 123154362794024) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 15704342568) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 954875277229064268) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 14429708439) (lf 1117015861950873696) (lf 14429708439) (lf 14429708439)) (node (lf 4094124077) (lf 9150666019036560490540) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 1053959967663145046) (lf 6241869901) (lf 6241869901)) (node (lf 17249018097) (lf 666609715362562060) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579287) (lf 864776896402423836) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 12885426234) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 138003608412254) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178801) (lf 7969786155846221561878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3244399) (lf 1071961177267748926) (lf 1155205)) (node (lf 59926672416811) (lf 475176) (lf 59926672416811) (lf 59926672416811)) (node (lf 909391) (lf 12885721152) (lf 909391) (lf 909391)) (node (lf 15906726061) (lf 1130511270018580522) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940489) (lf 12214255623) (lf 9731940489) (lf 9731940489)) (node (lf 1515699) (lf 7527136367765052981292) (lf 1515699) (lf 1515699)) (node (lf 1108004270019068054) (lf 1117004865827717196) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958565) (lf 693629114103578632) (lf 958565) (lf 958565))) (node (node (lf 1777813) (lf 16643981323) (lf 1777813) (lf 1777813)) (node (lf 106115691372719) (lf 7822284278442500816950) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 123152013983834) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 15100780689) (lf 109961632350236) (lf 15100780689) (lf 15100780689)) (node (lf 48933166964805) (lf 1080976068271767610) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166999206) (lf 1130534357481406472) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 1044957171689521246) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1008918473160097832) (lf 7449485359) (lf 7449485359)) (node (lf 7583932433) (lf 954873078205808712) (lf 7583932433) (lf 7583932433)) (node (lf 131407411994831) (lf 1130531061630828592) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 112156226453515) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9150485875051465343020) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987481672) (lf 131955086458956) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 13872496543863466164312) (lf 8781442887394336833544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86871888846994) (lf 7527046286976412385308) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953575609) (lf 918834385582129206) (lf 12953575609) (lf 12953575609)) (node (lf 122609909481630) (lf 15033204832) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326223) (lf 8191237151226128269324) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 8634031075386093895708) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 1053965465221333050) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227497) (lf 1130525561656688652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342663) (lf 8560262112390119358490) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 8191327237512327004198) (lf 548875)) (node (lf 1035923583015338118) (lf 128653330300956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389532354) (lf 7896125303430559924288) (lf 113263389532354) (lf 113263389532354)) (node (lf 59930565173291) (lf 1130525562327777302) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 918820095555379332) (lf 918820094950866972) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737416605737) (lf 123152013983784) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076869) (lf 1080973869248708680) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837160) (lf 138003205521478) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108525670533) (lf 1035945571099918422) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638710399003) (lf 8486511174787770613804) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843240136) (lf 1117009263874310228) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 958525) (lf 8191327221019652587528) (lf 958525) (lf 958525))) (node (node (lf 990878240020267148) (lf 954848888547131420) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1053942375477182518) (lf 1613893) (lf 1613893)) (node (lf 1053968771877191842) (lf 136354877866086) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3260711) (lf 8560262109091584475156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1071957878195994672) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 100062269456424) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 117660629778496) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194667) (lf 1130500274633703462) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695879) (lf 126450682626059) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 819749694074175532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 8634031101774372962380) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 7231754255613330292744) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551422750854) (lf 131950455947364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 900819985864540214) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 8486511197877514797142) (lf 6510321693) (lf 6510321693)) (node (lf 17248952513) (lf 8559955859918876213260) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966579351) (lf 8633941003393546321948) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 109957874253882) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 65428391780423) (lf 1130488177992351752) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359031) (lf 972878684648833046) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3408241) (lf 999906881764573252) (lf 1613957)) (node (lf 11879686315) (lf 1116998268757737512) (lf 11879686315) (lf 11879686315)) (node (lf 6375989319) (lf 131954281152576) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 116557292929082) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8265006130714777223212) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8634085144969901506636) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 828753600028393480) (lf 8121147479) (lf 8121147479))) (node (node (lf 1777801) (lf 864776894657396764) (lf 1777801) (lf 1777801)) (node (lf 105565935550622) (lf 8486367065097252634678) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913153249393756520526) (lf 128649974808666) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260681) (lf 828755799320117260) (lf 3260681) (lf 3260681))) (node (node (lf 1843393) (lf 8265060165114212745244) (lf 1843393) (lf 1843393)) (node (lf 4899528713) (lf 116554944118842) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 1130485979237498892) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 828759098794573850) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 1044939574134489150) (lf 900799099506311300)) (node (lf 4228243495) (lf 1117004865827602472) (lf 4228243495) (lf 4228243495)) (node (lf 12396716463577138528272) (lf 9150539933640156676168) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1080995317913600174) (lf 138002266783818) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1220629) (lf 1080976069815566412) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 918828888695078956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 8634040113371674230868) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456473) (lf 909828288926007304) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10604470418) (lf 8633850931400998748188) (lf 10604470418) (lf 10604470418)) (node (lf 141300197695665) (lf 112162400469046) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348696) (lf 128657893703776) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326229) (lf 8191264172823892541452) (lf 3326229) (lf 3326229))) (node (node (lf 15235113123) (lf 963856088875843612) (lf 15235113123) (lf 15235113123)) (node (lf 127556839309448) (lf 819258) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528037642313) (lf 1130496974890811412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375437) (lf 7231916401692590342182) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 909828291207708714) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 94561892663336) (lf 26940786663433) (lf 26940786663433)) (node (lf 128656686538946) (lf 8855355995265201438784) (lf 128656686538946) (lf 128656686538946)) (node (lf 58830516477995) (lf 1130496975293464602) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 85770967482396) (lf 253969) (lf 253969)) (node (lf 62126769446953) (lf 126450683117608) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 9150620998433449492552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731804336) (lf 1130525565817438282) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10256632915856606773254) (lf 14362001419) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 123156845821996) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 126458065109076) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020074998952721350716) (lf 5534689831825006821388) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6375596059) (lf 1053928081825677340) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 131953610063926) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 137999045009434) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522857) (lf 8191048005539336503318) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1044931877553094704) (lf 1409392645)) (node (lf 95669055742114) (lf 105557411708968) (lf 95669055742114) (lf 95669055742114)) (node (lf 1062962225558880396) (lf 12885639232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194661) (lf 137999849930790) (lf 7584194661) (lf 7584194661))) (node (node (lf 927837191354318982) (lf 11543085063) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1080969475564880016) (lf 100067101294636) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 47834326425623) (lf 963882476483821644) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 828743704423596040) (lf 2056419) (lf 2056419))) (node (node (lf 14563860629) (lf 1117019160485757030) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244511) (lf 100061598400566) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 123159664394326) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8191029985643268849676) (lf 3195139) (lf 3195139))) (node (node (lf 15100797085) (lf 7527172387765978988572) (lf 15100797085) (lf 15100797085)) (node (lf 56630687899719) (lf 1117002666804314170) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 138001058430984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 8191210135125922136086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3359091) (lf 122058139484230) (lf 319495)) (node (lf 15906250925) (lf 109957874253864) (lf 15906250925) (lf 15906250925)) (node (lf 16040714443) (lf 918844281186779208) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143666798638) (lf 101166881923120) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812111379) (lf 475143) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8855301941074556616748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 1053954470105088076) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 7969741112153366380552) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 963856087935942684) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 15435874394) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195149) (lf 7969786150348663422988) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 8855355975473992138780) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 14227767354) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1130496974353940492) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 909828290133966874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 614411) (lf 3416479) (lf 1044942872669372484) (lf 614411)) (node (lf 11879702695) (lf 116554944118824) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8634040106774604464200) (lf 1728595) (lf 1728595)) (node (lf 7584211053) (lf 1130511271360757822) (lf 7584211053) (lf 7584211053))) (node (node (lf 1243039678521843716) (lf 13690830859) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653868811560468630) (lf 9150503889449974857772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043081) (lf 1008922871206723668) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315186360) (lf 1071957875511640072) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537051025421) (lf 819740897981153308) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 954863183272247350) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 1080990361923141732) (lf 15101305049) (lf 15101305049)) (node (lf 3277079) (lf 828747003763834900) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 1008892084881145884) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1080992560946430010) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905372803303) (lf 1130514567077117972) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211601) (lf 8191147093527231856678) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 909828290939273254) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1008892085149630492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918090) (lf 7896107289032050409536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957033582792) (lf 1130496975025029142) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 1044957166320730182) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 117653784674344) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1080973869248626760) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 1130531062570352702) (lf 7584161841) (lf 7584161841))) (node (node (lf 14295408787) (lf 1053958870097805396) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 8634085149367948017748) (lf 136903762026697) (lf 136903762026697)) (node (lf 1007723) (lf 7969876220142187741192) (lf 1007723) (lf 1007723))) (node (node (lf 10537361549) (lf 7896026204447548293148) (lf 10537361549) (lf 10537361549)) (node (lf 6644359235) (lf 8855401025763917086774) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 1117024657037197412) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3342687) (lf 855785096081817648) (lf 1204359)) (node (lf 1333122667058085896) (lf 11543085096) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6241755205) (lf 8486457142587358347328) (lf 6241755205) (lf 6241755205)) (node (lf 129207851638955) (lf 137999044624410) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 112159246352424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1080990361923141672) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 131954818023496) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 1130531064717836382) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 1106010) (lf 12282159251) (lf 12282159251)) (node (lf 94905178115550791936065562) (lf 126455380754476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 136353669906516) (lf 1810525) (lf 1810525)) (node (lf 2105565) (lf 828743704692031500) (lf 2105565) (lf 2105565))) (node (node (lf 1302679) (lf 7527136358968959959068) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 1053947873035026490) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418583777348) (lf 138001460928574) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3391789) (lf 7010555464011580047382) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122437) (lf 3441003) (lf 972881985465417790) (lf 1122437)) (node (lf 1417261) (lf 6040272936) (lf 1417261) (lf 1417261)) (node (lf 647243) (lf 123158187999296) (lf 647243) (lf 647243)) (node (lf 7315497005) (lf 1130500274902138922) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1116987273641410604) (lf 1466515) (lf 1466515)) (node (lf 1108007568621101266) (lf 112156897656908) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1728691) (lf 675614715594063880) (lf 1728691) (lf 1728691))) (node (node (lf 14564139159) (lf 16107233392) (lf 14564139159) (lf 14564139159)) (node (lf 11732417495893935505438) (lf 12214288438) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 9150666042126304673878) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 1581213) (lf 8633977032190565351452) (lf 1581213) (lf 1581213)) (node (lf 98531217821735768159698950) (lf 112156897542202) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 1130522262853320712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244351) (lf 1071939182068809750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3375481) (lf 999917876880851032) (lf 1122313)) (node (lf 3288719403) (lf 954875276826345512) (lf 3288719403) (lf 3288719403)) (node (lf 7583932489) (lf 9150503904843137646664) (lf 7583932489) (lf 7583932489)) (node (lf 132507192090799) (lf 1130514568956166192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 900814490185564204) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 8855491109851092566092) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 7231916385199915925512) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 774704901707366428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 109963377180726) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269340830) (lf 1035951066443448416) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244303) (lf 999900281742016524) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 8265096193911231774748) (lf 1400995) (lf 1400995)) (node (lf 7047028745) (lf 131948912263226) (lf 7047028745) (lf 7047028745)) (node (lf 57731273269289) (lf 1130514566540247052) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227975) (lf 8191210137324945391642) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 1071957877524906022) (lf 155655)) (node (lf 127005875298467) (lf 1053928081826021404) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 9150485886046581620800) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1130511268676403222) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 117656804573195) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 14362001448) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9150593976835685220424) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 1130525565414785092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 117656804606038) (lf 14295408773) (lf 14295408773)) (node (lf 2039993) (lf 117659287601196) (lf 2039993) (lf 2039993)) (node (lf 15101272265) (lf 1035944469373681748) (lf 15101272265) (lf 15101272265)) (node (lf 1007725) (lf 999873890375745544) (lf 1007725) (lf 1007725))) (node (node (lf 10537312397) (lf 100066027552796) (lf 10537312397) (lf 10537312397)) (node (lf 14161633475) (lf 12214550582) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 128658296356966) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 855765297758978068) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3514795) (lf 972878686393663536) (lf 1597587)) (node (lf 58827831894059) (lf 954863182198259752) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849541) (lf 116561118134336) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224435015574619766954) (lf 1130531060154433562) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695889) (lf 9060515880) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 1117024657037197352) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 8265096220299510841420) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811059) (lf 6124949611188743929864) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 15033491552) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 131952938975276) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 1080981565830021206) (lf 6241869853) (lf 6241869853)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 918844280247222330) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 1130480481410842632) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 8191147084731138834454) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 107764488126532) (lf 13221601413)) (node (lf 11068532865974057410602) (lf 963875879145439272) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5302214727) (lf 126456722931776) (lf 5302214727) (lf 5302214727)) (node (lf 16175177933) (lf 138000118366250) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187981) (lf 12214919222) (lf 1187981) (lf 1187981)) (node (lf 1466517) (lf 7822284272944942678060) (lf 1466517) (lf 1466517)) (node (lf 1108007568621101206) (lf 13690945612) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958549) (lf 7969687068957837836296) (lf 958549) (lf 958549))) (node (node (lf 14563844233) (lf 774704900767809564) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372703) (lf 7896071254737473241142) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 1053965465221333082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 7453232280287582666764) (lf 3178761) (lf 3178761))) (node (node (lf 15101075613) (lf 7822338307344378200092) (lf 15101075613) (lf 15101075613)) (node (lf 40136939708425) (lf 1117004865827602490) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108013067185963174) (lf 666609718516678668) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375425) (lf 8781650060673777647638) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083120300038) (lf 3473785) (lf 1071978769453793374) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 112156897542184) (lf 3154468903) (lf 3154468903)) (node (lf 7584096329) (lf 8265096218100487585864) (lf 7584096329) (lf 7584096329)) (node (lf 131407411994799) (lf 1130534360165761072) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 1008918475777507404) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 109962706092076) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 136353133035596) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264583272) (lf 855785093397463048) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86871888846994) (lf 7822194192156302082076) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953575601) (lf 8265060179407863906358) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 8634112177562782056544) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 909804095509413900) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 9150539909450900865052) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906121) (lf 15033172026) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 1130534357749841932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 6494019617145101828134) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 828759099868315690) (lf 286739)) (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053955576194228418) (lf 8265060184905422045248) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076801099) (lf 1130531059885998102) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 918828891648401540) (lf 954848891969896476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 1035951066443415592) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133264076821) (lf 1117002666804543560) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464107210014896) (lf 138003608223814) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295474325) (lf 1035945568885194763) (lf 14295474325) (lf 14295474325)) (node (lf 33539064422427) (lf 8634085127377715462188) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 14227898452) (lf 52233044189211) (lf 52233044189211)) (node (lf 893021) (lf 8560262102494514708488) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 963856087936090140) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 12214632502) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930430972003) (lf 131957099724906) (lf 59930430972003) (lf 59930430972003)) (node (lf 3309863) (lf 828747003898052630) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3457381) (lf 7969849220534656024624) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1053942375476805672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1008911876090445888) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742821) (lf 138001058676774) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 131950455947304) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 7084369473998944649260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232775720983) (lf 8855392030659290234956) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 630578719320277000) (lf 2023651) (lf 2023651))) (node (node (lf 1237141) (lf 819207) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 918834384642457654) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8634085150467459645526) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 8781316788803793485836) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 8855301932278463594524) (lf 14966841503) (lf 14966841503)) (node (lf 954873085387358340) (lf 1035937872303685690) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 65428391780391) (lf 1130494775062216712) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408183) (lf 999900282413105174) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1044942878038360132) (lf 1105927)) (node (lf 97318390292621) (lf 12885426216) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 1130531061228175402) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1450129) (lf 117656804573242) (lf 1450129) (lf 1450129)) (node (lf 34638307680295) (lf 864785693166534700) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603593) (lf 9150593979034708475980) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777849) (lf 900805692213231644) (lf 1777849) (lf 1777849)) (node (lf 105565935485086) (lf 105565330604086) (lf 105565935485086) (lf 105565935485086)) (node (lf 105784551419033653416149022) (lf 819290) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 15101075601) (lf 918820092602056732) (lf 15101075601) (lf 15101075601)) (node (lf 48933166964745) (lf 1035944469373550650) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 1130488178260787212) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522881) (lf 855785094605422618) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 3219847) (lf 8191327250706466537534) (lf 106507)) (node (lf 7449468967) (lf 13690830888) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473472877428752) (lf 116561655005256) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1080995317645164718) (lf 138003608961118) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1243008891726479364) (lf 1117004866834595916) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 8486421102795223040044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 8855401042256591503444) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956185305) (lf 972878683709308936) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 7896161326730020814902) (lf 17248559289) (lf 17248559289)) (node (lf 15101321437) (lf 9150666047623862812768) (lf 15101321437) (lf 15101321437)) (node (lf 3162391) (lf 8781559983183671934988) (lf 3162391) (lf 3162391))) (node (node (lf 1417379) (lf 8634040082585348653084) (lf 1417379) (lf 1417379)) (node (lf 127557845983368) (lf 1053968763756265530) (lf 127557845983368) (lf 127557845983368)) (node (lf 66528037642281) (lf 1130500273425743892) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 792724798580326438) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 999900283755282474) (lf 1106053)) (node (lf 57727649128487) (lf 864785690750451752) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609034) (lf 1130500273828397082) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253959) (lf 1116978478555529244) (lf 253959) (lf 253959)) (node (lf 91880723694654925561987088) (lf 128649974808616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726246480931749908) (lf 126457259802696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011597586608) (lf 1130531063375659082) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10256777031044682629126) (lf 9060515930) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 1053936877919043628) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 8855491114249139077204) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 5682263784414951669772) (lf 2105595) (lf 2105595))) (node (node (lf 4228112407) (lf 1080949679992553500) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 136351656640566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 137999850315814) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 8781343815899115896854) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 8191327243009885143088) (lf 4630618117)) (node (lf 1053937981860438178) (lf 109955995090984) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1062970472097464460) (lf 1008911876358930496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 1130514568285077542) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 11543085067) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 864785690750566444) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 65427317907527) (lf 8265105227498765598796) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056403) (lf 666607516339306504) (lf 2056403) (lf 2056403))) (node (node (lf 1237129) (lf 15435874315) (lf 1237129) (lf 1237129)) (node (lf 35738356211759) (lf 1008906378532044854) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 1117010363385938006) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 1581215) (lf 7822320292945868685340) (lf 1581215) (lf 1581215)) (node (lf 56630687883331) (lf 13422362682) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214755541699262988326) (lf 1130507969201946632) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391803) (lf 8781505945485701529622) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3391859) (lf 127555697705030) (lf 581639)) (node (lf 130304007577741) (lf 1035937872303685672) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 8265060189303468556360) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 138001058758704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 1105978) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1080976068271964236) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 8191102041038283653128) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 1008892084880736284) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356260913) (lf 900819987743703094) (lf 35738356260913) (lf 35738356260913)) (node (lf 123710025162959) (lf 1080992560946430042) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244301) (lf 855785093665898508) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 9150503880653881835548) (lf 6644097059) (lf 6644097059)) (node (lf 4899512329) (lf 117653784674362) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642343) (lf 1130500272888872972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 972878684917268506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155085) (lf 3441021) (lf 8560262135479863541828) (lf 1155085)) (node (lf 12819243183) (lf 1035944469373550632) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 138001460543550) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220755) (lf 963886877550231636) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 112161729380396) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 1053958868151517268) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315055288) (lf 7969849198544423469064) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537050976269) (lf 7084369465202851627036) (lf 33537050976269) (lf 33537050976269)) (node (lf 4765294659) (lf 116560447045686) (lf 4765294659) (lf 4765294659)) (node (lf 17248821465) (lf 1117019159478976612) (lf 17248821465) (lf 17248821465)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463))) (node (node (lf 56628540153895) (lf 85768618590236) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 15704342586) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404873) (lf 1130525562193559572) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 8781442903887011250214) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 972878685722574886) (lf 155653)) (node (lf 88859811120685952419553286) (lf 8634085118581622439964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 8265042170506912530496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093896) (lf 1130500273559961622) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 9060024331) (lf 1071978764487606342) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 1008923970718318632) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1117002666804461640) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992432) (lf 1130534361105285182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1286293) (lf 1117009264881107028) (lf 1286293) (lf 1286293)) (node (lf 16711622839) (lf 116559775957036) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 8855446078252865290324) (lf 14564368585) (lf 14564368585)) (node (lf 1007707) (lf 8560172030501967134728) (lf 1007707) (lf 1007707))) (node (node (lf 14832345243) (lf 819740900128636956) (lf 14832345243) (lf 14832345243)) (node (lf 13624713411) (lf 117659958689846) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 16107044964) (lf 7181492323) (lf 7181492323)) (node (lf 3375389) (lf 101165002440724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3408225) (lf 882806693846089776) (lf 1335431)) (node (lf 1333122667527872520) (lf 100059450884136) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 7315497029) (lf 8634031095177303195712) (lf 7315497029) (lf 7315497029)) (node (lf 9224444023324234498250) (lf 1130514567479771162) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187975) (lf 116557292929064) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 1117019159478976552) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217476) (lf 136352864600136) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007715) (lf 1130534363252768862) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 737291) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 8855491092258906521644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321755) (lf 117654455795798) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 7010429357724455305228) (lf 1941725) (lf 1941725))) (node (node (lf 1564831) (lf 7822284264148849655836) (lf 1564831) (lf 1564831)) (node (lf 117111747322053) (lf 1080969471201902650) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 16845283398) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7231916392896497319958) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 999903583229689918) (lf 13221568645)) (node (lf 33538393350187) (lf 6711361576) (lf 33538393350187) (lf 33538393350187)) (node (lf 647239) (lf 1035933474257403968) (lf 647239) (lf 647239)) (node (lf 16175177963) (lf 138001058709546) (lf 16175177963) (lf 16175177963))) (node (node (lf 139273) (lf 1080963975187660854) (lf 139273) (lf 139273)) (node (lf 12282388643) (lf 11543199788) (lf 12282388643) (lf 12282388643)) (node (lf 999917878962176150) (lf 1053954470105006156) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1126035161941164210) (lf 7969669054559328321544) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1220745) (lf 16107044875) (lf 1220745) (lf 1220745)) (node (lf 11732417495893667069982) (lf 7379562420672666271798) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008927826794610844) (lf 131955757547606) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3482023) (lf 8191048000041778364428) (lf 3482023) (lf 3482023))) (node (node (lf 1843357) (lf 8855337961075482624028) (lf 1843357) (lf 1843357)) (node (lf 1646665) (lf 1035940071326974010) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996386) (lf 1130525561388253192) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3277119) (lf 8191327228716233981974) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 1044953873154637912) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 963882476215304232) (lf 3288719399) (lf 3288719399)) (node (lf 5167980561) (lf 112163608428616) (lf 5167980561) (lf 5167980561)) (node (lf 132507192058063) (lf 1130525564072607792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 12885426187) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 8486403088396713525292) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 128656551526476) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577650871) (lf 792708305905909768) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897477251082) (lf 7084324429206577840156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223011888) (lf 7822338321638029361206) (lf 175926223011888) (lf 175926223011888)) (node (lf 123160269275294) (lf 1053965465221365856) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260687) (lf 1044936278015803404) (lf 3260687) (lf 3260687))) (node (node (lf 1466531) (lf 954848889621086236) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 737338) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642341) (lf 1130522263121756172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260743) (lf 972862187813519386) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 7969849215037097885734) (lf 155659)) (node (lf 127005875364007) (lf 10469802012) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461699) (lf 109964048269376) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030211084363) (lf 137998776188950) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552966797) (lf 819740903148535836) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 123151745499176) (lf 35737416622121) (lf 35737416622121)) (node (lf 963886882651390098) (lf 123158724870216) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507057856689) (lf 1130534361507938372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1745045) (lf 1008923973335646294) (lf 1745045) (lf 1745045)) (node (lf 16711688377) (lf 11543461932) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 1053958868151599188) (lf 16711950553) (lf 16711950553)) (node (lf 1007709) (lf 1044909887320539144) (lf 1007709) (lf 1007709))) (node (node (lf 14832345237) (lf 864776894657544220) (lf 14832345237) (lf 14832345237)) (node (lf 15235375299) (lf 1008906378800791606) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 9150666050922397696102) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 882786895523250196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3375461) (lf 999900284157935664) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 963870381587218472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444022773874507946) (lf 1130534358689366042) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302663) (lf 6711214091) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 16107044904) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573102740) (lf 954875277900152908) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 679987) (lf 6493884492663606050824) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 15033171979) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 136350985551916) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 14362034262) (lf 6510321749) (lf 6510321749)) (node (lf 17249018049) (lf 7969660049559096819724) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 864776897073512476) (lf 14966579355) (lf 14966579355)) (node (lf 954875284611965122) (lf 963880277192015930) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029808365639) (lf 1130484879457419272) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3309935) (lf 909834889216999492) (lf 1220741)) (node (lf 11068532865973856059404) (lf 105559827677224) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6375989323) (lf 128655746220096) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 1130514568553513002) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 12214255627) (lf 11879456909) (lf 11879456909)) (node (lf 1515669) (lf 7896071249239915102252) (lf 1515669) (lf 1515669)) (node (lf 1108007568553951382) (lf 1008918473428697164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 6272640657369000624136) (lf 2023543) (lf 2023543))) (node (node (lf 14564139157) (lf 819740897712603164) (lf 14564139157) (lf 14564139157)) (node (lf 864796144030826654) (lf 8265006136212335362102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034719) (lf 1117015860944044122) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211529) (lf 7969741114352389636108) (lf 3211529) (lf 3211529))) (node (node (lf 1581201) (lf 7896125283639350624284) (lf 1581201) (lf 1581201)) (node (lf 5973286983) (lf 13690830906) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365787996326) (lf 666609718919331852) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408193) (lf 828753601236353050) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3506553) (lf 972881979022819390) (lf 13490004101)) (node (lf 4228243499) (lf 1035940071326973992) (lf 4228243499) (lf 4228243499)) (node (lf 6510157841) (lf 954873078876897352) (lf 6510157841) (lf 6510157841)) (node (lf 1080995317913796814) (lf 138001461477438) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161240211) (lf 112159246549068) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764553) (lf 8265105231896812109908) (lf 119311441764553) (lf 119311441764553)) (node (lf 1693419988264583256) (lf 882806691161735176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10604478619) (lf 774704904525938716) (lf 10604478619) (lf 10604478619)) (node (lf 17248559295) (lf 918834386253217846) (lf 17248559295) (lf 17248559295)) (node (lf 6510338141) (lf 8855473106447699329120) (lf 6510338141) (lf 6510338141)) (node (lf 3195157) (lf 999876089399001100) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 127557845983428) (lf 128649974808634) (lf 127557845983428) (lf 127557845983428)) (node (lf 66527500738601) (lf 1130485979774369812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 828755801064947750) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 855785095679164458) (lf 548883)) (node (lf 1035927981531652230) (lf 136349911810076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656686547147) (lf 918839883811356736) (lf 128656686547147) (lf 128656686547147)) (node (lf 61030076801067) (lf 1130534358420930582) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 918828892453732493) (lf 963856091224653852) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62126769446957) (lf 1117015860944044072) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 13422592072) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 138004279394374) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408773) (lf 1117010364392734806) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 8855446056262632734764) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398212635) (lf 8634112170965712289876) (lf 51133398212635) (lf 51133398212635)) (node (lf 892989) (lf 8781623031379431981064) (lf 892989) (lf 892989))) (node (node (lf 2080595991) (lf 1008892084880883740) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 126456051843126) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139264581) (lf 136355146301546) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326247) (lf 7010456384819777716246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 972874282441424944) (lf 1409359877)) (node (lf 129204361732267) (lf 1116992771199516712) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472097464516) (lf 105559827890240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742797) (lf 1130507971215212582) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 1105960) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 7379517379178834346028) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 9150539935839179931724) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 7453115184498247565320) (lf 2023635) (lf 2023635))) (node (node (lf 10134659209) (lf 819211) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 954863182198292534) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820701) (lf 8855446079352376918102) (lf 6241820701) (lf 6241820701)) (node (lf 1157561459784024256) (lf 828744804203675660) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1302685) (lf 9150449837458353291292) (lf 1302685) (lf 1302685)) (node (lf 954875284410613892) (lf 1053952271081603130) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 1130496974085505032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 855766397270605846) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3457393) (lf 111063023042630) (lf 73735)) (node (lf 11611234445) (lf 918844280247222312) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 7822338331533634011208) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 1130534359763107882) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 128651921014842) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8486367059599694495788) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 123158993305676) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 747672309632122888) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139145) (lf 918820090991149084) (lf 14564139145) (lf 14564139145)) (node (lf 864796144030826654) (lf 7896107283534492270646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393756454942) (lf 1053968763756265562) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 8191120057635816423436) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880251736208) (lf 8486421093999130017820) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259986953) (lf 1053958868151468090) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 1130494775330652172) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 882806692369694746) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3375485) (lf 8560262132181328658494) (lf 221195)) (node (lf 7449600047) (lf 963886874261880872) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473472877395984) (lf 8265105225299742343240) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1076488969238724782) (lf 138004280049768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10182981046450943836164) (lf 13690830855) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 8633995055385167888428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 9150548947436481200212) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 999900281473581064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559281) (lf 954863182601158710) (lf 17248559281) (lf 17248559281)) (node (lf 15101321433) (lf 131956428636256) (lf 15101321433) (lf 15101321433)) (node (lf 3211543) (lf 8781650055176219508748) (lf 3211543) (lf 3211543))) (node (node (lf 1417349) (lf 9150548916650155622428) (lf 1417349) (lf 1417349)) (node (lf 1044953874296242312) (lf 1080990361923141690) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129453998121) (lf 1130507970007253012) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490125) (lf 7453277330577507614758) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1044936280029069354) (lf 1204357)) (node (lf 57727112241161) (lf 94564711235624) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996997) (lf 7896161332227578953792) (lf 5167996997) (lf 5167996997)) (node (lf 109412288176133265261609002) (lf 138001058578458) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385055) (lf 10470088732) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 131948912345128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 9150639012831959007304) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007735) (lf 1130534361910591562) (lf 1007735) (lf 1007735))) (node (node (lf 10256777044238822162438) (lf 6711623691) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550665770) (lf 1080958476085919788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 128657088397396) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056429) (lf 6124985642184786214924) (lf 2056429) (lf 2056429))) (node (node (lf 6375596055) (lf 1116978477548388380) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 900825483422728250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418583777378) (lf 138000118751274) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3195179) (lf 6494001593950499291158) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 882809992917844030) (lf 4630683653)) (node (lf 128654538801323) (lf 112155286781992) (lf 128654538801323) (lf 128654538801323)) (node (lf 8707854107422429315212) (lf 8486511185782886891584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 1130522264866586662) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140957193) (lf 864791188308672523) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 918828887084318764) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 963882477154910284) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 7969660047360073564168) (lf 2056371) (lf 2056371))) (node (node (lf 1515671) (lf 1080992562489983082) (lf 1515671) (lf 1515671)) (node (lf 35738356211743) (lf 100062269489206) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 14362116182) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 828747003226963980) (lf 3285391) (lf 3285391))) (node (node (lf 1843359) (lf 900805693421453340) (lf 1843359) (lf 1843359)) (node (lf 98530627489893313900199942) (lf 954875276826345530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 1130511267736879112) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 8560172038198548529174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3473779) (lf 130854232637510) (lf 1122439)) (node (lf 15906218125) (lf 1080973869248479272) (lf 15906218125) (lf 15906218125)) (node (lf 130856783569098) (lf 918844281857867848) (lf 130856783569098) (lf 130856783569098)) (node (lf 13503516619794991923246) (lf 1130507971886301232) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 475147) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1117004865827799116) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 8781397851398063046664) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 1035913683047612444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702576) (lf 8633977046484216512566) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025162911) (lf 15704342618) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326221) (lf 882806691430170636) (lf 3326221) (lf 3326221))) (node (node (lf 3422904355) (lf 112160655638556) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 117654455763002) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243881) (lf 138001058463756) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 1044936278955327514) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217805837) (lf 3473789) (lf 999917870841004102) (lf 42334217805837)) (node (lf 16040468655) (lf 1053958868151468072) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 117661166649416) (lf 6107603027) (lf 6107603027)) (node (lf 7584211049) (lf 1130514569895690302) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 954857685714108460) (lf 1515703) (lf 1515703)) (node (lf 16711885015) (lf 1080980466318393428) (lf 16711885015) (lf 16711885015)) (node (lf 1121531562716496056) (lf 8560145008904202862600) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164998020038606868) (lf 7379517370382741323804) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5033730115) (lf 963870381855916086) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942040) (lf 15435874404) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326231) (lf 828759098391920660) (lf 3326231) (lf 3326231))) (node (node (lf 56628540137507) (lf 1053928081825939484) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979607107) (lf 16107044922) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 1130534358286712852) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293521) (lf 855785095410728998) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 999900283486847014) (lf 286725)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 900825485301841984) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621465800) (lf 138001058545686) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 112711552868493) (lf 100064618266635) (lf 8781650096957661364312) (lf 112711552868493)) (node (lf 16040452263) (lf 117654455762984) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 13422510152) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 138001863196740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295474325) (lf 14228185172) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 8855401020266358947884) (lf 1581241) (lf 1581241)) (node (lf 16711885013) (lf 9150593983432754987092) (lf 16711885013) (lf 16711885013)) (node (lf 1007675) (lf 909801896486158344) (lf 1007675) (lf 1007675))) (node (node (lf 86322065875085) (lf 8264961085922410414108) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1008906378532306998) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 16643981412) (lf 15772475619) (lf 15772475619)) (node (lf 3391773) (lf 999900282278887444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3440993) (lf 101166881488944) (lf 1597575)) (node (lf 1400875) (lf 864791188308672552) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 8855392024062220468288) (lf 5167947789) (lf 5167947789)) (node (lf 9224444023324234498218) (lf 1130522264061280282) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1302673) (lf 117656804573224) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 15435874344) (lf 132504104607919) (lf 132504104607919)) (node (lf 990910679573217428) (lf 7896161338824648720460) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007699) (lf 1130534363923857512) (lf 1007699) (lf 1007699))) (node (node (lf 12282224791) (lf 1035951068658057312) (lf 12282224791) (lf 12282224791)) (node (lf 4362575931) (lf 128654404042796) (lf 4362575931) (lf 4362575931)) (node (lf 6241869909) (lf 1035945568885227606) (lf 6241869909) (lf 6241869909)) (node (lf 140754267504860) (lf 7231790286609372577804) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1826975) (lf 7896071240443822080028) (lf 1826975) (lf 1826975)) (node (lf 112713432342661) (lf 1116998268757737530) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 138002266234954) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522861) (lf 792716002487304214) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 1044939579503476798) (lf 10000375941)) (node (lf 26941055131661) (lf 131948912001064) (lf 26941055131661) (lf 26941055131661)) (node (lf 778319) (lf 1080969471202197568) (lf 778319) (lf 778319)) (node (lf 15906726093) (lf 1130507971483648042) (lf 15906726093) (lf 15906726093))) (node (node (lf 401425) (lf 1116992772206690358) (lf 401425) (lf 401425)) (node (lf 12282388627) (lf 7379562415175108132908) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1080976068271882316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 828747002958528520) (lf 991349) (lf 991349))) (node (node (lf 1515669) (lf 16644104312) (lf 1515669) (lf 1515669)) (node (lf 11732412989545260630046) (lf 7527136373262611120182) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 136353804124246) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 6494001588452941152268) (lf 3514795) (lf 3514795))) (node (node (lf 12953297041) (lf 9150485866255372320796) (lf 12953297041) (lf 12953297041)) (node (lf 4899528773) (lf 1053954470104891450) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1130531058946473992) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309887) (lf 8560262110191096102934) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 1071975470918910040) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 112156226453544) (lf 4228259887) (lf 4228259887)) (node (lf 7584096333) (lf 7896161336625625464904) (lf 7584096333) (lf 7584096333)) (node (lf 132507192058031) (lf 1044931878828441648) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 8633977040986658373676) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987498056) (lf 9150666036628746534988) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2039929) (lf 7969786148149640167432) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 7379472334386467536924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 7896125297933001785398) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 1117015860944076896) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293455) (lf 855760899712466956) (lf 3293455) (lf 3293455))) (node (node (lf 1859747) (lf 8486457122796149047324) (lf 1859747) (lf 1859747)) (node (lf 119310502109321) (lf 123152013983802) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227529) (lf 999876090942701580) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293511) (lf 8191327230915257237530) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 972868784883286054) (lf 286731)) (node (lf 819750800901554310) (lf 126454307012636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576194228418) (lf 7822338327135587500096) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030211084331) (lf 1130514567211335702) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 774704907479523460) (lf 85770967138332) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62125695688745) (lf 737320) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 1053952271081832520) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 138002265882694) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537312389) (lf 117656804687958) (lf 10537312389) (lf 10537312389)) (node (lf 34638710399019) (lf 1008900881242652716) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 1080980466318475348) (lf 16711885001) (lf 16711885001)) (node (lf 1007677) (lf 7969903241739952013320) (lf 1007677) (lf 1007677))) (node (node (lf 14832345229) (lf 900805692213379100) (lf 14832345229) (lf 14832345229)) (node (lf 1017928978064244931) (lf 123157516910646) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772442787) (lf 131956831289446) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 972858889278636052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950718084) (lf 3391845) (lf 1044936280431722544) (lf 873787397950718084)) (node (lf 90068884478223274941366282) (lf 1008906378532012072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 963875880085143616) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 1130496976098770982) (lf 1941613) (lf 1941613))) (node (node (lf 1433735) (lf 126452897726504) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 16643981352) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 8486457149184428113996) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 828739306377019400) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782210711) (lf 126452897726564) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 864791188308705334) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1008923970986836054) (lf 6510321741) (lf 6510321741)) (node (lf 17248952545) (lf 8191020978444014092300) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819095703) (lf 8486367050803601473564) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 109957203165242) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365607) (lf 1130485978969063432) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309873) (lf 101165136658454) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 972885284000301124) (lf 13221666949)) (node (lf 11068532865974057410572) (lf 1035933474257109032) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731147) (lf 9150666030031676768320) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 1130522265135022122) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187977) (lf 109960223064122) (lf 1187977) (lf 1187977)) (node (lf 12349489300) (lf 864785692495446060) (lf 12349489300) (lf 12349489300)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515657) (lf 85765799608348) (lf 1515657) (lf 1515657)) (node (lf 105565935550638) (lf 864791190724673590) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690001951) (lf 15033172058) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227913) (lf 8191102043237306908684) (lf 3227913) (lf 3227913))) (node (node (lf 1843345) (lf 918820091930968092) (lf 1843345) (lf 1843345)) (node (lf 7047028807) (lf 1008922871206674490) (lf 7047028807) (lf 7047028807)) (node (lf 1108016365720846502) (lf 1130484879725854732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440961) (lf 828755800259641370) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490069641) (lf 3539321) (lf 999903577189695550) (lf 13490069641)) (node (lf 7449468971) (lf 1080976068271767592) (lf 7449468971) (lf 7449468971)) (node (lf 12396644405983100600336) (lf 8634031099575349706824) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1080995317913796782) (lf 16845832262) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 1035940073541779532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 963886875201421396) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988130267224) (lf 101164197134344) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10470252690) (lf 8486276978811053899804) (lf 10470252690) (lf 10470252690)) (node (lf 12953526449) (lf 8486421108292781178934) (lf 12953526449) (lf 12953526449)) (node (lf 6510338137) (lf 126458870415456) (lf 6510338137) (lf 6510338137)) (node (lf 3227925) (lf 7969903243938975268876) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 8265105201110486532124) (lf 12013887651) (lf 12013887651)) (node (lf 118760746287240) (lf 131948912345146) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731139051561) (lf 1130494775867523092) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244363) (lf 828759099599880230) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 101166478835754) (lf 548899)) (node (lf 8486322024707295297670) (lf 819749693805658152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128656552321218) (lf 8486421113790339317824) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076604459) (lf 1130494776270176282) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828892453707908) (lf 85770967400476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416572945) (lf 15033172008) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 8855473093253559795784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837104) (lf 138004682096710) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 9150593961442522431532) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 8855473099850629562452) (lf 52232909905947) (lf 52232909905947)) (node (lf 761917) (lf 8560289124092278980616) (lf 761917) (lf 761917))) (node (node (lf 4228112411) (lf 85768618328092) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 128655075131446) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 136355548954736) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457321) (lf 7969687076654419230742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 999895880608301104) (lf 4630585349)) (node (lf 129204227498147) (lf 12214255656) (lf 129204227498147) (lf 129204227498147)) (node (lf 990904631520952460) (lf 1053947873035239488) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742765) (lf 1130511269750145062) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 327691) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 819749696892747820) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470535) (lf 116561923440716) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 7969624018563054534664) (lf 2023603) (lf 2023603))) (node (node (lf 12416376981) (lf 1053968765702455398) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244527) (lf 963870381587251254) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241755165) (lf 9150593984532266614870) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 7453160222693544607756) (lf 3187075) (lf 3187075))) (node (node (lf 12953313437) (lf 105563585773596) (lf 12953313437) (lf 12953313437)) (node (lf 954875284611965060) (lf 1080973869248479290) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108203214782563847118798918) (lf 1130500272620437512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 7969849206241004863510) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3482023) (lf 118759604551750) (lf 188423)) (node (lf 11879686285) (lf 109957203165224) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 7896125307828606435400) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 101166881873968) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 131948912001035) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 8633941012189639344172) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 1035940071327170636) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 7453232278088559411208) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684649324680) (lf 954848888546983964) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015575691422) (lf 900819987072614454) (lf 105015575691422) (lf 105015575691422)) (node (lf 12913153249393488019486) (lf 1080990361923141722) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 8633995046589074866204) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 1080980466318344250) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 765688910721662988) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178821) (lf 101165405093914) (lf 3178821) (lf 3178821)))) (node (node (node (lf 352267) (lf 3391869) (lf 972885277557702724) (lf 352267)) (node (lf 11879702699) (lf 1008922871206674472) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473472743178256) (lf 963880278131654728) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1974385) (lf 138004682702958) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678052057092) (lf 13691314252) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 117661971955796) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186392) (lf 1044936277747367944) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537051025429) (lf 94568469331996) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231119024) (lf 8265096208204882935862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 136354475212896) (lf 17248821471) (lf 17248821471)) (node (lf 3227927) (lf 6493929535256949604372) (lf 3227927) (lf 3227927))) (node (node (lf 11544051844) (lf 117658213859356) (lf 11544051844) (lf 11544051844)) (node (lf 1663051) (lf 15435874362) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 137998641971220) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 7969786164642314584102) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 8781505956480817807402) (lf 1335429)) (node (lf 57727649128457) (lf 1035922479140667432) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996941) (lf 8265096213702441074752) (lf 5167996941) (lf 5167996941)) (node (lf 109412288167125515646877738) (lf 1130507970409906202) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 10469212171) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 136347495727144) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237829) (lf 128656283091016) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 1130525566756962392) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 136348502523994) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 94905178124558541550665754) (lf 1116987273641754668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 9150666041026793046100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056413) (lf 6272559594774731063308) (lf 2056413) (lf 2056413))) (node (node (lf 6375858207) (lf 10469457948) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 954868679756480570) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604255219359170628) (lf 138000521404464) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 104465953243198) (lf 9463472261)) (node (lf 128654404575394) (lf 116553870164008) (lf 128654404575394) (lf 128654404575394)) (node (lf 1062970472097415308) (lf 8855446067257749012544) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315693645) (lf 1130525563401519142) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 94564711350316) (lf 1499315) (lf 1499315)) (node (lf 103367511432038939215151174) (lf 117661435084876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 6124994647185017716744) (lf 1859795) (lf 1859795))) (node (node (lf 1777815) (lf 15704342539) (lf 1777815) (lf 1777815)) (node (lf 34638576148527) (lf 1035927976698921014) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 126458199326806) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 15101075615) (lf 8265042150715703230492) (lf 15101075615) (lf 15101075615)) (node (lf 98531217785703672605851654) (lf 963882476215304250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 137997836664840) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 8781532967083465801750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3506547) (lf 999910180299456586) (lf 1237127)) (node (lf 1062946280693907596) (lf 1117002666804314152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510207049) (lf 8486421118188385828936) (lf 6510207049) (lf 6510207049)) (node (lf 132507192090855) (lf 1130511270421233712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 1008911878707740736) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 13691027532) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 828755799051681800) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 10469310492) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028284) (lf 8855337975369133785142) (lf 175926223028284) (lf 175926223028284)) (node (lf 123160269340878) (lf 16107044954) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162383) (lf 101164465569804) (lf 3162383) (lf 3162383))) (node (node (lf 6644129827) (lf 7896161312436369653788) (lf 6644129827) (lf 6644129827)) (node (lf 7047159881) (lf 14362001466) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 1130507969470382092) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162439) (lf 1071957876719599642) (lf 3162439) (lf 3162439)))) (node (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 1044953867785797702) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1117009263874179112) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 109957874401352) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913457) (lf 1130522266477199422) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312403) (lf 116557293060180) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 8634031084182186917932) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 14227816532) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153058409375531192) (lf 882780298453483528) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164998020038606860) (lf 7527091322972686172188) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5033746499) (lf 8265105215404137693238) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1080992560946430052) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 792714902975676436) (lf 3162395) (lf 3162395))) (node (node (lf 88858040197222780681601030) (lf 1080949679992815644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 16643981370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 1130488178931875862) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342673) (lf 882806693175001126) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p37901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47d63848c4c8f571e743d5829ca3e71c245cb51f1806a01928f7c6bd0d6206948b682f506ad47b671d85b51d1d47ae4398758a293452414e51e985a2453a857ce170b6a388a42cc6af0e3242bc42c515f8b3a1abc8af882ca3cf012404751e580ee01640ec91cb045e1e363c691e390e61e728d0d1a10f1d478602c91caa3bf1d7c4388756a3bb012c04951db807e023a8d4c44f08a63a3a3a0c7e90e7f028c3a087688e6f1e2c3c987370e7e1d2c3f391a8a3b31cec6abc76301452fd60638269234638647258db508a61a046ab8bf502be475e051875f0ec61cdc39d874b0fc646a68d48068a3ab028c1df876323a721843f151d184aa08f26c4c07704d21c2422486811b12355c5fa8229053a1ea439b875f0f16028c8e5815f1c2d473e0eb8240a39b455c73951cb83b208028e4c37f097a0f0a8e3c171050247160148240a3870a0412051c188a639828d3c61706fe1464202519580ee091c05f91a69bbb46548c090fb2332377472251bd8eee04628dbc0d501b645ac70c4ddda36e45848ca9199230246f46ee51bf80ca001408c51b1a362028a8d9c449236546f612391b8a37712f473751b98e3a1c6c34b868116551eae43987aaa36f396c8ccc28500c20b7c89c5195850a01840f09199034a465239ec73d014546d64308776a35f1ddc8d0c8610ec51cf639e8764a32b0a14065919500c245841a9835701720d6417591892342090c8d191af1cb6381c02b8441236709a406380a30d0246c63b3829f0f5f1cfc3d751af9c0e065470e51ada35638a40ce8dfea35706540cc8e10a35300241df51a784d2452c02b805b1c19469630b8e0ea34701d403b8e18a3431af4167919f8316450a3b9c8710ee546760519147a28e1d2a8cdc4bd0241466616f820ea32f08a452451958e1207a412051938b4a0f0a8c8c36705be0d3a8c7c2d106b20a6a39ec73d0ef204628c6c26500b2028c8a5876306b21cec1a7878f05a207fa8c5c195023146260c1816ca30f0514167429b853643cc0ff518590e21e2a8c1c8730f01460638e870904be45fe140917d83c609028bdc8710fbd45e6222805b0332028c3af87630e6e1cec3fb87e308de15241de51778f0245d64398760a2e7069413d917186d60d4a89fc6bd0d62017c03082f5227d45be05382b0a2db06941b48352a2d706ac0b8516980b2086408c81ff0f231de44258790a2cf046403291658ee621c43a5516390e61db28b0d161060e39da8b0c34f05fa39da8afc88310b143ee38490faa2bb1cfc3c9515b829e3722420c879108145663c980a30e7e1d9a8abc2e122ab0da41a751538eb6454639d876f01e5026e04e809b229f07640ff514d81ca05c28a5c29b2293028c3d4914790e21d7a8a2c0c705361ea439b875f0146111474b5143808e023a8a0c4511d2d44fe05680af06ad44f605380a906ad44ee030828522730784107485580c20a143a2c1e104210d463a28854869f0d44059834ea26f02d41a947b7874a1d2629f84a483db1d243db41eb83d607b436246f78bfa1bda3a3c74710d944d63e5835ea26704ac17a417d82ba05f2884d1090f7144c615f82cea25f1b7c896c2ff0df544ae36f872d06061bea883c729220d44a638b835ea24f04ac264512583ca00ba891c2991639445e0f1804903ed13be24184ef222d1ec644187b0a24302dc2b3511f83660d5288ec30b059d446e24184f12233150488bc107094d4456183810d059d1bb636386eca2271b7427e91118e5a204e18486fa900721a440147859026220c3c2510f809a07da3dfc81b10561efa886c8831025442e40991099106218a883c5f90ded441606982b0855f17fc37b42a7855e0a9c05c51038d0e1c9a2c8c02900561642880c28104711d0e38c887b0e8620c42ce50ff90ce21a441350fd8d96134c23d8496a1f7078c140823aa1f343bc1e78f08a1ef1cac37f50f58e561cbc30450f38f1621c43d450f1814e02ac2b250ef87be0f347864001801200140008445079a12d41de811b21db1f94875c84b0ef143a60d38564a1cf1b242d190e58e3220c4434887a83cb07940f386c4a1c7115c20c50e18dba157a86fc6910d3609f486ec45b0171436e071848ca1b314ec21d50d7834e158286ac72d0dfd434e36d86fca1a3110c239481d90e22072867c53b087d433605280ad03a9432e28486fea193193c39350c781660752862c70917f5430e30486030db61bec38d86c4a1830fa403850bf81a60dbc15c50bd88de42ee3ef88710fed42e607d81f3005d132e13e8672898b132c35a84c48ac7370428c8dc48abf158c05a855ea16f1c641ae887710f21f3285ac5430e4d42ce28e90b18e32204c857c88310e942b60f48238a1571b1c375859d21532194417c879105d429e12587a58e321e9442b887ca14b1aec851c64f214314ec393509f8d861ad40d481ab05e54276382852907f6148284dc5250a3d42663958305212f143437d4d358d7e1ad42e585c5050e083a682d0971a0a135469a509789b2137c6794ba58d8e17dc27186ee93671b1c36986ec933726cc193832f133526ce4d9832b1749309e613832d160142562428487005d424e38382bd066a0c9c18e509183d209fc10b508f8a4a1c142a484810a39423684684d909b63012846cc0309c630b2845d08b16aa138c5bf508b89b2136c5ac508983f60882374c6c70dd1) (ReplayFast.packedGroup 6 0x1549178e5d1d060ac415c928f24aa1a2c8fd82431c8e377c742826b017a11549084a678166045c8ba92c5258202d438f86bd0d621c7438492cb05f21dec968826504d64a647238241250a00b46ef8419087639f420f851914cd4b469178075032602d405980550e12031422380a30ec621843c782010b4a19d474292cf8b6a39ea966c0b50e12106473d8379097a11441e14a29822612aa42dc87910b61aba3bdd22f03260154514877b03fd28a605a80b30e3e1c74384826504d639747238241250a00b46ef8419087639f420f8a28a597045c05991ee8ef71e4c410877b24e54b168f78e80a2eb0d64960811703421af4358833305aa0be496292c7034e28dc03a82710326029c0598055043208747328ea305620ae494792550d16090c7288de91d4a076418c80bd089245d411652c983b20c64121822ca58f069c71452c585aa4b140d092c7097a388a963c547022e1ac435d84cd17094b165c58b4302ba06d44c552c1822e068405a80b30d7a1ac438486bb1c2e47bc0d382f91c6a38fc96092c30a3238ec20c8e39099a00b425e82411c5e0c645ef52c397160cd45f252c18166045c8f78e350342385c9608e2f063206ec5d452c181664afe384917c8f5b471c3d6519da33a01aa917c0b30e12075c0ec922ea57b12bc2b5855ea577169433a52b9a51e395295bd2551c354ad61e8803700cd4ace13682631cb94ac617e82f2a55f09b473d52ad806600d46ea921b1bdd4aae13a8e54a32702d405980ad0e1239f420c8e7b005a0de425e9193042d4aa625e8bdea2730b4405980ad22714a9e1e583bea54b169410852a3868a19dc1ac82b8a37f02d405987090b7e19d28b3c055237e20843c981ff0026001c8b351bf80aa1d4c3bd91bea54311548a051a1a342081294fc0a3068a1d9442587c4a3f74a3c72380b5014e02cc38f871d0e120ae492a868b1d0a185c73e841523f6106294ec24305614a6e2288e0ca533397416a8e04a52f09ec9124ba3a4522e8a94ac8210f3d4a4e384917d1c851f1e0ec83450e121f0c3e3886110421e3c3b382070146169422a9141252309f433a528ba51638b2947c1e324f14a363f183bca5170c6472a47db90c21f6a944c68b217d4a1e3e487e8a50b1c24129823ca5071a2c33851dfa3be028a940c761014545de18c80a322ee058293fc76d01e549f672183191cb949ee9268364a4f31c2492f527780aa02f403f806724eb471c3ad527381b60462938c5250902152428f526f8a9235a2936c061237149ae0d5926984f60d4a933c07704594996110879710d5498e196829106c9498692987b50d7a06840b6818105fa0b3a92fc27704814976384924a8f7721e43dd525b850a0d4a92cc7ff24af1f243ae5255819a095c15852538f6a0bf470e5251819a095c8f3524fa2e6386a926c8670f9d1cfe39f87fea49707a413f8240a48f0f2c710524184f2083a916c6eb23e71c64432887910ed1e5e42b87968f6b1ed4914922d248247ca922c6b10d76490e266813f098548c61e891478146451c03351f38f6a48a491683071c391d1e3a38806a37309e489c4815a1fe15c23e5c367069d1ed63da90c48f7b1af48dc473b8e7638c23dcc87910291ed63da8709189a0c1c35e92311cd91ed6921870106b20c9c1a78da31cda47cc15e831f0f721ef444188690f96218c3da92450616491a924c29906b9491e3848d94a48b1b4c37582d904360d72921c709155144d63dc8883226949060d0923f838605b2433c86910cd48f63b380a2a477387c8a68e08a47303c416752379c0e48d68a68e1c900321e44005233820a0b3a918c2cf242a3872917c2411c8d48a61ac9229218948b6384922c97f31a045fc522da4522e8a8e7c0590e12453c0ff91cf1c3148ae1b38e1ca4531c248f983351899489e38d871d0d2d488e3849222a44b06ac1ab5223847e08f401480b302e148860d09188a43f1754855514d8352453290ec033006a377c6fa921b81be061c0b751bb8196467a3b6c76d10e61d328dcd215059d45ae70c86171c4945568aa9161051646e28aad1550d7a1ac414481a506ae45ac17a8a231c66086409d8db88ac7158c6d8516b851206941ab9155227e43ec38482eb237619bc33a82110cee110422d802922d6468c8d6835705d60d4c1ac8e0700ae391413180c7236146ee14586b10d7616fc90c84cd1c0e39cc8dd8b0aa4331c6c38e870908b61a6c33851b784c60994717519b80ae394472591b7033a466a170c1af05c20d5a90bc0c923b5485606f916aa287029c8a152138e1219bc33a8677088246c2908c22f22eb028c8ba879ca32f21c43cd515585fa45528c6c70903b246348cb8aa8a41f0a04384823d0482090c0eb918ca41b07642da8206a41746848a7520590c21e3a8fcc1191c0547c606180bf1b55471e430874ea2af016410c91f08e77455c6ee91c7240a458438e871b0e12380439d8193032a385c8b68171231202dc140802b2302375434b8e2f0832091c3408e3b0c2e2c928e3c70900ea01dc70b8e2f0356471a39dcddd1c0247e402b9161089209a405187630e761ddc1b4834f05a20462904c6171c7545fe384917ea37b1cec8de520780ae028c8d78120a40b030c901c14f1b6547e606a80db23f1480625784bd0ad238fa8ffc0c7014547f644187b8a3f70e1421f51f9a2d6385a8fbc0b506ad)) (q (ReplayFast.packedGroup 6 0x479e3b188610fc60de4016805507964a941df51bfa56a38828bac2d1041d3a6e22280b50e1202cc33886770cea16943bd91bf034249748d1819300aa45d48f38e5304da0f4405192cd0ec611c4430841b0fc610541df837f1d35479e8ba80b50e1202cc33886770cea16940d0877b24ba468c0c9805507aa4b348f392d107820efc25e837906fe10640d18e0ea5a3468c0c980b50e121f8c3f2886110961d8c3bc80a304da38640d184711c06106c06d84bd082a0484726833f259f14645f251e780aa02d40c9877b24ba06848d180b30e1219d42d2917507aa4b343388677034e39441368475014615ac3b4928700aa0f041df84af06fe157c8f352cd8e121fec3ff88610f921f8c3b483bf01460de41bf826d23831064726517588aa1dec0d091751c3e464470e5175816a1c2405986750b4a1dec8df819322ea3a0c0d781b307a2384c8e08ea2a2eb02d438480b30cea16940c9805507aa4b1c0d281a31c12036c8ba52c7834e0694740529fa32239ca8e0c0db1cd144e68e387fa9cd301548ba44558ef606840c980b50166015438484551c3644e472e81af036637747028e650cea46fc06d85a51cd239841ea845122eb12f408d90ed078144e63bd8455016a02cc38d871d0e1244e48e091751cd5494e30b8bfaa48f0cc442c51d784da0c6400a801702ce0ff4119513983421dec92e91a308aa390c136819300aa028c3b2884b0f8a1d8c43087770342115470d877b032602d405980ad00aa475c73281b11c0a036c89c8118a3af4974721826d06321c245f283470a320b447318419232700b410744558ef602d4059871b0e3a1c2422a9175a53e19c28a0c05523ad11560d0877b24ba468c02a87091bba4a6c8ba91930ef649746ee929b228211540d0877b24ba468c6ee929b03260154051876510961f148c99139068945060d0877b24ba468c0c980552516069c752914101461d9442587c522720d028c9c77b24ba377494d81a12346064c05a80550e12464c9238e2d2516068c0d38e151d4a036c8a080a30ec21d8c43988610f021f8c0b385191d3a106474b8379070a12f41de83cb1d19491e02a81a10ef6377492e929b2326468c0c980b50e12494c967861708aa028c3b188610fc64b449638e25034610646ff8e2306f20e1425e92470779479e05a80550e123a6420c8e9306f20e148f3445588aa4b32968c31903421dec92e91a303260154051876510961f1489c8346a59f468c0c986b10d76386422481a3034e028c7018e510ec6036c43087771c9612f42668121066a2f7a929d1a30326494c91482d1259e11240d181a71c06394406d9207097a392a967c31921894b3622981a71d25464e92e91a30e1245d60d38e1f1d0a391c74081a31c12036c8ba8193088e028c3b188610fc6464c1688e7b259712f490352c585260a5452951a9a3523a5c2258e9ca5833a040d88e08a54f1d7c051529fa37e1a6a94dd2b304ce391a3bdc1a30ef54a0e8d18e1903b2299a917c3d108e94846908827304ea38d2908ce4104e23a128fdd17d1ca9479e9538e8aa2b3393428c8d589c1716d495347c785ae0b4c42c477b8ef602cc38487c722fa380a533d15904011f1e3bd81a71c224a6c70087c7034237fc03a8193016a02cc02a870904d6382c70a86750b4a299c100879310421d9c8e7c0c50145299e10c821d1c0a299c7094e0b8ef638040d38e11253606846ff87091c16383c8bac5190c2e3572705c7c7034237fc03a80b500aa1c2420c8e0d06f20e142da8e0b006e0f2c1df87e110e61ce400c80d91bda051c70351458d721ac438485cf17e5299e05a80b30e124a0a45ec67523ce19c23e3c0b30e12075c0ec82411c051dee35e86b1022e4b04533877b06660b5417c87c7117a45148ba80bd05aa09c405980550e122d0c18c87c303fe075c12092931bb249440db8b528f87064c3e1517583260b5413887c722cd45169608a670ef60b5408b86bd0d620ccc17c87c7117a09c402a80c322ea45140d38ea500ea09c48e78e51063228928e7c193016a02cc3848241047a00b412184192296113c74c514580aa09c416a87c7018645d445e80750342064c0598b43228a115494f51458e1245149458243047945d605a80b30e1219d433885a50cee30de8ba8204917b09c40d081930166473c3e1c78f10c21f0c1a247c785aa09c40d08193016a015410c8c37258e387470d836f251e031445e87c71c31465618c8b42986f086416a80b316860c649498c3706de2d4a61bd28f1c891dee9608117034202cc0d392c52596387c03a877b043208747368e5d06de47ea3bdc1a12596387c960922f022e1af435882f90166069c9628a6700aa1dec7369195186e3a148fa9299018648428fac0b50e1202cc33886750d721ac48f3c68b0b9530de0d08e1f00ea48bc08b819301660154384827308aa479c94c92cf04021e4c41087670fce028c96680bd1cfa377c28c9285186e185c72351e784e6015406180a30ebe1d8c43888610f521e3c15082010ca647d28cac1a11c3e01d49178193014e02cc02a8709036e0dbc94c80c304ca484474284552296090c11e8e47232a479c6ef521184ca02d405987090cea19c42d28677040245d687982a094cf045c0d080b322ea069c53391ef1c3d299e03a917506b24b0408b80b3258a299c10c821d23de47ee0c980a70166) (q (ReplayFast.packedGroup 6 0x4c3474092bf1ca24c1c98491aaa62b453c3c58737238321c42d287a9238219ba983c45506a60d5c1e880871d320dfc22180c522da01d402a870926220efc2d2866f0cee4c1c1318e6526270d9c73953078886028c3af876110e221cc3fb879d260d4c461688e990886031403a80550fc61f94430884b0ec61de4051826b1c7e49ce175927325814c360438e9307a20dfc0558443018a45b403a80550e12065c95f8e5104da028c3af87610ec621c443988610fee1e743f183bf0b4a19bc33b930788e2106c1fd841d083e08c47458de922f3090c8ee409580aa11448ec80949cbf030c05e8dda812b01543f1878f077e0f2c71b8e5f03b208641004087810e0a2413080b70a321c2404a8e7b1cfa44fe20a841908360de497c4095810e0a1c13e8261016e144c28b8519033245b403a8709012a44fc20a841908360de41c291790b4a19b433b9302a5cb4b940515303833201d402a80c5088e4be40518e870ebe0f6c97ec87125ef1fdc23852d7879645028bcc19900ea0154062844725f238e473081d922d30864533513f80aa1c043848da71cc638ec062844703b208640518a670ebe1d843b185a510e221cc430866d0f521e743c78677053a08cc0ff8637048a16143e34095810e0a0c05792f6810f115438f871d0e124b5c043870925ae19d4338809522f214640cc84551cfa4c0c1a992c101b644fc22a835705a21c6c38e869b1cc616fc1318e3b03b245a289fc2a706ce44fa96bd16d012a146422c8e8f26064b5a8bcc519033201d422a871b0e3a1c248bc86710cea4bf420a93010832106c7238e4b004e0de41a982a725f21a6c72185bf236d4bf622a87091cfa39341a980c5088e497411e8e3b0556398c10c920ea2f31c2422c9178812b115438f871d0e12025422c8087882a1064016802700420e1404380b8812b4bf4136930d0a3206648b6807500aa1c2496080db018a111c051875f0ec21d8c438887310c21fdc3c0879d0fc605849888447016202ac74783d1254a025411652fd8a321c2497e930708b2009c20c530d80be45b422a871f0e3a1c24983826d261a116420a8419017200b40108385010f021c21f530d8a32066403a80550e12031422380a30ebe1d8c43888610fee1f8c98693118ce219d433b85a51d1e4c3e22380c500aa0f4423a854907814c3603a8519018a066402a844701461d8c43087e30ec221cc3ce87810ebe21c43a5805f01563a3c1e892a5045a02540b0930b800a019a952c05503ae005c0ec83bf254a38ea04ac1730e3e1c74121930b011e02540258434a6171c7c38e843b1bc601f45e653078a324bf498092f7a5ee392a97ec70922f345f4726516da2f245b414493071d0145b69838e8122da39ca8e0c677054145e68e080750e124bf422c84150832106c1bc930b04c20a248bc8e7aa6171c7438492fd08b2105438f8419070a10fc0108027005a115405c8087810e07da734ce4b1c0611441e88e68a5fb470428c8e7d051245b473851c18a321c2418c92fd004a009c05780b104824702984c2e11ce54c1e384831925e63942981ce7d05124c0a982c0cb01714c0e1708e70a5fb1c2418c92fd25e6392a980c70925ff0a0c120802d08b2106297ec31925ef146422a871f0e3a1c2497a8459082a106420d802d06f20e1421f92f725f14bee1418240a5f301d48bcc0c507a245e297bc70904c2099c05c8241019a390a97ac7091c9a4bce141917ca5cb1d8c8e3806888ab031422a52af9d4a12f470a51938d761ac426692e48ef712f45ed445583421154711845503421dec92e91a3032601548c981a3034a069c9578e9b01461d8443987811c1a392c73d80db0632059a978c00900cd4bbe8c88e44a5db0c645f252e98ed2028a8c9c45503421dec92e91a3032602d405980ad00aa06940d38e7b255e3a6c051876510961f148c952d386324b1e3849252a583384428c8e0ea327497472583190e123a4c28c8e8f068e10641689192a55f4abc92e8e4aa3cf112474b51a7a5564b0274dc4471d2511560d0877b24ba468c0c980551d36111422a8e2d1c324b4c13780a288ab469c22a8e9b0ef6497435887090d7606940d392c71c8e3a148f38e09099a12f473e86170a3234a2960ce4704de3a128d3c455088a3a6c0d0877b24ba468c0c98055022e06bc9608e471d0a09bc051876110e61fb48f391a71cf9479e0d0877b24ba468c222819300aa115474d8e851c8e09bc05180b5016602b4384841923ce0e1473c52e59c06394495ac4bd1a5911562228e9b08aa06843bd925d2346064c056805506664aac05187610ec61d94439886110961e043f1881f25a6068c0d392eb25d24ad40b080d901b64b946f652b5834e068c3bd925d016a01543848319256a380c7288e4d07a212f420c837907794bae5f283191c06394425e8558a5d306843bd925d234611140c980551d364aac05192d30eca212c3e28455015a057492e92ab23724b9e1688346a5cb1af435891b9059a0bca969c4451d361dec0d080b5016602b438492d30832479c1c28e20a5c7106c20a52e187a2019a96fc41b08dd4b7625d8858a5b716941a0c21505620b441ac8340a5b3007c10852d78d76151c35884cd17ca2f7c28c92d5897a383a969c77b24ba0684968d26122d638b2966c61708094ad60c981a3034e380c72884bd0a321562955c26d2555) (ReplayFast.packedGroup 6 0x47ee02a80a30ec621843f1876710422134380931722e6368a6cfc19900ea0c640628d9e9c1707445f54d9f84da4a8402a80a30ebe1d8c43888610fee1f8c6cf8e0b0e122fec95080550e361c7434b8bfd0ca61a0473083d1227f4c341e083790a924b7c20b4e0ba54209b402a80a30eca212c3e2871b0e3a39ac34b834317fa0a645244d9fa5420154051876510961f141a382d124d9197605582b8812b031404387c71b3a19746cf8e850e1202dc20c838506f20984950819900ea0154051876310c21f8c705827b264a02542da873a9c17021c74280551cf638d47058e789b3f1c2405b8419070a0de420a841b04c24a840cc807500aa0c648e782610d621ae42e781990e12367c5fb8bfb0ca64c0a6cfc76510961f1435886b90b9e47ec720465d818a3674043913f0d621ae42e792a1033201d498c9325254201d40cc8e8504de01540518767104221343b188610f1e1f8c3af88710fee144c28b8701264e16d48e5930f17ee197410c863106360c4c6cf92dca64f38d439dc73b1c654c9673d8e39231a398298cc0872542367489f8e850d621ae42e7931917ee4b5c991c5b522e638d298cc075033209bc02a80a30a26145c18d831326324c6a990ce7b06a64c7e1b38e6ea6334c6496b531b88aa476671a91d906a54c663b38821109a1d8c430878f0fc609bc22a80550e0207642da9317040e368c97cc2d106ad4b5e8b98e7aa27f021c6ce819900ea0c6413692d7018a4a8402a80a30ebe1d94438884b0fee1f1489f8346a48b0e14066843ea27f1ac435c85cf17ee4a84922913f1c7149163848bfb0ca60f4423a8549248a2f7a96bc0c51c8209b435886b90b9e4a8402a80a30eca212c3e291fb97ee0d1c89fc1fb149136760438d9d227e497472391731bb944fe0438d9d1d0a1f1c950819900ea1c2489f91fb016e09841408277083239ec71a8e5d070a16d4061821925ae39e28fdd2bf227d47661b38e329d0b4584742513f9b3a021c950819900ea015472a8e2f1c8e09cc89f80c523b247ea89fc0871caa38bc1398e4b0f8e1c2405b913ea3f71ddc22a835705a2466c70182e11c8936763e387091b3a02dc13084150832106c1bc92f924ba47ea97cc7c70e12367405b8419005a098497c8277047e031404386b10e121f1c35c85cf08320e1420a92a1033201d402a80a30ebe21c43a593110e3e1c6c38e8709087e1a5c046931902ba2fec5fb865317f94c66384931aa62301547208e971cd63a3410c8037079601a297cc7c70e12367405b841906f2105420d826123f74be47254d9d8f8e021c06291fb24ba392c92e92ab0a26145c28c870910ba02ac89f485da4ba0f4495080750332015495580a30eca212c3e2875f10e21fdc72a871b0e3a21741a286972622390a1a2d25d25560d0c1ac8bbb0e361c7415c86910bf60d1242ed25d07a24a8403a819900aa4aac0518767104221343b2884b0f8a1d8c43087e30ebe21c43fb8e551b3a1c0438d871d0e120c5c18893170b4a16b42d886af10ba215c42283450d2e390c3408d9308e218d430f434580c21c2410a821105a200b41a2841706b2106c15c867708e14c5e32e93170cb547ee043870923f645f498c531d8066020a98dca131422194c5075319810e4a8403a81990666484402a80a30ece2084426876310c21f8c35887090d72173c28985170e02392c6ce8e2f0b6a362c5fb865b062e0c4498bc63125bb01541e8930d07820e0c96e51fb8e1247ea939c13d05e1076e0518767104221343b188610f1e299c102865b03b60b5c33d88589d173a7435c86b126311f1e04385190a26145c950819900ea015406287c704c2028c3b2884b0f8a49cc7268e8b1cfa0a1413d8e3b1cc6463610c918c9d17146474e871b0e3a0c647458279262d3a2e28c8e8b1d394c662e79307a3da2fda939d2a100ea0664062805504c2028c3b38821109a3a746d387010e361c74140925d04ee39f471d86971cc61a0410c865917fa196c8a48317062216cc2d7863710b11f1e28c80c5010e3a7428985172542066403a845500aa4c1c95f8e4d04de028c3b087630eca21cc430884b0f3a1ddc3c787c50f8e018498c8e7d06ae0b4493953199d3a1c6c38e83190172034c98bc6971cc64c463408bfc8f8f09bc22a8e3b0f8e39f41ab835305a24b923e3ce3b03b209bc6d3819900ea1c0418c822d04660d0c1a38637065a18543e35307810e1172972c055229e086473883671cc53a2e18c819904de0d1c28c8e3b05aa4b0430cc13d1ce1021e38480870c32116420a84191d26106c1bc83851d1600dc1e5807500aa0314222916d04c209f414382891cca38fc7408219032e4b928b6c445018a1c2433886750cee169423890bb261918660438e990a2a146c6d4916d00ea01543808709018a110c98380b704c209f414382890506399471f8e811ca208640ec819714ce028c2d287610ec619b443988610cee1e743c791490466453c12482450c321f1a983c087018a115402a8709260e19c433b92bf1ca24c4404e819723563a041ab835322e60b4417583591cca38fc879c219054243cc8a753118e1219d42d280871d32115498b8e8106ae4c447499309888601541bf9308a62f1c2433a85a50886031403a805504da028c3b0876310e621843c0879d0fc6475c749930d80aa4c261e883bea60f021c74c80ab1d26)))) (q (q (ReplayFast.packedGroup 6 0x43426d3c0550b4a299c10c8e609b3709f46cd415b832e01d40ad4d9b80aa028c3af88710fee115418885650ad61c2486886770ce23a5a188c45b1d2d07762d7826d00ea065c02a80a30ec621843f1876110e60c64043854708aa1c0418892d31b4e07742b484af07a20ef43ce878100ea005400b838102c208cc116852b0662183c85941dd8b5e09b403a819700aa028c3b088730f3a0c4496981dd00c219443b188610fc60c6405b83d1254a08b41218d9b0c26398a6cdc3d1015602dc0308075032e0154051876510961f143b188610fc61d7c438874b04624b6c986423180aa4bc20efc56b08e9077618886510b5e09b403a819700aa028c3b088730fda1e743c083191d16194435886b90b9e0c64136819700ea1c04384851b0a2a475c30b840104662fcc1188643002607640ef81dd0b6205846cd92468623021c38d871d0e120c4485e917f1d3a116c8e8c2870ce219d42df869aa2ff16bc1368075032e0154051876310c21f8c3b088730f3a1e04043845523ae45fc8e850bd862216bc18c90bd1c76398c10c8a48862316bc1368075032e0154051875f10e21fdc04384550e120c4413c91d11d3a116c33885650cee15ac91751d180c216bc1368075032e0154051876310c21f8c3b088730f3a1e043af88710fee0c64043845523ae0f449848d9d077a169420d83fb083e12bc96c82310ad2090c055845b012637aa188c0870d721ac438490bd1d3a116c18850bd8b5e09b403a819700aa028c3b188610fc61d84439879d0f021d7c43887f70632021c8eb845500aa0f446ce83bd07f612bc119856903b2116c7204d9d80aa0f441de92bd08dd16be0cb808700ea36742d78e37260211148f34e37888a392a2d7c45508ae15a4257870908320e141bc802d066601542d7925d26020904908827701461d7c3b1887110c21d2c3f193111c6e47ec71c4e3780aa0ef41e183cb0b6a38da2d7c45508ae15942b5870908320e141bc84150836392c72485af079642f26cecd9d0892367413a8197010e01d402a80a30ebe1d8c3b2887110c2212c3fb87e30f8a474492e8e4d1c964a1692e805506fe16bc9428e430d020f4423a92bd077916be22a80550b5d4a1613c837f00c209d402a80ab07a24c241de85a5095e157c2b5821508ea0b4495151d19b3a021c6d4928f23a2065c03a8e3904ea015405191fb8ebe21c43d487091cc208641fc82750d020a728e8c27500ea065c02a80a30ec621843c7875f10e21d2c8e68e3b23da398c10c8201000e01928e6c07500aa028c3b188610fc611541bf92bf22ff02dc2d7c569095e16ba6d4c27500ea065c02a80a30ec621843f18e4d1c5e392c2da93089b3b021c33d8e9d0886395492e8e41066648440cb807500aa028c3af876310e221843a587e3257239ac10c8e9706fe0f4422a80550e120ef403484af006615a46f580b723a119ee22a870908b615942b58d9d24ba0a1c33886751c9636a433b85bf0cf6394c3ef83d510e21fdc23a4d9d8a26367c6d48d9ca2cf08648a0c2d522cd36a622284431d1d367e13382711c613676289845b032e01d402a870901461d8c43087e30f1e19ec72588bd8f8e0a0c95d47c780aa1c2471c8e4b1cc20a0c120821903ae080233dc45508b615a4257805525ea0dfc2d7c3d10779144e22d83438d721ac4384831184fa22f20edc0d30171056e06d809585aa481a043c087012a056c74985af018a076c7408311239a46aa188cea5068609bc229807500aa076418885b50a26299a0edc0c500ea065c18c8ea503b63994309c71b0e3a1a0434b8bfc83b7076c7528e9308a609bc02a80a30ebe21c43a5876310c21f8c30980610eca212c3e287f704f219ec98685a525ce085233dc2790e120de420c80ab0689184e7528e9308a6015471f85b50b674bc41df45af810e02547528e9308a601d4728925d1c7e09cc2da80c522fe3a040cb925d1c7e076c749928f2282144e10c8e6483b70f44749415b810e02547528e9902b6030c05e8e651bd245cc740831703b50d1e2da8bf2862f09dc942415b810e02547528e9902b63a048bf8e510c2e0c5c1a1ce3f253e377218bc0950e120c44732821915510c4622a827b26260d4a0adc087012a3a940ad925d03b74b4c728415b810e0254752844f00ea065c02a827501461d84439879d1c7e056c728861706320764119415b812a38fc0438ea5089e01d40cb805504ea028c3b2884b0f8a145428d8da90e02056c73282190a2619ec0ed83470686431416b82d306b6184c42c41db8cf601d40cb8275062e0c440ed85b30b5e2162289c2750e1245241fcc243047f078c11f415b8ec221cc39c875f10e21d5c04a807500aa1c2413b9285047a09046f4824303ae00cc98e807f07f2056c00c4095818a367404387c7012a367c742826f2542066403a805501461d7c3b1876710e2218441087f70fc621342898ddd1cba39ec89fc6811b461962289c087254201d40cc8d9d0f8e02546cf8e8504de0154051876310c21f8c3af88710fee144c3848bfb25ae368e02a870907a2145c3298da28a2f0f4402a8709227d144e03a819904de144c28b831b06264b5c02a80a30ebe21c43fb876310c21f8c38483d123f616c42d686791b4711d4238854908360ef41bc84168cf31ac4380871b0e12194c33c8c9f10b21b1c3658da31b2a34748c885030df5) (q (ReplayFast.packedGroup 6 0x1d47528e9d1c824ae425883ff0b560c64750841d1d4e2ebc1f28e8c87770eec6ac47e9877a0f041bc837f0cf247b474e45ad810e1ae435885ad1d0238d40cc87e91d0a37be2e78c378b6a35623f4c0b7088a021c03a80550e12116473e837f0fd24c242d285ab0cde1a2c74147e98fc21f8c43988610fda1d8c1ff80a3083e09ac6ef83171c8d16b61e8844500ea01540cb85ad2422028c3af876310e221843a587e30fd204cc0338009006a4c346fe85b51bdd1fa603a819700aa028c3b2884b103e02dc04392bf25d5077e02a81de8b5b065c222807500aa1fa42d680a304e238fc25e84b11c0204fc71e45ad8fd2116405b83d1088a021c03187090ec21d8c43988610f021f8c0ee930d0b4a19bc3458313027e16b23f4c459032e02dc1e8844500ea01543848bf3014609b413892f51c5e0dfc18b823d077a375412187e9083e495c98e4bf380aa1d843b1887310c21e043f181dd077916b61f98c8686270c4c2d58e3f097a3802189cea3097a384a0eec197010e01d400a837f02ce0c6497a4087818a021c18981dd0b5a30dc74a8ddd17e53a568b98bf2986f115438d871d0e120a1c33886751cf616fc1a9931f0d3516b604381dd0b5a3a145f991730e361c7434b8e391cc208643408aac97e7021c0ee8e7a8ed3028c8d7811a8b5b021c18983430b5a3984309c2651c7116b60ee83130686021c73d840f88aa0154384828906a60d5c338867506b20b4433b85a51cc238e410c8c3683bf019c00483bc82bf1c6c38e870923a1021e2d6808708aa0c4c2b2856b0ad212bc0ee807500aa11141e881df24ba103c7428ddd1c8e3974137868108ea1ffc3e487690146057c309440f850e2fca0efc3d1088a16b40438455062615942b58569095e077403a805521763a146d28e9502be028c0ef840e9d2b1ac435c85cf1d2942ee1e8844500aa2fcc13082890506391c71a8e5d03b2086485d83bd06f20dfc33c8e7ca1771c243ef87e710e220843fb879308ea080433b85a50cd93a2e17583568b5b0c4c22a85ad1b13034c23b4bf3888a1c2433886750cee16945f946798e1210622d6c1dd06260d0c742932300aa0c4c04384550ad212bc2b2856b03ba0d0c74283d10cf2103c22986b10d72173c03a85ad17ed2fce1e0879ba17611d2207c4530e121d7c3b1887110c21fdc3f1846f077a0f0420d8379081e47b233cc3d103ba0c4c1a18e8508a6021c22a85650ad615a4257807500aa0dfc1de87df0fc621c443087f70ec611bc1fd90c50b5b057c051826104e64c6a189c1dd010e1c6c38e845b1d0a0c4c73d85ad1cc21a5c6ee86811c72086455645ad88aa02dc0ee83132641146e10c8aa686270774043845b1d0a115c38d871d0e121e6c18986970a36377473e8e5d0c2e1a046c9451b810e116c38d871d06261a5c0ee8e850f3609bc22b844100ea056402a86b90d621c242e7831b0c2e077c051815f17f50c6e02a8e631c7647b410c8d8883bf1d8c43087e30ebe21c43fb83d100aa0dfc98483bd0b6a12bc718855f0d02077a189c1dd010e115c5f983131cfa4644738431386260774043845b1d0a4b1c3cd4313810e115c0ee831322e639f2189c44100ea0774043845b1d0a1e6c137805502be028c3b188610fc61d7c43887f706260c6c5f983d10a3614541bf9309077a16b42d884af0abe15ac33c847497e70774043879b08ae02dc22a8e8b17e639f41a983671ce12fce043845b0d621ae42e781dd1d0a02dc22a87090c2e2fcc2da91d89d170774043845b1d0a1e6c1378457088202dc03a845500aa057c051876310c21f8c3c7931b03b216d4984820725f239f23cdc08708b607743cd8e8b24ba37747234e8b810e116c38d871d0f361a5c1e881dd1d0a115c22080b702b21ae435887090b9e2fd411e82431d16057c74acbf70b6a184c7184e8b9b4a01d402a91cd1cc638ec10c86812291369613482731c612fd602a80631c8638bc10c85b517e91e6e0ee879b24ba4bbc723479b83ba021c22d8e8508ae1ae435885cf0f364c1c7458da5062e45cc7234e8b8e3e1c7403d841f08762f323cdc1dd010e110405b807508aa05743cd878b1b4a0c5c723835306ce39126d2d28f1bb11e6e0438457251e39323c5c03306fe107c040875b0eb2218443987e30ff236720eec0c503b916be16a8617168111de03082790171077604384550b5e09b418c81dd08ae15947458e9508ee366c3a7c71b0e3a1c2422491d11d2d11de384808708ae10641c28e871b4a11542b2856b06f2105420d80750e0238e48f383431cc208640ec803700aa0f6c034874b0e9a1d3c438887310c21e2c3cd87d90ff60804119822d07360e7423b85850c6e091429385d30e853a562228e8a9d130f4c1e58e889d17021c22a81dd08ae15942b5870908320e141bc8415083616bc136819700ea0154051875f0ec621c443087f70fc636747438da787b611ba6cdc70908320e1401384150e3a09e405c80cd219d07760ee84451d1e110c0eec5af03ba366c9698e8e9b3707742d7826d00ea065c02a80a30ebe21c43fb808706223a5c6d38d9b1d1d369e22a85650ad61c2414386751b4e16fc90c4da784f21c2433886770d1611d41f18e949b37021c22a83110aca15ac2d7826d00ea065c02a80a30ec221cc3ce875f10e21fdc18c87091c72076411983fb1d2e366c6d3866d0cee) (ReplayFast.packedGroup 6 0x59622c845b05c202ac05b80b107a20c5c043807500aa1c6c38e870906824acc051875f0ec2077443888730b4a1fdc3c0866f25b219dc34d847508e2106c18d8e991d02107c18c8de902ca05cc048431b87a2021c2b78def1cfe39f420e831b1cf10d0622c845b05c2497405b83d1062e021c03a80550e361c743848e471ca2390c726826706fe028c3b081dd17e621cc2d284b10fda19bc72783ff0d361074724831b87ca321a170c317010e056435c86b10e361c7438482e10d2e173c1a0819703323a146af86811c62399485e85b508ae355430b831a86830c5c1708bf5016e01d422a805501460d043b188610f1e36941ab916105a2483439d4da585c20d041e88227062e2fd40438da51d364bb471a4e9b80ea0154051876110e61e043af88710e96021c0ac82191d4201a42da80051d0a4a2c0b34da5a5da39725fad2111b4a45821a0c3170e1202dc0ac83d105c245f435886b90b9e1c6c38e869717ea3952170c0b707a20c5c22a80550e12116c170809d0332384c71f8e6506a60d5c10c835905a20a6c98a8e50853702dc3848241047a075c121829a85c3116c05b831700ea115402a834106ae0b441708e3f1cca086413280a324164312170c3171d36089c17091b704d638c2170ce9b08aa02dc1a0835705a20d4c1ac845907a20c5c03a805501461d8c43087e30f1e0b8420292e51c75101603a805501461d8c43087e30ec221cc3f6808706fe4c2420285a522f3484c1148be485c302dc02a8e6306fe0ef472d84bd05c2381274dc0b708aa0d041a9835907a20c5c03a870922fa3a6a862c709016e0f4422a835306b23a6c11e824308b20154051876310c21f8c85e92132296169410c93091c7542f605b92929d3701543848e431c5e099410c80a31d4247043af4a438632290a1a0c0b707a21c2474d917d0681161632883d1062e021c03a80550e021c6c38e87091b3e4bd4051837f0ec207745f988730b4a12ec25887ed0cde10141ff869b0b0a18d42e8861d107e321c44185ff10c61ba46b04e9b88b202ac05b83d1062e01d402a87092566028c3af81dd10e216943fb866f0cee11c46f7841b1c6a39f472e841f083a08648a48ddf22f239e21a0c0ab016e0c5c03a80550e12390c7238e2f04ce08640518ea10ebe1694438866f0e961ea433b8069053a00cc01a82431bb2467c6f8431788aa0c5c1a08d9b888211142218e9b0aca366c7474e958c2e3a3a748c2791d210d0618b827906823a46030845503b50d068b983409d0f0dfc9664e3d877a00541bf81211c1d217625e811a8e8b065c73d4341868239ec18b925d0682021c71e43418e8a0c5c043807508aa01541e88341032e06547098e851c12115c73e837f1d2a1fbc43087e31d0d0d0618b925d0e8a469c043807500aa028c42e876110e61fb41a08e811d0a115c73e837f1d290d0618b925d0e8a469c03a805501461d9442587c50ec621843f1876110e61e743c0885d015609e403080871d220c640b3801500264c3411685a504860d02748d25d1ca2115c3b2884b0f8a1d8c43087e30ebe21c43fb925d25724a14726485d87a21d1418b808700ea115402a80a30ec621843f1885d1d223a1e7438e6c9d23151c35886bb099a4ad4704485d80ea0154051876110e61e043af88710e96151c22e83d10156021c85e87651096207c1fb831704f2021c2ac8555096e15b442e4e8784f201841719241042a00a42d28131095e0f02741ce7b1c7b4bb47254e13832e066474047458e8a0c5c92e8e451cda37be04392ec8e8b02ac18b827900c20dbc15c86650e8907763b188610fc61d84439878126124c340ee8e7c862f45cc18b4403a342028a1ddc2d517150c5e20183171c6a0eec0438e1306863a1473d86b90d6237ba709c08700ea116c22b8e7b1d0a39f42da837f26123a543f08da990e61fb218bc31708071104222844906863a5a18bc3bb08060d0c90883169b3b09dc05c431788aa15a4257834300ea065c02a80a30ec621843f187e90ec221cc3f6879d0f021d7c43887f70aca15ac3848e391d2e056c70684c11d220f84237841b062e10547474317810e01d4709841f259a378418b8e4a8fd301541e887e88807065c1dd808700ea015422d84572422028c3af87610ec621c443988610fee1fb43f184031c7238ec720837f1c7a3672201c075032e0154051876110e61fb43ce875f10e21d5c22b80b7010e1c246d483d106223a3c741840307fe185c0048e869b53116c22b8075032e0154051876110e61e043af88710e96021c85e92b9251e36a285ec3191d474c2c0b34ea180aa028c3af88710e9601a40038a668b5b0ab405c43bb877616b473d4e95a59a0ffc723841f062e377a2d6c3bb0b593a3602580908b5b021c5f283190b593a1e7258317047a378412180829d0709c405580750836107420f8e871bc20c5c0258e4b2592024a709c19700ea475c2d6d28f1c950eee04386b90d6216b41a185cf077638d461b8e84877716b41a1921107a21114043807508aa015435e86b10e12065c05187630eca218442587e3103e1fa425780d307761064013802b017209dc975927302610eee3b188610fc61d8443987ed0d621ae42e78445010e01d41dd930d1c2647b42da83ff1c7b4b3420f8e2f062e3752709c76310c21f8c22280870d621ae42e783bb261a1d8443987ed07a2))) (q (ReplayFast.packedGroup 6 0x1ac42e78e170b6a4a3c8b584571ab2021c7168e170b6a1ac435c85cf04ea031422080550cf61174714893b0627028c3af876310e221843fb87e30a2d076e043845504fa03141898e1f02e2008c0ed80872476387c90e80550882116422d8e7d1d0239ec1bf8bda86270c4c748834286270c4c043845b0cf6110405880c504fa115402a87ed1c4601dc136914d02e2028c70680d50ec621843bb8119186e0b5471c4313810e116c22c83fd0d621aec1898e251d32453470784cd25690c4e189925d010e116c33d84410162031413e845500aa184c8a681710052035410885a5261216143f2826d10963944701877910b9184e189925d010e116c33d84410156031413e828b0e12386413686130b0a106c20e841f0b4a38846e9866f0096024c15592b68627021c22d867b08b21104062827d08aa0c4c71d874f1c4a3a64138807717e50c4e043845b0cf6110413e84550e121f1c8a6817100520904189826d04e238ba189c37f00f20f44062827d00aa1c242c280a30b4a1d8c33788610d161f8c18983bc8f8f021c22d867b0882031413e87091c2e09c42c285a50b5619bc3458e2a87fb031413e808708aa0ff470f81710046076c043923b1c3e487493080550882116422d8e7d1d022f8c73d473b82e2008c0ed43fd818a0ff422a8d89018a0d0c1fec08708b619ec22c844101621f1c136807704fa0154051876310c21ddc1fe873b186f021c22a80551c4645340b88e0d0052035408c82d124811cee043845500aa1cec7128e99229a05c470780d510b90ff63e3807704da021c22d867b08820154051876110e61ce422c827d17ea01dc043926108aa01547118e391d1e05c40ec83fd01aa037c00c80351bed2fd6043845b0cf6116422084550e76389474c8e3b17e745340b88e0f01aa0b5496547c784fa115406287c724ba366c6c480871c324534701845502e2037c6f8803524c2015422c845b0e9e39443f68be387fa2f6e1e884bd00ce290e1de88bda2f61d2a3a2c08708aa1c2470f87451c8d1f1e1a180c504fa021c22c845b0f8e1fb43a7867b04e2110413e873a8fdb021c22a87091c461d1472547c7810e11543848e170e8a38ba3a7c08708aa1c247128e4d0e8b47140b8473b810e49841fd86128cf7066c0cf8e11229a38a2309c07907a201543848585014616943af866f10e219dc97b458580aa01e43a09308810f0314043440f9c6a3a1435c86b10e12173c73d85b51aa9101609e82f8863711248b0431780aa43ca170d2c318710a6e02a8219053508f6257856882cb48247204087862e059422080a1088a112474b874f081e3984224844508863a5c0438e391cf63a3c10c9301148638da0eec31905aa2ce20b2c23d062e1c6c38e81dd0d2e0594043822b1d2d08f618b81651cc107760b2845503ba0a241ab823d05be39ba11ec3171cc208f4309840e847b1154144835705a201d402a845b1c723a4c10c82650332483c051920b1c9507760b2808703ba497474141dd82ca1d140b28e7b010e4bb418b807500aa05940ee826701461d8c430878f047a392c38488bc847b0c5c043807500aa1c2405b845b1c2638e473d82710432028c3af876310e221843d4878f05c21694337867722920a8412192c3047a0b448a78e4a85c338e402a91cb0f8d077618b8e6082cb0c5c04386b90d621c6c38e81dd0d2e05946ee91610b9e08ac61b8e3082cb0c5c38d871d03ba1a5c04382e124ba1cec0b2819717c505960ee82e124ba469c04383170e7605941e8807500aa1c24051875f0ec221c443987f70fda0c6c7428e470d023a1c23892e31cf90c6e0ee82e124ba469c03a805501461d84439879d0f021d7c438874b010e0c5c38d871d0d2e1cec1e8831b06322f6a170c3170e361c740ee8697010e01d402a921105c2028c0cb8e8504563972170c71b0e3a1a5c1e8875f10e21d2c170822b00aa161472042e18d621ae42e78e31186e39aa0eec16507a20c5c043871b0e3a1c240ee82890ce219d434d85fb190d077618b816502be11540ee81971c2615a42b284af0ad642ea0eec3d1062e01d402a81dd2566028c3af876110e221cc3a5878105c2101418c8e350b0b08640354405810e01d402a8ea285c301d402a83172566028c3b088730f021d7c438874b044e021c93e8ea283bb0c5c17081dd1b3e099471a41dd85c205941e8807500aa1c24051840526020a0c95d81dc880b01d402a80a30ec621843c7876110e61e043af88710f521d2c04387091c5e391c10c8ea100d2169400280070cda059c0ff8677066a0a82170c3171cba390c98082830cf616147324165862e021c38d871d0e120b8492e81651bba1a5c39d8405032e384c7428e4708ae1a0473e86171ab51016043831705c249740b28ddd0e361c7434b873b234e0f4403a805501461d7c3b0887110e61d2c3c0879d080a2f6c18c8be384563a125edc08700ea01540b38be3000a004c034829304591cee93e8be4880b1c6c38e86971c860c6e72a822b8d02357a0b2c2e1016e115422d81651c263a2c8d5416588b2116c170925d016e0f4418b808708aa015435887090d7605941a9835706b20b4416f82eb099a0c6c2028263068234a41158bda880b0f4418b807500aa028c3b188610fc61ddc71e83411ce6101496a43419cca12f4702431b9ca23934701837f233612f43be92870779) (q (ReplayFast.packedGroup 6 0x1d7c3b0876310e221cc430874b0e721ddc3c7877900321f1670092010235006622a817101be03548a6805503b2006401a8df31bda086416a914e8ef311540b880df1c8637c48ab8e2e8b0b11540b88023229a1ac438486bb0cea02e42d280bb0b0a1cee2b487c70ac916166cf80870d621aec33d84cd08ba398c71d8e0f1d32086425e82d514591176225858485a7076c0b280871c4a057c1bf844b02ca021c70d80c308aa385c10c82d30aca11742ba8e2688bb11542b484af00aa0f4c1de87df10e21d2c03542d3810e385c10c82d3050638640ec844b00f2099c061926100aa1c2433d80a314ce1d7c2d288710cda1ea43fb8677053a08a41e8847107f62f92169c37f010e498435c86b10e1219d433885cb0bf60f448b683fb14ad076e0b2808708aa015438480b1016e110422d80c50cf6076c8a681710052035406f82410c260b4c7308e8f1c1a37dc03c80a30ebe1d8c43888610e961ddc8ab811922ea38e2169c165016e1c2422a81db02e200a4120861301be021c22d867b01620b4c10885a508b9184e959929b1c85145e06280551be200d497042d3816e1c2422a816503b605c4014824101be03548a6808708b619ec062844100aa367c28b807701461d7c438874b05a6398c71d91571bf10b4e1bf844102ca367c043845b0cf6031402a80b70e1211540ed8171005209048a680d501be145c03b80a30ec621843f186bd0d620be493083d108ba2fd41de85a5258645e41a041db810e116c33d80c5088202dc02a87091c3638947148e2304ce01e42c283d106fe028c2d2875f0ec619bc43888610cee1fdc3f18475077a15bc25e8e271bfe050c70e4165810e498422a80550e12076c0b28e1f24763a140b8921d00560b4c03b826f0c2e39f420c8e7b0882115c0628e8107a206748a342d382ca1d1413b8e4682cb076c22a871f0e3a1c240b282d324ba09e439d860f082a1064922847685a7059404384550e120b4c30984191c4600ac0b8461385a6076c9088165010e498422a87c50e7609dc74b8e95229a3934701819b08ff11540b880d5229a021c930805500f2113c30b8e2f1c060b5408c877910961d9405180bd062746246ec42d7810e19ec22a817101aa453402a8e551d4a15b403b92a10ef2212c3b2861301450b4e0ed921102ca021c22a80550e120c4c2b484af0fd2105420c841b005a00ac1bc838502e238847168e17215e00dc1e5845307861f7c3f087e710e221cc41087d70e721e4c1ce839b24be021c93086330b06366402a8701234638640ec91cb241a006410e82d705a611fc8af47e982ca115418985690aca076c35886bb0f8a45343e3c4f709911f16947860e86271ac40ed86b90b9e48440b2808708aa0154384867b062610640158379070a05c47108e2d215e0f2c22983bf12761f8c4308763239d185622a817101aa4534043867b1c2a4abc72082d5240e184e05e84b68627076c8d480870cf648440b2926108aa015435e86b1018a184c8a681710e760be406a827706220c4c03b80a30ec621843f187770fd215b425e91a48c2703148d480871c5a385c71285b50b09183e04392d0868b01dc90343118d621ae42e783fd0689059622080b103b6021c22a8055018a0594188867b0c1e4974955830f229a05c401480d51c96383403b80a324821d8c16891bc8c1f021c0b283110cf6076c908860e862302dc04392610622115c74a87ec8c1f031422080b708aa0154384830f229a05c401480d50482392c71c8e0d00ee0b5439e45b38882021c93080550a2e01dc051876310c21ddc2b686171c7612ec707456d80aa385425d8e408a2f110405b80550e9e38bc701807905aa028c8d791f8861f021c7114165816e02c40ed808724c21154384830f229a05c401480df04824aac04282110b4a059422b855508bb0f440628441016e01542c2874f1bf201dc01a914682cb076c187914d010a02c422a8171005202dc108924105a21694384824125560f440628441010e015433d8165232601dc051875f0ec621c4430874b0fc616ca0b2c45d010e19ec05b870908aa0c3c0b8802904824aac06a914d018a110402a816500ee028c3af876310e221843fb87e30eee145c08c8e1082cb02dc3848455061e05c40148241010e19ec8a680d51cd23942042c0b70e1211540b88029048203548a6808724c21af435882f9010a115c0b285558336385470783158c2e380a0b2d2ab018a1104043926100aa0c541fe807701461d8c430877702ca01542da8e1509770b5408c43158d621ae42e780c50882161471d8095862a383a042d14d0d7a1ac417c86b90b9e02dc384845502e200a412092ab01aa00ac0b6817307a20314220808724c2015433d845d082e106c1898095232601dc051875f10e21d5c3fb847117ca08a40428d590ca612de8c48dea86271ac435c85cf1d4a38fc70885b50629025695583d1018a021c930805506260ff403b80a30ebe1d8c43888610fee1f8c2378da30a92385404a8e4087fb39542da8e2e86271ac435c85cf2556031402a834500ee0c4a1a2ce2f1c060c5616a8b94861f0f440628441015602dc043926100aa1c046cc8e2d04ea0ff492e91a31c3245ac30a860f08ae19ec71480a30ebe1d8c3b2887110c2212c3fb87e30f8a207c6d183450aaa156418783150ada12ec25b885887fb021c71692610d72) (ReplayFast.packedGroup 6 0xd5c1ac82d1062e026c33b87930cde20842d287e72612388a0b2c01902ca03140ed8341061f0c3c6ee41db82ca115438481db02e200ac20c80b70625076e0b280850032021c02a86b90d62385c7118e1b043209940ed91610b9e114c2da92831162483a0b2c0c50032059422a828506a6497418d923f0032021c70c8263249d0c6e00c816508aa0a141a9806100aa0c6c0b6817101aa071c05c844108fe028c03b80790e9d11fe00c8455050a0d5c16880550ec621843bb811900321154142835705be021c91b4341a2e6006218dc01902ca1154142835705be021c70e416580321af435881650636453439c926b252e0d9c17a431b81860064043924e82cb00640b28261063645348f7431b803211541308353010e385c132922b1c3505961a0801906360594201c019229a0a248f7434182ca00641898281068201dc03c8e4c8683021c930808500320594189828105120b5c8b0805501461d7c438874b0ef2185c8c68e3a862745348f7801882cb02140438e1b1c4a385c2218219010e389403c801908aa0154051920f0ec6183c70c886105121e3c8f48356810b006404384550d7a1ac413d835306ae0d9c91a82f48033021c22a80550e12059400c8e1f1cba48ec0b88739005200ac0428e7d0832105c73d80b70882116422b841b0e8a09048d38e851d0201dc0ce85550145021604380192476387c22a817101aa008c01481650e72498403c80851c6a497472386130c2e3a14143831304560674740815f88b6057a115c0550456028a189c44b1cf508ae02a876310c21ddc8ba8118810b01e404380191c3e11540b880df1bea05b40b981650e72487472e91570e9a21cc3ac91891bbe107c040401982ca021c22a80550e120064042925d0c260c3c1158099013e19ec22b85690cf210543f484af06f20e1420d914d0982386c7118e2d1d120ef428d87de84571c24043845500aa1ac438d871d0d760c4c74b8e611c46392c061914d02e201dc0158419082e110422b841b01461a5c74984cd0ebe1a0411588711a8a1fdc2a4847286271c2422a80550d621aec23f840302da05c439c802b01be106420b844108ae106c2668341096e1554051807700e60c4a2aac75f0a3721c43fb851787a212ee3408470896f015472a84b71bf90d060b9808724c2399470283411be6390c954803500ee0f441149277161602346ed4403810e115402a8e1b1bfe468c71680c308a6028c3af87630ece21c443088210fee1f8c42684030cf20de41c28e2107960ef425784bd0ad238a223fc08700aa453470d91a31c5a030c22980a30ebe1d8c3b3887110c220843a587f70fc621342018679070a46fa201c0871c5a114c70d80c30e361c7422b86971c5244fc115430f88b2057a042c01902ca021c22a8055010a026404f867b08ae15a433c87e9095e0de41c2914d0982388470d8e231c2e3a2401b8219148601a2042c1651b3e021c0428e611c4638e4061914d0b0902160b280191b3e076c3848455061e05c4015808508310c4625e8b84861f367c0ed808700aa38b470d8e17215e114c061821925060c3c33c83851c420f2c7508737001e0802187c0871c5a114c8578a2d1c2d076e043845500aa1164980867900560e140b88e211c36388c70b91a3006e0f2c061821900d21d2c438875f088a028a00cc0191d1e076c1878019010e498492e8e970c2e392a187c019061e4534188819b1c190c460b281db003248441878739229a0c443f68e608623076c908816500320c3c8a686bd0d620be418884432446090c03c845502e203540b681730e72453402a80a30ebe1d8c43888610eae1ddc2b6840308fe4ab403f82551ba911fe03c805501461d8c430878f0ebe21c43d487570486021c9308219053a452c32992c314ce08141fd800705aa020c12a8dd08807015470284bb1c610c4623f8e968033076c0b2808724c2006492e860f229a1ce42aa860f08aa05c406f92ab2352015418884031c9a37e425bc077006a48c2201d2ab00aa01e4051875f10e21d2c043926108aa05c406f816d02e6145c3c58617096d0c46307845502e203548a691a9010e498402a831100f2028c3b188610eee0c542018617255e046a201c05510ba394218ac3151c290c4602a8e4d1c1e3a6403b84bd0ed10b5e7318e430c2e39aa00cc1db02ca146c8a68019010a1fa200cc16503b6484428d845502e2035401486b1229a1ce435d85b30e76076c90881650a36453439c845502e200a406a85b32352015420180a30ec621843bb87c503b60594908851b229a100c22a817101aa1af435882f90e7246a400c82d72446090c18844038d761ac426686b90b9e01e474e8e0f1d3247b425e89128623086435886b90b9e015430a914b0b6a2fdc19a840285af398c94c8e05068201e490340198a36453439c845502e200a406a85b32352015400c831105ae398c03b81d923da45a22d9c709016e09042d9451b8d621ae42e780871c5a385c2da80870a36386a516c0550e1202dc12081d704020b4e1e8873683b705940ed815f02ca076c169830f229a1ce46cf8e611c721fa42c2d1671c190b4e0ed816502be076c169914d0fd2059439c86bd0d62367c17c85850506006473187ed9c76459c70747e9810e115435886bb0e7619ea39cc4552312397a00cc37f089601e46cf845502e203548a680550146))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec17942d386320b4c13c925500320dbc6dc42d38032034c38f871d1b5610ec20f8bc10ac6069c22d8476840b021c00c925d1b6a053c72241dd83c207da0b2c1290991021e043809d9c3a00640a78db0810f021c169409b8032053c6dd409580ba010c038408780320c5c04a80870e361c7404e86970a8e367c0cb80750d7a1ac4380809b03ba113c102831505e20c4428a816506b648a47198da10c1a0fec02c80c70d020d0438c875f10ee21c443c87f7104a43442388571079a39ba18ac0192406021c04a871b0e3a1a5c0ee8205029e006435e86b10d0204f417c8daf05aa2e62102c2051cb50a6e3848319053507760ee8e7681371c6c0cb807506b20ddc0ee809b040a053c00c87091b6601641fc91b281371c6c1bb81dd0e3a1a5c04d814f061f00643848db50632185c5fc409d813a006418b409d813a021c00c830f062a3712187c6bd0d621464188840505c1027638d808706ee053c17d809c85af35743298d58813b04f404e42058032053c6db41dd8032456a0b2c68118a1026e38482d724fa2fea04ac09505064afa04ac6bd0d62026c0b28e3b1c9a068c17c80951c1d0596384809b016a02cc3388675014e02b404386bd0d621c6c38e81a3034e0be40ee820506860592102c1a70346169405380ad1b3e00646da8e431c5e3944701834700b2146416a8e5325861f0c10d820483bb021c18781dd02c90d1e01f831a868700fc34d831b8bf601c204dc01901360c5e6e0814f1ce10c560a78e7286271c6c0a78376861f394428c83110032053c6da422d8eca028a04dc087013608b40a78e32845b021c04d8d9f032e01d402c830f08b615942ba8313062a0c640ec831b04860c5c116879f10421d9c1a0c44323fd0c6e06781c523b50c5e0a78e5a862b116c2b484af1b3e065c03a8e431c9e031c18a431388b615a425785650aea01646cf871f0e3a097c21d831700b2065c03a84430636376c6f280c701461d8c43083131bc10c6e22183190182107c0ad8abd048e04ec702431788b615a42578d9f032e01d47218dd91c9e02fc18ac44301461d8c725886106270dfc1e6928c861f01646cf819703ba0c3c18c81d90626110c06780751cca031c051876110e61e043ce822d0486476c8dd81731bf603640b0430f862639420eec71f0e3a097c21d81dd06320c3c6f483138a32053c188c6bd0d621c6c178837705c10c3e20f8abd1782091c28c8e6483bb3764728851903b9026e6cf819700ea00646d98db51b6e0164063844306320764051876110e61e043ce822d0486091c6d580492376032c6d6808f01b205cc0b040878136021c8fa928f25a10b4e00c815e8537185c5d1409d803236cc6d785630775025616a9194810f026c05a8343010e39f474280950c2e4a3c7234095816a0d0c2078519034e3a02043c6b1013602d41a186b90b9e1af40438e3b1d3a47b40d182f90129021e04d81a7013602d41a1809d251e021c728409ba51e026a0eec41f1995076e8ef80828137006404d815f9b76053c736409b8d62057c35c85cf03b64b4435e809b05f20c640ee8e3b1c1e3a748f682d5167d07760ed815f25a21af4358809b05f202740ee86b10d761cea0eec3190e1207745f08b390c2e0b4c72041dd8632077414d82d325a63902169c2d51c1a385418a85b522890a6e05580b10d621ae42e7871f0e3a1c245a08b3f0c2e0fec7208e97166616ac21d84351d4e00fc86041dd80321c246d98daf0b5e37220edc15f0d7a1ac404d82f91c8e38bc70182d50d721ac472585cf07fa2e520afc6bd0d62026c17c815f1c3e385c6ff82d50d621aec2898e23099a0c44714415f8136057c13e86bd0d620be435d83430a2613340b281db1cfa38d473d8e811c1212f428c8b7d1cda2a0c0fd8d270cca42fa0edc6bb0d62144c266831917ca4b040ed8e3b1d1e3a6416a84bd166d076e35d86b1099a4b0428c8e3f1d260b5459b84b502a23a7a0b2c6bd0d620be400c8db31b5e36ec2b181dc82bf1af435882f91c8e39347178e0305aa380c35886bb0a26392c2668e51097a14645be409b8136057c0b292d0813b0c643849253013a3a920b2c13b00321ae435887091b6636ec6e08dc90632185c2e783471b7d057e02f827d01a602e400c815f027636c20afc45b003218640af813b1b89057e04d813b0a3200649768dba813f034405c409d86324b3a04dc019027636d2043c6b90d62392c2e783fd22b1021673885191ce5006600c9173010e02141878018810f00640428455050a0d5c16f87bd0032021422a828506ae0bac92e8165235a183c8b9815e810b006422a8709013602148a681710056106405b91ee810b026c04281650132027400c808708aa1c2470b8e1b013e3864140835306ae09041ac82d1005a0a6c20c409f810a021c70d8e170432026c7118165013e026404e801900aa076c8b090af05a6472a0edc1650132027400c84550e120a2422c835306ae19c41ac82d10cee0c5a04dc01908aa1c2404d81710052470c04d8455010a006404392610806458416b9189230245540ed8617048e378a0edc45502e203540b68173003248540428165013237c43bc803524fd026e04281650132027400c808708aa01543848e171c36086404d90fb05020904121835306ae075c8c7409b8432021c71281650132027400c84550e12183c70c828906a6) (ReplayFast.packedGroup 6 0x205c6cdc8670dd936662c1861e9b131ccc3934d5588fa1482693c281244930de02c87e723a645746ab800f04012fe620a8419070a433a5facbf9032a2fd25fccbf91f2a06747f14bf98336065c0cf8f9897eb06640cb8fb897e747ac3f04be3877e22f403447d380ae12f43e990ed02412f862c3851297b702fc210803b03b52e8e01b83cb077e22f40334b419ee616d47b54b3f807e02420d4c1a901ca05a259cc64f08792cde07581689507435487b81d494cf066c16a811894af037c0d0818102d1290e0fb82c1059d28b6060803b084e020a1f5c04307d601c2489c1b30acd0c5e2c7831691631504393488380ee09b48bb48818a7610d243fc3750e4d0dc61b8872690fb017c0d780b890f700cc1ed842700ce21e693a808090ef1a3c39348758c8e1552439c27d056121c613e868b05690c5602f831490d309bc6ab48618c961c9a119c31904da026c8cb8861002608ca430c319032e058242fc2d106a91e0e0b091510f05217612c85550d820b3a425c1b310951ede27684830f6d215e1bd83bc909f198405c484d870e0eca408c45b1021212e14490dc908f161c2e548458c8a155241fc427010120ee08d8791040d20ce05480a706a5097612e8726906347f4309482b805a0ec2411c78f25d21d2c9438822905307940fb482380d200241de482182361dcc3b5481f897a048240dc49501e920461448672901f48f4406c62d0cb11f8e06183e10fc520261bd83be8f57098c3d5822e900f18e430a47ff85120d4a3fac6470e4d01fe8a9807e8fe74a5411747ed8c4a1e041af43898a7607521c3c389070e1b123f5c04904ba10cc04947e983321e3a3f1c681089211c217bc28906a90bbe17786b705ed08ae030822a83b701cc0ed47df80b2299a28bc0c70a2d1cde02d87368fbb042485c47d9818a369a0adc27102b51f5602d920c8fa711348e447c980e649da3e2c5d121f10c6e02e831a8f87111498647c180e64c723dec26b23c91e9e1f090ee80d30154034406580aa0192033c05500cd01ae02a806a8c3f1c0c30f461d8e06187230dc7030c351476382851c8b3f1b242cf45a18d9216820b0c07502c107fe02c81fe810701cc041422f80ee08ba0b1c07502c5059e03a8166877f016c1df407f80e601fa200c07908010ef602d83bc8787016c1e143c180b60f02101c0590405081e02c820684030164100412180ae048208dc0570235047602b811c823f015c08f411980ae04621ffc07907fd0206039808089371b2c24d44998d961262119c07704651bae36386ea863b1c1c18e45218e0a148228fc7050a3d1e8e382909a864b1c1c19243238e0e0c8a190c70706410c7e383831e8ddf1b1c37744978d96125a2d1c6c90b45166e364859a8b3b1b242ce479f90d220223cec8691061185643c86148f3321e43d1478790f21e1a3c9c86110191dbe430876e8f1f21c4953478b90e2211a3c4c8710fd51e063ea87d28eff1f543e0477b8faa1e9a3bcc7d50f311dde41588288ecf20ac40d47659056201a3b1c82b0fe91d8641587888ebf215c422475990ae20ea3a7c8570fe51d1642b88328e77220c41f47398f92213a38cc7c910451c063e488108d5f1f243ff467b8f921f72316c821109918ae425881e8c53212c407462790e61f62312c8810e31186643f87188c2b21dc38c461390ea1c62307c87d0e31183643d87188b67217c35745af81b6015c8c5458580c249022b6c70524e113be2a084ee855f1ca4157420f80c2083a2b1c7090c4d085e030821684270184109421180c2084210ac06104291556384862a8263017c098451b8e1218a228ac7090c59144e384862480e3017403844b78db6441a23fc0612121115600c8dc8889f00646e2440f8032370a202c0191b7d100e00c8dbc87fb00646db43f9803236d21ddc0191b650d6e00c8dae868f00646d84343803236ea1a0c0191b8d0c5e2c6802e8627030c8ab43118e664282187c7332145057e0d3856881471c8c1bb409d873e10d204dc8710efd02161878e71010a0c3c7364085810a453418781a102b21af435882f30f6a026c92e8171004600a410782870145026e04281590d7a1ac48a6830f05e61ed438d815f06ee06848c4871f0e3a026c21d809c861f057c0428019029e37046dd8079034205b40c081732312453400c8db71b5e47c46d58dad04ce015c0cd8039061e01fc3ac88730ec20d02187c0190486091c9118db485c306b40b6415f82be0184042914d0d7a1ac417082f323710b860af82d380c20bf48dc420580560ed20afc085229a1af435882f90032057c0d0816d030246240ac87b5229a1af410282ce813b0274170409b8136381a14dc0191b7108161b7814f05c2006438f871d1b6637046d782d507f610ec5b840a39c8a185c73b409d87f62dc204dc2d51c65021e05192fd0ebd021604e80851cda026c042c20505a6021c35e86b1061e0c440a7813b05e6021414d8e76810b0a1c03086bd0d620bcc17082150b7e48640424311861e0b4c189430f840a0c64169808724ba006418783111b710c3e00c8db71b821c6c38e8dc90d2e0c3a188c1e1003236fc14380610d621aec108820f0b7e0b8c90c8daf0ac63714266877a85370a6c73842d3810e0b4c1028311003237049698dc885a7006418b8087040a0b4c188c14f06210c560d180b88623018435e86b12372)) (q (ReplayFast.packedGroup 6 0x3f5c07a8195091e046c2578510a0ab017c7d7806120020294029801b204e42ec132829d0486024c047842d20aa01e43c7819503063f5a880c05d1dde00d407880ad00be009404087c102e6090c8808f99202e091c813493d80ba3bbc82d905700c24004013801b0626409c1d983b1127a182424f8876a2a3095c0fb514fa29e451c0a983e1016202b42b388a6927b18bc325893d128224c42c18ea30ddd453e8a383db07c243ec1e280270036453c1d9815320ed453e05884f121d2229a8a5c4310e4d4526442878ea28f43ec02e90d11e154516327808d087d44fe013801b0c960ec287dc3d1079a43ea883c3551df543ee05880ad00ba159478881531de928a62a08a289c63065471850dd804e006c1d9444f816202b402e8565089d249e32586450825222602e807300f22224757842d1de1222e3b484f11115228645089270dea437428383c500ba009c00d90fb1dde0ecc83e50fb878a0174013801b07a20f1c1d98eeca1ef41f477748c5918a230a5f1c017000e2f8a49ec64b0c8e24f2493d0dd124e228405880ad09fa159a86ec8e70a1e2282462c46b118941f61e883db20953c5e5f9808086071b7c1818e90924f0174488908307c63c2a488c3d1079e3c5a453c05d1e220f4483e48a1a1a22282451c47b092d2286450830b20c5228602f805d122222a486884c5114e134426b88a511420fcc1f785ff074a22cc23388a2922343ec184872d0df61b6c35b8e4921f2445487b8911124e134486e50fb80be01741858157020a433287cc6df05fe42f287bc06121a2401a879c29906c92e8e1bd8ba2a1df018402e83cd07c23b5286ec90103f622fa493c8c303f6249a488c911118207ec45350d1816202b42b250c5a0b216d483550c184a20ac285ec06100be0afc17a50bb80ba3bbc10c902683bf1d443f283d103bd42e631086230b891cde39b8200a15f0dec1e483bca13727c426c8a028fb71f6c3f75091885a413e1c284109f33034c1b581d50aea055a7cac1eb041d059e28c81668243065406d8120871b0e34362469984d6081a34ac6950e421a627c4c1871bd53de60cd81209ee703240384ea79b5e1bba752c4f30af91d7e3af88189d472194417859a8f0b1e140bf4e9d8c7e3a72750c5830b353a7e17e91309d3b0e542f5859a9bfb06946fe4e9b8c9e023412f4205803a081274cced11ffe0f2c8004e978a1e180a74acfed2006185c80548538f3a214a749c6db1d231cb437c4e8f8e5a141c37d4e8b9f423fbc16a90229d131b1c27185311cc13a1e30b8ffa9d0b14ec39987f49d0703c424c4e8189f2392273ec6c3059d13d627a8e488b6716cc73dc765092d39e63b285b29cef0fec8474e738a8610ea738cdb30ae139be27f84a49cd71b4c8554e698e4a097a732c6e1099113ae29c84eb1b81398e32d862d247939866cd860c9cbb1b1c72e4e5f8b06167272ed1f31cb717cc3754e5588fa1262729c60f0e8a166a0f8c707065207c2728c70703e11ece3dd87b29c9f07b4437483182ba20c418f4e4d8066019c93a87c09c971d1c24c4e498dba1bea723c3510c1d36e66dc860c9bb7376c24b4e458d8e1ba4432817b905e1854352859c82f305ec0bc8f789c8709fc0f482109c83459408c4e3f81a638f40f085850dc609e4158836b057e0b3c09982f29c7b09e471b4e3b8256120c26441f18c6e08a430991fd063907be0f781f10d8938e603b8263247938de0f082109c6b16d41e04e3181b61da2717c21f201138ae0d280b89c53034c713c1a7017138861ed904e9c3f09dc1288e1d83c608e270dcf6500723e2270ac6391bf1384e2c190aa9c231794707c5a31c1b42a43754e0b865a0d7a704c5830b41381e20f841d1e4d38161968295216d380e342835110d5145628a86470821380620f80808f431ce43d04161832a036c0b04dff84f60ac240dc03d103537f614080b89bf7191c2b14df581d605c23b4c0570ed137ce028802e8577162437186c485670aec05482b28e1f1adc387911c934f09ec1ab497b88b6132a388c50d21ed1c3e6f986df0dba1b3435b8df1021a1c446fa8327065626944bd89a7057a11ec4a889ad0bb21c3a6fac99f065e2ea25cfc991065e2e7a388cdf30616043435b8711065637d45ec8df101e21c5c38a81bb039a052454185d11bfa37dc5f88dfb100937f636e8bde9bf71d146fcc5810b3937de23d84d1093137d6388832b1c151c4635b8df1061637cc0dd81cd02922a0c2e8899f0d6e04346f889ed0d6e37c436f86dd0d9a27dc23d898b057a2834387c7150e221c3c2c0915e9be71b6c35b8df3065637c45074df38db62fda6f8c30b246537be29c87269bdb14e46c44deb81be05a26f4c6b72239379632287269bc3116c33948438f3a210a1dbc7290e4d0eb61d68021076d377e025842d070a0eba6edc7650c31375639587269ba714942b84d998c6636626e8c801105e166c35484969b9304ac6e3c6e50999371637282f29b87120c2544dc18906129a6dfc6e502560bca6dec7610c3136ee3b2886d0dd936e640184989b6f0a041a94db58e621c9a6d9c825104e200443384990d421bb26d2c5311b4936c626f8497072210fa2d6c2a50b5935562938d549b5f49341af4dad839206e405c4dab8c5e1c9a6d3d1f30dd108ee0f1823a9b3301e403b8d989b4b01d40398da3865e05fa6d0c56d1b3f) (q (ReplayFast.packedGroup 6 0xec41da83c5091e019c3b680f8918714f439790ee8cdf06bc1aa466d8cda02dc33748a984f20842453c04b011d1d0603a805b096206643a090ae912718fc2cd488b8d9e160475186ea9043208447e84d911f5208626f84d512190c4e31f90aa829b0c4c0a6882107a2017c02e83cd1d89222629f84aa910f060c04848778a4e11f424b414d829a20860a9882090bf499c94a8e3888db0d9c1aa44659092196a0a6c31307a20532207c78b0cb50be605880ad00be24f20a6c313079a2084189814d078a01748ab83c7088a3c0c23682f9217e1194207885f01ae017402981190e7a1dd403980790006458c75b8f0f085a242a207c05d081e02bc0638ee71f0a21da42fc3c500ba0c4c1e38f0305f242fc0a680f1016202b40ce8889114d119602e83131042053406b8445110e018476c80af015a0b4416a910685f302b402e814d01e2208406b831322ae11141e38f0305f23bec44380af10be2084189915700ba0f1c781814d01ae11144438465015a02940ea888b08da014c39e819d228d11b6030805d1db202bc13282731dce4a2478a446580ba103c23684650182031c4758eb71dce0e24219887685f3017405680a5110e075444580611db2103c029833304e20b540cd82f90e7a11b423280c711d63b9c1c48876911701cc03a8eb703063b2a443c06100ba3b64029836f06d23b9c77d8265018e0b540cd873d0602221a17cc3c500c2017c39290dd227e129c46286b50d860be2444d0dd1b8215a2410c313029a0f1402f805d003600944108ec101ae44041e384451dda224c0ce84bd11123b84445803922a23aba445c05d10420f140a6805f1d82035c8808313088a0f1c7768893033a12f44448ee111521dd48b190dd00ba017c76080d700c23b4405680a5091e03d40b9850103aa0dac27882ef1dd60b54460488980ba017c76080611da2009c00d8265018e1da4445888908360eba449c82100ba0c4c44991009153208402e83132202053402f8ec101ae113c449cef50aea43ea410c3d1062515ee835905f0c2e406a24fc05f02ad113e0ce84bd02350c4e4108eb320fa2084759831307c6416a189c14d00be3acc7d780d7104200d41e283130ed642ea189ceb31042053402f8faf01ae0f1476480c5062615d482c819d088e22a42bd857900ba1014227902706d63c1c393444f80c24004029821904ca4522189c8211d66053402f8faf018a01848008053089e41640ce8447093e409c4498265062645243a5449f9d6620840a6805f1f5e035c1e28ec9018a113c82c819d088e22a402e8405015e02941b58f0721ba127c393868f057122a602f8faf00c2400402982ef207e09c416a88870e79113e759805f1f5e3b242e884cf00c240042a388a1089e24a445488df06660b5417788c291bf409c81f836b11be0d8c92686ee915320847598547089e018445490009d93053402f8eb300ba03c40ab4eb390423acc0a9915302a63b240a68fd71041242e0528027003602441d7817312153f5e82580d7006a0f147eb83130e9a458c85dd0dd091e03da825c05f07c23f02764c82102a63b227c6c295065a0d92759ceb306de0f140578f851e0e3c2e1ed83e320f13c1e05780a5004e006c89f82b70c9e0ec2759ceb302a60f14013801b07623b261f083db20ed3ace1b7805d080a0e2443b81531f310e2605680a50a860e22485c48f01e9224e03090bb2001208602e814d1dde412c02e8f8d078a2084247805d092a437477f482180ba02b401188211d66224c764818302d5224e02e805f1d8603c44108eb3099e035c20280b1014a006c0ca811b0eea460c8a78091011e193c449915f22ca23ec48584ad02ba424478381670e4e3c2c2bb90d6a2cb193c02f84c50e4e0dcc2bb90cca2bf017421883d71dfd224e44a845f1125453e02e805f1d86035c0ca811b0eea458c8c188211d6602c40b980f502c600f477f90911e0e146478580a50fd6017420280b1015a063c39385770ac9208602e805f1d86035c8a78ec9032a20848af514f815a008c0b8504b80ba017c76184af20963c24259914f1e15457e01c817501e9453e05880ad0ad142fe013801b0a72453a825c05d02a63bba7c6c1531e113c161e38f049f0b1a3485f414d829a3e1402e915f1dde3aee1e38eec829b0f6c1e88f851d76412c0a68f8ca2c321ac377487786e221dc82a473f8e7e11ca7c2cf8522bf054c75d515b8452424a8acc7470ddd403e2a489169f0b3aec02e900f09463ae41e88f848e331df438c85569f1f1b0c35b84cc9d7b1b443764ebba2020b3475d83d107c23e3a75dc05d1d7a3aea880d10107a20f8482b515787a20f3402e87c51e25455613591e09c771b9471d515387c240d28a7c53b075d440602e8eef079a3bca877c64d0e4d415605780a5057139562938e54a01f0f1486e4fd780c243bc8074f9987c20f8c83f48a9843222a275ec3cd1d793d7e3a386e894cf1f948e990eb1aae003408d493d8aca13123d7c5830c6616723a9c6bf0d6613222e6c271228117262e686b30b91117e29f8dc0889f0f1402e8027003643ec8a78eef07c241f482b844f1f0a128c1d9444fa29e43ec02e8eef07c2415c83e83db07c6416402f8faf00c2400422f846108da11ac1e2844f114202b4078803501ae24f43a5874d0ea61dcc8f591630f5e299c81f91011ebe41547cc818302e6) (ReplayFast.packedGroup 6 0x4692654ccc119512bb657686430c6a2bfa576ccb10c6e2bb23d1c47d0f4542760c880cb012533e623e909c995333e42978525195133e6655852919f14a4e3508dda9a0f1c0c9494cf59a12138c6394ced8aca322e22d85ce98eb31d460f4c7b85220d7263ac4e31801319e63a8c7b18ce33d263acced18ea322a676cced1a0e136c6354c7589aa138463a4c8b9916134c69b4cf599ea135c63852a18da61b3c5ca4e618d8e398294fc6d325314a6e36986d116954a66297852516d13e6636886d316fd2bd67cc8af4a52f119c2308c82a0bf150408385050959414682f905108423d8a5c3cb870a522daa94ac1590a414a4e3828d5ca523143c869528f8c2a1f341b25217a42e0fc2946c52d0a4a33ea6bfc385082d2c96592863d0c722c6a592cd7f0c822c92945c52f0a4a3312944c5310a4a27f2942c4810a3935362a48b8499a714bc2928cc299933324294852519a533266a6852f19914a0e371858b0d8949ee35f86b524f549f629f808b075610fa6a4cccd0a5235224d5c5eb09c642a42ce49a9935214944d5527b8416173a6d3c6c71b4d49de40a86eca4eb0e4470652738bda257a854d0a90dd149c63678ce0a4d71b8436252678a0a129a92fd25f0a5e14c44e952618a6e256a92fcccd0a6e280a92ed25d19aa14dc504525d8a5e14c44ee5257852242da929ccff0a5232da927c6350c6632b28bac64d22e9493692685250a56278a926ccf90a622782923c65105161a5a706c6331c1a3a82922c6410c2949061cb92379d4239ee73d883490b314d491b45958b2a216291fc5270a5a352a91dc4dd072e125a91bc5270a5a27e291ac5270a66332a918c3991ba1330629385330a5a3302917c5270a5a353a915c7290bfe1bfa914c4df17194896065808ea44714ec2be521f8516194434a521d8bfe486628786fea42b0ee42ef84db0dda21ac3ac85b6a4271604367921ea4234a4434d520f8dc60bd26edc6cb1bb548362fc86f8a41717ec34852098dae1b242ea922ca3cf1b3c8f340978092025a66cccd90c190e361c5838ca407135426f8d2e9f3318cc9014cd98f3a3e6257accd90c8218fc57a4cd99636190c66c52038c6e18d4578424d8f4a0932900c07d0c321d8c21451ffa3fe48044e5852f13c548062988537195547fe299852d0a6a27428fdc049012147e66078537134947d631a8633182947c631a863313a547be3688c30a3db17ec2e451e988b21a5a8f3c5d50dd5465631f888a9acf17e48ca4d3b9ace134469d51e58dc217128f0c3ed008a0fca4f7c4d513dd477e38185830c661d0a8edc2890d2d476609984c4a3af1b6c2e751d18dc2173a080d095094a129c1c28101005d473e05a8354a1ff15c487f86e8a217442c29051cd866a45e2473c14d11cd45163689144a39700a40158241016e10628d5c0b3016a46aa6d8c4df1b621bba8e4c489005d471693d86eca38304ac8a351bf8bda2aa28dec3911c4546e60da80b89b63150c43288011b6146de37084c2a367126c8d7c765106942c68588d54a35b00e40ed51ab848200b420c51a9891600ba8d3c6bf0d66130a8d2c4d51cc1468e2f28684a3431164338519f90ca1baa8cdc61510ca1bba8cbc6dd09f2130a8cac6db0b89319e26c84e318cd1f1624586c48f4f1f143d351939ba221928c8c0c7010d38867108ef2a31f18cc709518d8ca634628c5c39721f94626028843ea2ff13742688c78a2fb0e9c21f51799b5e26ca8bbc1a1017145d615588fca2db18e43124e09872e38228b5c8650dd145a626b8cf098f7137426f84d118f5454e0d081d4a28b13647304883832e220a3a0c4510e81222e2ea888a83bf03140ef4e3b89e238ea3e9c19d0fa5145e224851688bb031422e510181a644027ccc6331f3105f6195817c82cf06640b34e3588a638d241fc0c1107d432e397869a9d67192c34d487b818221ea3eac26f0fa91f2601987c89cdf14e47374e8f80a23aca716c1ad11bd38960d6816a85f313ac17c4e238a864512704c6331c110c361868e8e9c2b174c70a42f783660bda6fbc52d1bed1f0605e87c09c331cac8654e1780ea01e47128e2300ee386492e8e17260238b435c86b122a505b60b7802b0e1205b405a8419035602128b3c709015e017c01380b1083201848f78084a2cb06b447544f58e5613d28afc1051d3d3dce01f8f72a15b09fc85648e98a4a14bc47451578b6a1cda8a9c5b50b9e24ea8a8c4ff0af9453e0f0820e9b3f1b446cf908ea29313b4252514789f6131289fc5d90c8237e2883c279042944061b781d4a1f7078410950dd8c72166a5f1cbe3040542fe36085ca8a2b14542b150bb81861cda82cc6c305e91cde5f18736a097116c0d985648d33076434c4b9f973e0c9c19589a49faf27dc1958bde9f0b149c7c24f9987323822671cf9919c618ec31c8cd899c73e646bf863f19c53e6631886350c66336a7c2c5350a66273a78ac539094d3c3e36a86d11b2117c62f385f09e0f0f447854ec99936194c64f4b3f967e176c2f98a5a967f297c2ee8c988f8b2cfc3e247a7967e1e9c7894b3f87a23e622fac5f1192617cc52c45f18bea17c454f48538c72168c42986848193032459f4eb384a23a8e0f181f682fb14ac0be490d8b1600ba485c52d09be391247ec7310d2d23ae076817091bf115c2b248c58e520c2c37c476d8c8e1634205851281f3)))) (q (q (ReplayFast.packedGroup 6 0x18529f5c5830e8a16728cdc6c70a6e0cbc8cd53e980a24e226e2c2fd1b891efe3df851ea177099485d53e7834205a29f2c0c7097545c60d29170a7c706742599384a15f114485753e1888a12d485753df88960dfc1de40e581ca38929eec36d0e4d207e0ce881ea7b70dec1e4849507354f6680282d520854f5e8ae8206a7ab14bc30a53d38dca245a9e8d0490b6a40fa46ac7070e062352448c5310a5e22422b6c15d0ad9499e2a0810724cd0b6615e82d8a1cb439444952778a5a137c93b53cf80c2400425e90069c97392c37453cd857a0cd416c53cb8c9a1cc41558692925312bc410890509a224a29c9c1ef0481077e22281dea66b19149c94b39811a2ce297fc63326691876319861ca49b216492650998c424bfa750c6331d41299e36f909881f300d407c473d80ae1cf242ec25110b910e602b8a66886f10e43928436a7930f6c01b80669c6301d4718512580864492922c6c924894f1e9ab8df0a78b13ec1f9417b8d9205ea154c2a9054602e29e1c5290c194f0641785a2a77f0a6485b53bd821a4eda9ddc04f075d4ee609882c3059d4ede2808f149b5f36bc3754361865a0a541b053b584fa38a29d9c5310ae148469088690a76302cc05a8670a15b158c85685cea6ab4d543e253af82460bd29d6c2870d254eae35a86b701dd4ea637284c8a74f1b0435982f2a74b170c36253a383660d4a9d0c6e30b954e7e20b8084a73b197c3338240a73706840b84a5b8b56296a9b7d36f18a54afe37292bea73307846205397857e0aea99ec66327221a5a125c2290495300e99e84d509c2300a9cac7050e0e2f929c9c65f0ac5177e2fb85df154d0ac605b82b0a72309dc13e8562a2df02cc8b7538f865a4e361938ac49bff20cc6ff42b181560ac241fc03b107d4e2e7889011043240ea9c4c385005d4e1e08d800d0f1d4e1606b811aa58f1af4963538383f629829c0c46115d54dfe30b822e8cf319e4042537d8716104263dc32d18f54dee779902b043240129bcc47501e6458c3fc532b814e4caa9bbc10502ad4dd624680e3059d37160958c411b8a4dce14282108ceb0a2433a5083a1062cb29b8c4bd1c614dbe5ff833517354db6363919aa6d718dc55453698a86102c21a536795f6498c53953658b6a2e8a9b1c329065a2ea29b0c6e326aa1b129afc33517f54d76321824ea6b7326c2f08a60a5d728dc524833514a548be975922ea10736541148bfe922324448415359879e0f8c77747c58dca1f1207fc0ff005d4d5e16082c3005d4d5616282c7005d408614382109fd3408483a83191fd14d4e66a83fb1a9d45e619a832722f1403e495900f124544ce77b902f0432402267ac191036a05c263ad35526a633d2620c6e5226530a663a8c0b185213746204c7598ea138426f8c04a6ab329469184dd1aed4d4e27084df19194d4682285191fa539ce39a818f0e4d371e0468e72825f04bc6e3534f864e0c8a9a6c53d1ba9038607080e30d894d162a08153094d46e60e091b8992f06941a94b3fa68a3fbc10e8ee09673150c59c4a5d967e297464b85e119414d2e18282f081cf039c26453498da21b3c69f534784fa0ae29a2c21b043e3b429a1c63b1cb94d06235929718b1494e91a9252a1b3006c013805d17f30ed41f74407a1b22fe420390e2a67f49d4256533d9802136c60e533b872e4b7274ec5831d394ce63698b98a66f05141f753358b06186a999c5eb0bda179452e5331a5421ba2695c47d08f634aa997c5fb265d3366319853319b14cbe27983eca65b1c0c68e4fbd87323ef2956d2ad0c253a0e4008e82a46f356437bc6db0ded179e1cb85e7246d1bde39585090ded4cae05585689f7b0e5c63146f59f5a1bd47de53298a82129a993c4df1a254c961968b20a64718dc590532189b233ba8a2c6c722894c7e26789b299a314a4668531d8dc21b14486c58912194c6e26a8d38a63317b454b5317874612aa98ac05107624c4e01681f6a2c345842ce53118c664bd2735c6330b0617b4735530f8bda2a2a525c5ed1495368626c8da0a61b13b46e0530b8bda288a983c7990f994c0e244858924d54c0624482baa2c31d148b052fd8b0639aa978d2f10ddd217e131885e952717542f68a92a5f317b497a4cd98d921c0c66c52f78c8218cc57f52f58dd24bc64328e5f905e397a62dc399072e316a977c8370ef242222a9c22d0c56154a869c2ff0bfa434a917d22f1a112a36534852915190abe28782aea5db1e7470a52a7a54e35d2975c52d0a4a33fa96fc54325bd483639486df05fe4832973c6dd09f20aba972c04d03b94b8614c92e0a5c713e437e52e18bd21a12592cb250c6218dc3198b1ca5bf192c1db461d8b06187296ec70321ca3a823e8c7d106b9356e38287031ab54b6e0fd85b8a5b30e9482f52d788ae15823afc75f0c354b56016848ca5a70e1c1d8524189ba49028efc6c923bd4b461cc8877235f46bc2d152cf850e3e523e8c3510fa136863688da0a59b116c2b052cb85322b1a964c3f709120e3a963c30724654b0e22b8414a5830a4c34252bf89121b12959c46125654af62358d96a5770fdc1c88434a573118464f52b7a2c61f8295ac461190d4ace2358ce8a55f0bfc89852ada21a147a955c04b03214aa618286fca54f194c6b752a583c2172a87ec45708253d7e3688f5f21f94a8e143820ea34b0c046df4cc18da2) (q (ReplayFast.packedGroup 6 0x4dfa4bdc5a512f651ee71e8f1c92f716942da897b1e6510e621c83bc82b7056c79454798d5e11baa3bc0c5081d056e0ad81a31e31398e0338009077d215e1e3885682b711147318f1d053a06840d381a51d523c6c7978f25018a12f40ad547590be3c92a39c77d250e0f022abc4b1215e155c31587e4a30b12f41e0514f80223c7c1e185a51c85398e0598be39d3e453a52dc2d1041d0b4e168806300b6111406282d30e96471c8bd918528e6296c78c8be31e3a0b7c7218f251cc63c7a5f1c3d5043a16ac5f14a5b80c60b4c3a5917b28e60f542e882e302863c741f9821d14b50b4e1e880c5282a01ac790821d05a63c72a39c4451d5216941e883c1027a3c64a38c4b502a63cb2731c19b22810df6221837d080120ee2d2827f1e3e01dc13c8f21050e3ccc02b8261018e11243408e628027066c02b82d5001e355c90392050026081a007c00d001e20eaa37c28528db1fc478e546b818e38c2a10c68123210bde1b382f6a7cb12bc25e8dcca70f466479151b18ff61fdc8da9386813f017404f4e39896238e28a0c07704da355a860c4451e5137ce1c38df29c7304fc7964e2d86ce3c8a6e6c1311e3121261b78f228e730314034446587a20f3439c8ea8802f1fc478e81e1018e1e2c3fb884923a618b4229805b07a211d400b85a51c8638dc78f82851c723c940cd8f1904260b8c791401787a2114c3e193090782005c795854f08ca3cba3d0c26f045e1e8432b4dcb84ee43026c6c4572841217e16f8f228fe3187c20747399e5a0554791461f818e09cc10c83d11b1907268a08f18832f187c792819703363c6c78c80e5039238b230fc1931b9e4f741a94465888a1194424878b23a61fdc1df93e506f6106ca088f2688cb115c030819304d21a0406384450cae182c23283bf23a61fec23a856b1c5a3c6c0cb81951e4a3c6414282eb01720734337446586f2438a1c1c13d1e45005e00882690d02031c222805b25d2021c357873908ea005c32c42459c863c7a00bc52f06fe0dec1c180170022031c222805b1b96373431a84290fe21d3c39d860f0c3e09148d8832710bd0806100821f081f3aa414ec14f1e4508062d383cf04d21a042228201077e1f9c316865a84031a0413485a7088a11941bd8f27002e00243408269018e103c14e82430b4e0f3c8e3920500d208047548f1d008a0772207c5a704d21a04222840f0f513c0e1e383d11e0551a6320863f15f5394619482bd1ca1519e61d84df1841519626f8b0e972b312c5fb83351729518e5c98c49066a2fc2a30cadd15720cd4562545f93662e4aa00c581280151765968b1909be2c12a2dc0510769393605e8e4ca7f710749fd5459818a0f8423a913900cd515e92c8470a8ab1da421c9453802a0ef2899cb3f226551465bd8bd9066a30aaa27cbdf170a0cd4618498f981a0cbc193898e92cf0cb419789669e0b0f3c1e88f04a89b0114038544b8a1a13f42af5449885650427b7c3fb00fa3dba935c48324d5511e23d84d5093151164d99109212537be3978deea88713fc78a445f89e2043422f475f87f618d43af851ca883192c905543f8c9e42d2a1ec6b70d821712702c63d1c093c2e2e883d51e154a3e298832b0e0e4a3a85fc6b7217d3b7676686171db90ede32683b6a8771c0c31a85370c292f3e2f586d1287126465e789950a5a26425e7c5310a6a2f3aa1cd0a91d41352e298852d13c930ce50085311a9d26a64d485310a5630ca668d28b19a2352a944d289140a14ac6a55437866214c430a54358afa1c94348543387323a828d1c639234550c60e88510823b035c08e4e118c72384241ec1ed107922f645e93dea85f45ec3eb4f1781824f7c20f8f16a85b066c9c2542b8b02394aa14c0c527914b7631992dc9b5f1b4c6d7482190422452752c55b1d49509e7fd8690a7b700f49ed54258c92161c2b152db8dae4b6aa11c3350e0e0c9c85b542187161062125c329049520ae6e8916a83d71b142e781eb2841007e00f882aa8430a14173820ea76b1c1c6d35355a6aa00ba7fdc45b27690b660fd82d89d870154761426384de09ac1318ffa9d87015c02d8ec2a24f1b9489347db8a0212b21cec37d08021f6c1ce541f8cf20e14042541d809e1292a0dc6d31cb54cd62c39334a83315042555149890645228abc65f17c1363622991569af302f40344aa38dae07ec9e64a998a7e12b2423c395112519c636585350c29176e33888470ce5174e2ed8d8d153e2aac2e98aa48bb735e45518a9d0bb62a62551c5d50bca2a8a6bcc5e10bda17cc6bc4d8d9b1a360c2ee8d7a9b1b17642f48d8ca82f17bc6c15415843e01aaa09c2890ce1036e06d811a83df07bc11c541188ae413aa07c6e70c1150361bf844b077d502e0198066a80f0074a035409857a0c7a79dc07700ea3ceaa03c02b076119ee33d875ca80b19249a64d6383d209fc1074d0b9ac6342c26f8d7aa807077461bc2bf05f6013416747df986e0efc00880170fbd132e13e865d099550062ea85baa7ff0a1c10a4dd38a92374a9fec7471d794fee2218470a5c71b7497153f9a6ae4fe401751518a721cbc8a853f981f60b3a90cc30b0e5248629ccc2fd057e4e646e24e458bca18e43648e450d3e1a743a153f7821a141425453f5822644c29f9c4570821131e36186b7098d47a68f486610a254fc624584c8a7df0bec89853ed8656) (ReplayFast.packedGroup 6 0x49b40f082e508820b74a3b8df31e4e2e8c7944037839217440ff85c903fe07242e88f29287a0a7475483d5001e373c93681e10dc637cc7938013006e4a1c3aa873883ff0a7475481ff042f048478e41ff83923ccc14e8ea904e651dc794845307aa1cda0e4c29d1d52056c13e80b928ee0f8c22c8f291e564c24943875503fe38f40e48f1c83ff0a7475484591e563ca498492870eaa116c79783e328ee072478e85c300ce0a74754800f1b9e001401b8f2724da07846f982d105d21f4a0e4c29d0b823aa20cbc2871c6d059e3c587a8813f116404f4013888a0f1c40440079e523c74132805b28ee1104055800f02b61fc4799845908b63cac797807906fe119400987df247a1e3c6ab85ab22ba1d2c8e98f31077a4f9425882d11e5a001c1f58ea88027067478c829d1c723aa400993de8243441c79182d105c60b7c78c82451e4903ae78c819b0391028679683d3233243ec79282e31e3212d40cd9454801f3ca4222821728ee3ca414e84651d52003c009d2870eaa01aa007cf2901d63c74232802300263ccc0078f2f1ff63c8410b829d1d5242ec2d58f310b4a0e0c78c80a100ae04840b3947703fe208c0cd8f2510221a1c0ad845b017200ac9ef83bd1e560dec2088f270856065a10bc0131e6603ac78e800f1e5e008c14e8ffb1d520864790401382ce003c7978023042e3c8409083831e3203ac78e947701423ca42da80131e4a38a41b580d308ca115c15882b91c6a3cac33b87e70c5a094493d8656842f3ca4075946c82cf04840758f1d1e520e0c78c80a128ee059c79985b500263c9413d946f1e41059e09080eb1e3a0e0c78c80a101aa0a241418f251e3e066c16a834482433ca41c18f1928e23c8a075c0eb001e3cbc13f8f1f00ee028413c8f21018e0e0c78c82851e4a066c05b80d502b608f43b440eb81d63ca41c18f1901aa00a414e8ea907a252142d283c10fca43ac10782d11ef251d2075c40f07063c6425794770142035401480eb0456066c792802902cd03b622b90d681d73ca41e8800f1e5e00ac0ad807900063cac033845708221d542b0841b0d5e15ac237400f8052003c78e8277050a296c0078f1d04ee0a141c18f19033a3ca425e81211e3603b407580a101aa00a46e7881f0efa4a1ca3b920700ee01e40088f1f1e560f0c2d2924b042e188c17686c484ef3c9479480d507063c6413b881f0efa4a1c8da800f1e3a067425e8057014251dc9039141229d09de0078f1d05a20e0c78c819d0052084c41d820e801f0e0c78c800f05aa09dc792400f9e520bdc79985b507063c640ce84bd01420354a3b800f240d09de3158f211e520bdc79985b504ee056c168846d1e4509de79483831e32035413b827b1e3e3c9416a947f103d0bde1c18f19033a3ca425e80a101aa51dc17b462b87063c640ce8f29097a028406a80c70c563ccc17bc76903ff00a403b80791e3e3cac31092fa824307fc42f8f3302423c741c18f19032a01d479480a101aa51dc2228f2326e21cf479782d105aa0bdc79241ff87063c640908f1d03fe0b5479282d11e4222a40ad835683ff3c8406390c103fd22a6063885f1e66048478e83831e323ca41448f2505aa11140ff485f82423c74794917110be048478e83831e3209ec79282d528ee22a242fd4771e52048478e885f22e31fc4790485f87063c640908f1d11523c8c16a8f2510be1e6a454d1851e51217e794845307063c640ca80750142035416894770e790486014812110be031c4548f2090bf0564090885f005245c40ff485f9e520e0c011802902b6110422984511e663cbc143821701720b1c077848b265504860148121050a059e42f820e824351dc2d28f2502423cc42de85bf02ce3ca4799918588a607fe1c18f1900ea065406a80a10e79059e7948f3308a60e0c78c819500ea015c05080d5005600a40ad82d1274a3c84063820f1ac64a0497480b71e3e460c94383190a2a1064795837f02ce0f0c11e8f2e82433ca4222838302b217440ff828728ee3c640ca80751e52015c05080d502b608b48759185103e048479784af2907116c2b441ffa75650f42e286bf01dd01a623b8f1c800f01a400381fea8ff1e4434c53a584f246160148a5aa2e30b44109462b8fe23ca22acc62b0ab11f1622b8f2a8b83087403540e98b6a3ca2050c261005245c410794831e663ca4a3f9171014203540ad8dcf05a20b1ca4385a50b7e170433493a51e621f140748f190ad23cbc40f877d250e0f3c8c25487a2e20984a42c0290421520e8b882610052083c13a8f2510be45c23e9c7d31e3151fe8b882610052090478f826d270e3c929d2c5c1274945c678e82651e4209c4792826122e14a0e0f08f1ca4f7185c78f42c5858a49ec94142458336015ca3b947f29061d2c8e3917b0ee6046400a8f29088a1f0c8a085a50489520ea3b948180ce0f44794547f8336002400281190efa38f494385a50f863ca2a3ecf25033604f478c547b88a616d41df409f84fa027a3cdc15b08d908c61e884530462067c0ce8f251e3209ec716947b0b4a1e6aa3dc27b07a2114ca3d879b81a651dc15c813f0cee3cb4258856f0f360f02a3dc5b51e3a0bac883423188a609bc03b947d046216d4a3d423180ee09bc229805b28ee4ba4943878f0e960f44118547d80b651dc97492870f1e1d2c1e885a5046308c43e1537f84de))) (q (ReplayFast.packedGroup 6 0x35a42c185eb072a211c41688350e761d8c30d84290ca201f434b8b190556466c62144bf8a7e14e450489dd142228342c1868f0a72140c50a853f13ba28041fd8a090a461c8c39284ed13ee12042a4875f08ce194425f8a132416283a281c53f13ba14e450485030d1f11844e446878e5e11da32dc4fb0991195e9a09297198d01a635880688c5b06142f590a8897f13643688481211e152440b88670f3e1ba42d384be8c57137c6d3461f805200740fb45cd8e0e0cac73045c38c961cbc85045c18c8a455c85c933488ef1c246f2446d8be6396c14c926488cb143c36f86fc88bb1cc432682ab0d3510ae331884e881f0e6444943e3875622221eac6a521550f0e15f82fd1b7d0e0e6a783718d9e35643698b8b0da234b449186cd06cf04ac27b82f704160d9c24484c886cf0bf41a2804d0086055a1a2c02f01f63a7a17bc2bf05fa3102176d047203a0c647ee42e98fa21a12172c53513790b8e22b8e2685bf1c841bb42dd835a4b5a169c1ad02e10ac635a86c305e50a9e8108562853b0aac1bb427f9e060f6c784427989e2370213bc3310c864802126c3310c8601f429b824c848b0e9454c423d8ede03d2118c6090b91085e2fd93ca840317b454241c989aa07220f4c3910b45072623d83990a66125a0c2c5eb0b45056e196924482434c646b440ed8c9e371a075c6c10d660bc2074c447033e1e3a01bc2891c55005e0668049012649442a192551b6a0ad2007c66d0ce611642aa4007881200163238be08007001c0698f210006099c79282650009000e8608002800b4e1c78e4003800600141b48f22800b000c00380a902b60d4a001c3831e32001c05d829d1d520154792819b00063c8400b8f1d05aa0012001c003053a3aa401b82192506003a01bc00701760a7475483831e323c940cd80170b9a3c7200bc00303c2001c054820e801f001c054829d1d5208641078f1c80073c9400b8f1d006e000c793800f00ee3c7c0f480791e56001c05293e8814315d40764003806e003400182d107063c640cd800701760a7475483db1c82019a01bc3831e32066c00380bb01520a7475480551aae474c01b8f271c6e3ca42d28012806f001c052800f1b9e3c8c16e82e503c237ca00bc2d107063c64792819b000e02ec14e8ea900aa173410c8f21000b005c3c7873d0e960014a404017800e0e0c78c80bb053a3aa403b800d1e3e046474790eb1e4e1d449e440079e5200dc00b8f1d04ca0a747548219018e056c30f800707a2111479987370b4a16ac79880a11e3e0a0c05c805f1e3203ac44280e881d7066c0908f248143005c78e829d1d5200dc10c8265088a031c1e887370b563cc42d2861f1e66001c0508f25051203ac090887d1e310486007815b1b9e06540ce8f1b1e5e204434486870e4e06140b540eb802e3c7403b8445053a3aa41e8803704ca086406380e980aa4672050c0171e3a01dc222829d1d520f4401b82650432031c02a919d0336072200bc037053a3aa40748261050e3ccc22486811e52005c05085a50cb5028614e8ea9006e031c0748261050e3ccc13f8f1f1e52112403b8f2302a60282074c06102b603a405c8e371e623ca42d2829d1d520f8c01b80c704023ccc22c8f2b26124a1c3aa941481d300dc14e8ea91e52111471b85a50b7e3ccc1348681002e196a01bc0371e4101a63278d88806f048479480e9053a3aa40ad947707a2111410b8f2b2612474c3fd80371e3e367423b8f1d00d208f433b84711d1e381a034c05f1e320a74754806908ba09c40754069833603aa01bcf2901d200dc0348f1d046207261c18f1880d304840ad8476806f085c7958f290242056c03480e9053a3aa498487e123c600dc79881d904d611740e48f231e6651f49bf827b2539085e7948445053a3aa41e89477024203a401b8f3100aa003c0ad84771e3a085c424823d1e3e0ae40e48f2304f63ccc792947d2282474c90283c10faa12bc16882d51b9908f60ad90551b3908c6222829d1d5251dc02a8f2306ce3c94a3e82d52282481434c42178242056c794821704570aac1538025003607da10bc0371e621a2c799868d0d1e373c393829d1d52372c78f82311e5e1114a3b80e928922e8c79341219e5203a401b8f31053a3aa405b8441024208ac42481c905723ccc33b82171e3a38f42fd823d1e56115c79782311b963c7a11ec29d1d520f44a3b815b2612474c3fd847527f611c42b58f2708360eb42a081d4842f090c220829d1d52094478f823103b2085a115c849056107fea01926c824300dc05b8f311b9e07fc15a82b10d1a04820ffc259006e02dc7988dcf03fd085e3d08f2f0c2e1f120ffc7270d1e0ae4090c3711e4503ae1b58f2481d300dc798812103923ccc07580e91e3907263459346824303ac78e80371e62048434581c8824303ac78e80371e62048443881c981d23cca090cf2901d63c7412185a50b6a11144bd8f330242094478f41219e5e51dc14e8ea900aa01dc13581d91c5a3c940cf866d247a182c3f940eb8b4a048201bc29d1d5200dc2d280eb042d048614e81211d5103ae01b85ab1e5100de14e8ea9006e018478e821d115e00dc07586e300c2174485f805f05ea3ca414e82d31d5103ae791803701d602bc3cd40eb853a3aa40308f1d043a017ca3b8f2504e203aa01bc29d1d52003c0ad8dcf006e087478e8f2308ee) (q (ReplayFast.packedGroup 6 0x3e924edc54703c2083c13080b7016644ec9368307059e4fe40e186c3166e0de41c78bf5082a106c22389db1f4e3ea47d2856f0aad276e2a38bf5077e15bc7cb8fc91f8201d44ed4f9b892a0c645ec43bf818e0efc7e18fc91f361d047df4fab80ba010c0f08be31f563eee84a93f69f570174021813b03ba16fc6b194250b7a16945f18fbb029e15ac0f0820f016e49b40ee83c5059e4fe436186bd06f20e3c20a90cf0a7609742bb8fab1f960efe063844922b21fec8e983bf1f5d3eee02e804303c204ec1078fc5016e02cc93685bf0bfa01bc18d83eb1f753f16781848923513eee2b08fc51f5645747e54fa39f463edc8ae8fbaa2e3419c340902a87170e2c9cb50cf8c9e433a4edc05b2181272e4e589db139a3e146604a8589aa137c54248d7829e461a08cc4710ff646d402b8119010e428446b4be387d22f8a528d027096a3e8208fc45328e6047a510caab14420a545284be3828a2f8c8b84e01807205d47005171828a3a7c0a290fb029e50f4167515d8d0234125f1c28717c54566224868108e9455e0a79064a2ab051474f42b781a60dac15b514f834e15f28a0c7450b3d35ce2188e8c9a8714bc9304d1f8e0e2ffa682cd051ae6350c2688d1e845f0764135822ea25b19242c782370ac52fce363922c945b215c5f98a2c8fd301d43f4512583562cda66bcc5f195e0e5c66b4f279e4e267a88bc0a3039a00da883c54918f9435e02283b4a1831124a10407f807202fc12380d902ea01fa85fcb37059d28d6898834e945f43b406d4a2b945e28d426f8a2a819b1cbc29d869b087603344534fb5896212cc7da48a78876229c21a4b1fa17e33743218b1ea17f190431f8af8a177116482750b98a0a0912857c6c90c721d8a3d9cf290f662a8a854c6c925b9140e3838502909318e442450a1866a44d479450598cbe510282ac4df1ca9407606780949fbb1b3c2f086ea9ef3282426f89ec9e7749cc5064f018bd6456478049cf937a11844e7492388b2104246dc8db1196241c44e8923066a154a799c35304f6476a798c63b0c72337a797c22726691efe6288b532836294a2a9c53502ba11f43df9408889b01d428c844d0aa53c9e79389b69e5b14c43f64f2b9b2e2abc14c8c529e530cd4a044f27866a262a792d0230d024122791ca6b0c7229ba790cd930c66361278fc6230d8909b6138826d1fd93c7635b84c89e371adc35e86c327251e46a04831d01b61e448aa4f198da62e12430c53f10c13c263688d2c821703f4085802e910b18fc44244a18a821282781c6e10cb53c06296923a849718dc1254ea98d9e5002717c64523d1368e2988da2931b0864717437d883a0df2409c50513191196396881280d314ec0344305860a119242bc44510ad3a3e12a91169cf314fc98b48818c962202720c709280938e605e940a9af300cc6bc4e35896242ba25fc18b097d38b632291569c5701cc79d4e278e121ac435c85cb0cd9381e45089469c0701748924cc18d9633022d9c6cb0b65179e31985e69bcb14b49204dcf8da248526e6c1072689371e31f92d0820315040804dbf8c8a4cf26dec0cb1d19221e065888681b7065406d401784ae005a6dcc2830c4208ea6cfc6b520b109fe13f83cd1e0509fe13f83d707c23bfa13fc27f20ed36763979222905714bc1cc84df105509e608682789883464c37748b18c9a22c236cc507225916ee2f786d9077216040fd85ba9587184c8fe940894b71b5c16c49ab8d9e17543208da6902b205475e498d82160ea4254497b8d9636e24b2c3a10949258e295815d255922a670186ea910b14cc91848138db6204a42fc58125b5216e198863d0c1920c615e8830909f0cbc9df4849865e18322dbc5810bae16da423c5fd25210a76398829c908b357c0ae8a12907b36446cb86531b2920ee17e93f90f4b0424898424f866201f429b87a5049d208e36486cb18d909062c3858b0481207ea13869a901311ec73c8df68cf70574a04439b8736202433d8b0514460c2c40f88230bfa2baa411cb230cee133c724872d05664e6455c81fb21f63fba40fc4d11615202658288090cf5205e38382bd10b520262688b0b1012204614c8a229013444c56e467b8ad651721cdc4dd160900ee01d839b0cf602023f9c30509fa39223f8c4d925e91f7e26c8ebc8fab329464684d918f91f4e18b88448fa31cc423b47c588f61b4472547a98c664cea3d0c5bf27fd1e7e3cf8965064e258a3cfc32d065226323cdc331065e2b423c5c33106562b0a3bec41f1e011da6027884c8ec71c1c9f6475f866a303239ec04d0092064239cc60d0d4a166a071c0e323911cde16c883d25b51bf631f86351b01140e1958dbd02f912fe0658047808e0242250c4a10a7e12fc2838cea897f128425f85070a0a329225fc4a10a7211842838d768943128429f8ce50a7235c428292b88943128429c853f26a612fc66584cf0a0a13c46328cbf0da2140c374886d0eee374a281c5eb19bd12fe29c853f26a60fec28292b4894314e429f84bf0942140c31a84cf0dfa32342768d390da214e46b492f9152d1bf625f84a1099e141464384f11b3e31f2347ca610bda3252281c50518c91286683853f0a06128430dc63319bd128629c853f19aa12842918cdf0b0617ac4d584cf0da62dc49b6832f27de306a281cd07099e118431a85390a461c8c39284631aea) (ReplayFast.packedGroup 6 0x127c2a380f11ce1256623d852d09be3af443288010932228c01e84af0ad602b4052805f12b62564a14874d22c607540b9887b01e6035c06c8f3503063e4a4adc2c324ed256602f805d1d8212f47774953a7b23ec2488c1131cfa506242ec535288d18b687c862d11cd195e36d86fa8c5b02bc31685ff014a0ae447180ad00c2017c1aa8943119622d414c8e8a8c5b239c05680a500be017428793771505178e39786968bb714e42be45d78c66397a250c06100ba4e2a206c52b0ec50e761ce8d54861b135445142ed93363eda16fc04f25550b0e36886d3118107be194832b12e9028e05191150d86043418381ef178212aa0f7c0a30502445436186b70d821af47df87250a7e07dc01081ef09410a8e15182c31af617bc64c42c38bc6176464942a394be2a7c2eb8aa483df07bc2088459016e08e42b140a3a22a1b0c16183070502141431686b7061a1b0435e8bc705464f2c23980a31c3e070c9f3836b05d9028e18391150d861af435b86c1061a0a04282810d178e0a8c9e59131179643ec1618fbf03ea00bc73c84f1099e4edc31681cd03864074899840d01460b7c1bc839127d2144c2ed440d8d8600bc73c91fb203a1b0432b86490a26158c2068dfc8caf4f2c361802f1cf22ebc73483790722176e239865719c6157c42e8a7085470734151810d060e44c488a86c30d7a1adc360830d050214145e382c31f7e07d401784f1099e4edc04a85db03760d5a42ec85d152229642308a6a90bb1c1c8738953065624444ad89cf0a92256232bccc92512497c546929f2621176e5e590fb0d8639e436086b7053a11cc2ed866d016a1164324885d071e155405191331bea0e44747819114e24cc432b88650e264f0492f4a719556297c2318a708caf4d2454b90ff0cae4acc88342a3a22a1b0c08682c31f7e07d40178e79060e02a4151828905062ed416f825f06f2070c7464bcb8d821adc35e86c30b964b3ca1e4bc78c12181414e81cd1f8607aa444c6090b950a0608683070502127e02e849e8503043488a86c30952129c29f830722320b0c0b7862d0d6e0c348988fbf1f764fa44448280978301445214bb5816e09f488b41ef8a26155414181ee85031c8c39280510d8207dc2398609176a144c42e8555222e028c14091f6976b2ed41bb8e1f05d9254e38385a321ce1d14195886b12a62714a0d897c976b2ebc1b58dbd04bd2ebe1408f1a9113014444481f6975b02dc1ab48899b7a2ed2316c1d1222a1b0c086862d0956148c25484f1099e22249fb8beb0d6e0c345e38bc1175a2f245d74bc1821a12ac29184a909e2133c4448461177e2f045e4c5491029233e7838f051e1918b65f58307021a445435b830d05861af43618fbf00a2233c1d08e790c5a2f1e5dc846117952ed6155864d08ba45d412f939d0c0918b6183810d1f7e44c488a86c30d7a1adc1618051119e0e1473c83a1072218b451d8b3117622eac2f686d31c2238348ca8bb7176a38b45d9462d97d60c1c0868fbf2262445436186bd0d6e0b0c02888cf070a39e41c884e31f921b4c3168461178518b63768865105e17ac3168e111c1a167c31f8bc9178e16047168bc49f93118459948cf805e05340178e0300be233c28281569f87199401b4fc195620cc44bc4fbb90264fe41d08fba9f7f0b0488a4fab8b0217bc8a046d98dbe1b62727c54109590b6619a82d91c9e3f727d4c41f0f81010602080709f4f185c814477b8182031c7ab45f58a22319c83245f18ef6092a239c473266617d464885f7153911ce2398ca1282e2aaa239c5f10bea17a452f4439a0f60f1c83f4083810611ca006d01d028a0032008d455002210e27a1c07300f23d0a7d1d09f1bd53e0ea39811a97c72f8c7c183ec9f372ab4595829118a13e0e0a5800c9efb114c1e04f258dca13243a986bb0d860462006c00d1f513c661488299165139ce36486cb1a2138c63688f18966f110c20f846f010749640414a518c9a432a470c4ff07d714e42564379a12a12aa18dc37b1f45046695f9354801b053c0218fa7059e1b0c0f081dd0b7e16f41bc811717c60f1402e806f108e0fac18d8e9f1ac649b4107913b284a02cc05b82611e064fdc9ab838f1f56097c00681d10386159c59b80c917ea106c52888e1023238c48b88d449c6334143409013204a3df47cd8fd094a3294425a8d05096640dc340908494a3015c71884bd1fce421c528903a9c633f94840903514a301d4860499b933612f4259906c933741bc25a9072801b098405988e10d7a39cc59b80c90232106c00648e19f06410c81e8f25207e12d424a8cf28233417481890671fbe111406384b51c6100360cd811700ae1124a278a510d02031c860899b00ea003408c88e09ce707147394fab8c9e1052528ca5120553e9e0f08fa686f305141bc8fa99d3e43ea7d1c05b08a647521bccfa303c20de40a581551f4f0b3c74f92a328793e963718f969f470de45f183ec9f2f0afc95849db826a3a7a1bcc37922aa43ea1bcd15506f1235e2588fae8fe31b443f84557865e477a1dfc38b10750de60a2805d008607845f1820f1f7604ec7e28261016607742df8d63284a44ec93685bd0bfa01bc18d85a507d60f147d589db11ae01bc1f583c5008601749ab82c906f20efc0e28fa31f6215bca28944f09aa35da1dfc1d5166e15ac2a38bf5088e0efc7d38fa90aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c1cc836d0d3e1a8473d90dc86eb376c3508e6086e714cc1cc882b0d3e1a8473d889286db22148b5431f811a2ce40c883f72529023e453808f0042438a18ec6410c662b9a18bc58721590b9629382e485d3053463f8c0715c62d6c29383351c09087610e87ae85b7205c2cb887685870c9c15e83350da64f34660879105b50ad63698bf2843f0c9c432886f0f761e0418f831d06ba0574113828b1d36270210ec5f1106d05e601492d482d318ec31f8c90829b1c14643410f98e23ef464940ff870a0ec2058c01b062d02be14c82e8815b1c1485940a587461d22030c4bd1459017e00d810f01fd0176397869080a71df4758401b8036225c45080532226403a00dc01b1169009e82b90050b6a419a012c63f05f1008e3618f1c8037239c01184fb112e245c8078023128e133c00d8523112e20544954023912e014c183888f0046208402f90d1228d008e44b80b1015a008c4468567201e1282011c053060e127c078888f112e24ac0118905004a24546fb8801104a374c48f402580a60c1c4478023120a231c24f80f100be006c29188971256451c2a38571104a200424c84791e0624e40fd88e28047014c183849f01e2017c447801b0a46225c4958023228e151c2b8882710ce26cc6d988be80470b0c029806100be01749bd9057200a3bcc7d8836b043a410c87f82d5097a230200dc89b111e225c05680611132236c41088ed0036087c10e802322020532011c06100ba2cfc802814910fd006e02e806100a6006c1b983752266017c1b682ef11b6225c05680b10ace2264476873110420f1430085a5004600944658e8b26f608640a48f9f1ef6400406b819d279e11447c1402580ba0184029801b06e60dd4899805f06da0bbc46d8897015a02c42b387211132208449584a107ca10d444e83f70a6215c441288270f72219c0128915211e247a012c2c30dd1008e4958891201e23bc703401b80a60c1c44b88db113223b4410892b22ce009c00d80250e4e18bc05281f704860974877864f0c92104c44883b521b2052446a80ad0162225c2b0802302d224ac1e28061015e11a40bc8f5704323d220bcc1791c9a4db42338940815f41447268f62814b02bc052887f04b2052444a82b491df0b0c87f48ed91b6225c47680b1015a01740a98567201e3bd243fc05322ce006c43f8259148523b644b88db1042017402983071de52086494882091b7017c46d9146911b014c030805f0602367c44648e380c2401246dc89721a1104e05880270c92193c20944a180a612841b7906291a303c49f748b38c92158a457c64b1b6922ae1958e44914b148c3b1489b860e014a44cc1c300a5179e23d85e6912f074402948958c964362352c7230d2d18b622283bc88d322542a488968677192439340538c5a0bf402988e685f31c149e140538c5a0c2c029894681f3266c7dc4053803600940fb862d059a014c46588e30da603e417c88ff114a17b43758865105e1ebc481833b12020b64468433b80c2256217cc64d22ce02b4052850521720be46f7889b125607541c891190d6a1afc807833b121e334c26c88148677018419d85d10baa17b42e588ae86771b4c3758865105e168c31f88f681f3232c369862d059a02bc05282b91132141485c82f911360e4407c88b311e224c42f6863f1c1d03e61c886d311c6009c00d86a51c2223b4487891b11561c1429485f328360a6472e886b06760cbc3cb846901f2089244dd05f11c2433244cc053120d1a9631c863b11d90e2631c86250d4a1682029c8db1196014c4a3862d00be01743698153038a24ac29684df24ee1bb42a38865228e20041f783911146245a0a6c1531fed014e465814d00a6227402e8389099e238c369832f06ca1f3c4338a590dd50e26471832f0da64712029c053116a238c14c894281330264033433b80be3e047bb84b51efd053646d894680a7236c4a388cb12b60534247916700a6137c49585c311f5014e02986d3015a029402e833b0ba217ec49788ef07de0e44a1c893703aa0e2434340538da619dc471889d065e014a19dc05d07e505364ad88cb113a23cc33b86d71132226c029c8e3029a014c267850b136624ac432886f24ee1e1c3c0835f06ca369419e833b088e464244dc48f22ce02b4052889b21b123ce46d895b11e6459c05680a51137170c0ea48998c5a238c38a832f0616226c909889892b7123c20d88fb2199256632f91ec91f7142c86c482b8c7e20aa186c4d527fa14d418648db861618b22cac5951bb5234e31f858121c9223602f84fb275121761938f288c5b2174471862d111a234c46d90cd125623ec3ef886f0f02457c45f89cf11a1236e44688e7015a029427d849f020a0752469c8e7015a0294282849f020e0752446c85d120e239c285888c8c5b2174473862d120a223e282888d821a127a42ec62d128e234c49588e3091e239c030805f0a16127c078810512b6223c26a8ebd12b23ec4802886505aa200442e888c911f239c285849f020a017c44788db228e245a46dc8e30a8e236a447c10511c60cbc193888e94b317441f9495b80be239c469892b0a16127c07888e300c20bbc85e833327a6256626a8ebd10ca21bc40087812252511a469c8d30ad6457c86648d389be238c473895912b60b0c46086ed10de1e0446989cf864e0cd41af495b89be14b402f84fb228e) (ReplayFast.packedGroup 6 0x2da629b852b16d127ee4fd852913a531161988ad2980f14ac6614be395e214bc5874bc797ce14bc5e147478da61bb43a38bc697934ec41ab4bc786ea1a9e353849697730cc41978a1a976f4dac5114bb586560ca44a54b9d8e5e3aca5afcc491b022c845f88b578452511259fc73106ee06ec1154b3981ba4e9a573c59509492a962ca8aa49577298c29b8956950b14cc4aa4917950a245a555c4f307e52a9608593b6918f02d422d88c70bb52a7e26f84d519750a9e72182a69527257c1978a528bc335bc2f08a9695231c1c5ec4127824e0bba546cd0909b233da4f7c9ef13c529ee8fd825e94ef1b043598a5e94e315246b74a6b8ba2117252fc2f510aa0bca2c8c59101c12966196832f12d928b656983291741278631f93d4939f190430649bd89be26f468549c58baa17b454984df14f51e7e62285e114991a3e3cf868f06560cc455d49c1805a00840fb49bf8a6e32b24dec5e114f126ee330822a80df01bc4dcc941154217846be49a1a806266e09982ee9283175449bc5ed154d177e2ef935a9263073405c46918a5227822e2c6650b890fc6322865f0d2101be47b806e83631654448406f8bee16cc03783f1036206cc49886650ad124c60d881b30ba215a4498891483630bf415f86e31f2e0bc40d885690cca24c21f8c5b30bee01bc4d089410ba2266c3768865100224dc49c8967024214b4451839117c60fc2498c20b0dc6174449885c493371744397850b133526862e884cf04021cbc4cdc16f0cca50d24b3ca810bda344a100c201122e17b44add3211a01245e53a84d914ed080690184d509be08020b7c5d10e5e142c0e79435037a245a037c6e30ba204ac037816e92b307d444b494fa6162c824a3d2e5059d250e52985ed189125063688939a61e34f249bc5d12742162c49840cd8c960332498c589107524be4a785ed132d1a3e197879e8bef1a3c2fb85eb154124ae397864b0d2124a6a0e84a6923f1cbc2e8891b8c96207c6ce49178cce02e248ac6650b91243e2948cba82df13ec8e087530b8a412c1e140df81be05ba21ac535086923ee29288fa8b6716cc486c5ed0bca2ab221ac47b086904b6096889c80df04ac2e88f030d7e47049d0855d0ab6083405c806f2789093e321824e91e703c474f48f18a6a149c4fd42c7858e4eba418c20b27411f563818d808b9b0d2c05c45b39b0a17cc55045979a9614d450144698b663a7a174c32f0ce106de23481b713750b6e47988f113790b0e1cc85a282d305a465241b788d214c4635416996c606dc0b48bbb0146272464a86d30d8e31cc29a81d118ea1bb42e688651002321c0f6c47d05b5071e2cb8816836f05a45b1898f177630344e490a102ba321a0b4c1ed014605a40f681c516c61b4c0a68bbb192a31cc63a8c8d0a5a1bb4432886b05862bac0db81c722ea117421585d1193e18cc9f542c3865249120f6cb6303da2eec60681c522f2446c3ea41ed96c605a45dd8c9518e6303419381ed18ea47320f6c53d0e5e0c9c363814d08ee327c31982e9056a482431285ed03da1dfc16142e98a4e321a0b4cca508e605a4051875f16c60ba46d78c0c893f1cd485a431f9ac6172216fc2df011a2302174c16917760c9c0518c0c82d33294239831f02d20ba40e88c7485d32d8c369882305d2325218fc31f17760cac4e4431f838605a2174c14d194631cc64386e90c72149c8f9421f8a860c7a0b4c473121e1d7c4c7883105ca263c3af8823029a127c43281690f76185410f863905d22edc641867b13890b96172890d13750ba65af8b3112fa23b4857421f8ebe208c6368c91180e2ec45ad8c7f05d20af410f4831904605346388c9319422d845dc8c85138e0b9431c8830921f243c0e28c74921f1d7c1a784730c1241d40a99046893f1bac3698b6282d3219c4328823029a05a430a849f18d20be462a490d8a6a14ac63449078cd219ac05c490582ea21ea3afc905168a24143af8b9c920b2eec19a8b6292074bbc89f490198be07ec52a48ff8a622fca47dc4d9179123de17e88ee8f0b1e14290473b8c82398230ec82d0e761872479c52b0a6e3162478c529137123be086913081df03bc1f1802e91db25f42958b5691cf12ac471c487090a236e0fa88d583e600ba465c2cf03ea07cc3618e791119159e05490c682d305a42b38c5c918f14040ea48c18a82129c2438cf4917f22fc20f841d1eb922fe82684271ec1014e029841d084e3ad216fc541094e12b4243848527360b7c1d848b5835e1332164c2c917810de60e980b88037006c1bc48a1803645da44ec01b1e49046600d8118877f006c1df489b80363f1244cc01b222d028e00d80a28217006c085483b803620ea40fc01b103d1f4e00d87d286cf006c1b3434580360d12171c01b05c5038e00d80e2912f006c486489580364c72215c01b0855224e00d8df2806f006c01b489180364d82154c01b0551223e00d93c6911b006c9fc488580363fea43fc01b2371212e00d93889043006c9ab41018036040240ac01b1bf91f7600d8e288b5b006c2d6479180364c123bec01b1b591d2600d884a8be3006c86f45b380361f7205cc01b017100be00d802e8b2b006c84a4593803634d22b3c63f0c7231822b0c6d109aa366a250c96713420cc4563449f8a4e14cc62c424b8522092a234c5350a5a26fa21ac5950b2616642d944138bca)) (q (ReplayFast.packedGroup 6 0x334c6a44b7f870e013c1da4b7783ea4b4a5bacda7056a422a5b9c9cb1cdd2d7e5b8853713152cbe166801a94d729ac63e84d518e52bf6506852b1aa52a36681853113d123c64788d1294d7136c2708cf6949f267c2958be4948f30cc292852b14110c8e88483229303260429a8527130926065ba852b130128ae4c4852b171128665bc852d1719280e91f8a0287c70b0408583e31041280e9468d0293fb1eec21a8671133d27ee1238e4c93af27ec4fe852913ad27ee29585371989272e1d483a102161654a2149ad9c622fca4cbc6c70c1a2fcc3ce869f0da21b4c2cd8b8092cf291c2f68bee843f0e4410f496592ca265c1988abe92cb0ca4195896c9287250c4cb832f17412566501832f1875250e193832b135924e62a08a18904f265c2988be68243209c09044359a3a2f64615915b1609048609084351559209e2f985e51541039e07386c48d2327ec29b8c068aa71a442a98b768d23137c26c8b728bef3e14660870d0e2e3e1434889ca8b8b2e342988988886b17b46c2430d87320c320f8c6d10da62e02090c5f703e204840f981f5086a165444683a127ed10d62e885f70242141421a4593809a12b2100c505094e14144b2810a824308042fb812103e2388c1d3839f0ba207cc3518153086b053c1f94201937201bc2e884350242071409081f104021586152887e840307c42e8845d0bee193434d871b040217144a191791455154e26a8b7e855b2a3426f931a824304840f885d1055a294422e85928403133c03785d104021b84636412180de174409089b9086b199448a926d0d2905be31f8cb082cb193453d412180de059471881f10c9a17dc36385d1172229ac0908a4f02de32442a38f3b0b8a259c49c894314560cbc15e855309aa10d46a9412182ca08040f88a6b17223cec66389671272250c0908561061a0cbc41391451ba616646a945939e76250c1978afc82cb17dc0f8806f137213ec2e8859302ca3c0c05c81250cce25648f2459383e6164a527c72f242128b626f8bd0944b4c9451649bf994226fa4add20312b52866089930c937f26fc4f249c594b231144d6479f8f3e17542f68a4e92a3346426f8d6e92972ee44a8832d129525be4e2896f065a26ba4e2c32f06622b524ded15b17d5253e5af8b928bc3271437389bd0bc11bb61988ac483e307c44dc41aba24a06ac6f582ce83e3057c0e285f702be07c42e886ed099e320c08988c19182032c72791dd11811bb60af81f10a8217dc0378b2f02264c347188a190dda21943dd8af51a0e2894090894f0b8a250c5158e6122b64a2a597c15f03e24b642fb4ab1866a2f320f8c15f038a07c4090852d12cd04a60948f0283e3057c0e281f0942f2e3c26f8b7a8d47017c41082ce83e3285c50c86a303e128e69b1938d15b907c66838af5192207c43698a251cc128ce0d981af098928964a78329145528660e1815e942f3184090493192620cb41938ab092632cbc1948ab28d47342c351893114720ca46474931865a0c9c50c46a39a1632440f8894318be04820f8c6c71466285c51281f106521a8c4984c5f92ce137c62f4d0b8c96057c39892c7216905963708164999333244f6853313b9332629a8cc18a6e32da497d1f90a6a14cc4d1415f925e148c2fb8cc91a16057c6604d0b8ba2192c1d29217087d33264978cc79e7614d44b34cc1a4be17b46a18a690a622552656c1d123fd328629a853313a53266197832d12ed317e3698d071cc226cc4328b5f02b62ede3198b26925f3cec2fb85d1125e2edc39790cb0a161a5439286650cce453c0e780b8925f0a2c5c8892f0bee1b1c3478c9118be142c48f894315ea42da648c06f28c617b44a18a2b066a28da634c04d005d2ede497868f176d057e2e8815e976f2e4403786c7128604844a78a2b176e1fb49478335052228da0afc10d02bd317e497828b0d8e250c090894f14564a3c5dbc641176b18dc6c04a39947217b45d04afd80de250c090896709be28ac8e68c5e945729242f68bf0929b199c2e44931972201bc3738a33142e18dc5c98e610bda28aa497c30701461cc42e8892f12620ddc34a81d30cca00da498cc99125f24c40378c910ba249b448a822b03462bf44a6892f176a0ca42f6896c929b32444a68bb718d2257a4a6c06f129a17b44c44c9181463244198832b143328642f68abe992317146488307176f2bd42fb8731288219945db8333167d2ede3638bb70bda2fc46c08e51164132465c885c50d8e174430a88651922326486586950e4a1994333931f0e620de68a78378993301bc2e8926d122a06fc1154c9199220c1c4984c93a54a164a498c73100de17441bb913b034a245434a8667126132462e286d3172201bc93685d1122a08ac0d18e6115fb174426782010dc21d4c2e54a2580de28942f68b3c8b8b01bc62f415fa2a2510c275815f0d6a1afc2e24abba5ee2bf431b8d0c950b2aec29a8a848b2f352c2cb8d00991f2b4c2f68a1a942f01bc55b85ed142d320e1d283ec98db47845e583ed070e0ed2635cbcb024a2252634c6d30bda1f547304c6189be259a62fca370bda2e4a5c8c703237e1f52519c06f172217b45194b5d96ba18dc55a495d8662257262ec0cb04bd2b8e373816893ff14e413c431d863a2b8c31b8c8e93b331744ec852913fd317629b852b198d21164228bfc98b33c2c1e783d91dfd) (q (ReplayFast.packedGroup 6 0x33143698ca1064e1c5c2488cdf02e626cc43287b91002354c23e8e5510ee33e41fd851d007a03640cc87828923446c68942458e0618d429982b482ab1c0c3198e0d09222fca077ccd3024203bc0aa82450bee184431989848c23071436986eb10ca1c0c3088bf3104e135417484911c1a27c2413d2fd1a25184619789ed09aa27da2fbc245099e1c0c3698121021a3c5454c86bb072238342fb81c514b2349415a85c3164917de2678f15090e1b0c35d86b5153207cc449424582421b4c122918f12b50eae31990aa848b133c369810d048a2a6493a8c7682ab17dc07784cf0da6334c09086eb10ca1c0c57a81550c22071441383ab137e39ac5424827905e1c0c17489fc8c231c0c090810d104e14e499f415595ea1b4c09086eb10ca0554709897e8bef03bc3698cd302421bac432882f0bee338c3088993154a32ac197896d13fb13544fe89cc954b1c0c0908e13104d264e0e28610930b344c26a8d3c8bef03bc2678cd302421b9c3268611038a30bc4c287130bed261636986eb10ca1eec3818985064e217415a86330c6a47c40ae8cc2930b1b4c37588650e061b1c4c284d513260cbca1d82e90c6632f24fed43313e126163698703249e2fcc1978e1313c9055636981211c260552308c0ef0da6334c09086eb10ca18448c7897f8d8e426c197943b1a95184607786d30242463c0aac6d318ee26144ad40ef8c221c4c38b8155154a03bc3698cd302421bac4328703086a14d44bb8b5713f910d636981210dd621943dd84348c2305545528cd302421c0c347897f05690eae0908aed12d62fca0aacaa501de1b4c0908155075614d49888a0c87571b4c9888d1282ab2a941d581210c22055455f86330c62361255fc6d30dd621943818abe82ab14ec39785c3198e518c1a78bc11cfe05541a14611954a18446694abf97e6175c4a146118da6048437588650f761c0c6638943056a18d48f886111986057442e4aa5838a0eaa308c6330c6a2f0a1d5c0ef19a60eac308497f8c6e45e4562461182421844369897e8c231b4c09086eb10ca1c0c663894317e62a94308917917b9184623d8bf10da61b1c3084aa5a2f22f424bfd3110b2d25b619789ec929f095421b43ab8242334c07783ab12da33044a7496d8da64c448bc864f17a22f9c6bd8bdc919732a415a4611a88a184440b43ab99a604841d58cc122f21c0c5e38c8317850eae66983270da632845f840ef99a603bc46583ab021a232c29c8501095a048436983911c1a4edc35d87030b862c940e28a5915fa2fca1d5c10d0a72140425683ab276e12140f98aa491970484369810d0a72140425683911c1a1c0c413c10d276e1b0c35d86b50a72140425681c50d22209c4708b76904f048457a8a5917e5127619a92488287050c31b9179157d03be0908cd317c630ec07793230242334c4bf8be3172230ec07781438e060ad441387030d8e2d5c19a8b0f1e5a25b2077c10d0a7e30940778a99094e0eac24388d481df30ec36986eb021a309429f88650f76239c1f188cb093a050c0f980ef1a87056442e8bf097c725fc669812117221b4c09087031876497c5f9863519bd2e461978d43141925fe3698121262225fc4a782df821a30941f192332172054c16f497f82421b4c669931112fe2e44381812115ea2f8c15a4b9199a604845c84dad83ea16525c8d179172125fe3698cd3130a04843758865105e1b9c19381691722289474e897e9723150408686d311ce0e447068bf0930b04843758865105e1c0c82f926707220e8402884871c1a2e4401781f3130932ae090870319920ad2653ccab09b2329a4fcc6d30dd6219c43287030d8e18d4a1d82f9056a14bc4fc4d9b9de23be430b8ede9af711ec4b14d2f818a019a692c69121722b8c26d89f10a56349263bcd7b1a5e138c63b4d7b89b632526a5cccd09b232f25f1cbc716ae2f8a4c2caf5130930be0868f150d7637ba5bac121135242346a581210e0630bc5ba4d4b9286350e38a92f09a6b1b4c685c121231d30be3198c4893971bac43287b9105e043485c87af185d238647081f31395334e36981210dd621942eb8c48998f1b4c8c74963811a258a61dc6d3262130d68b5905f072220bc3dc8ea125b230be60a8c3b185e39dc61a4cc5989233063698ca182424c42648d0a91725323e369870317e5320e31a82b498e72bfc63d833517a905be0b78d0c97831934393834f28c639b25b4c219204524460898bc112212bbe298936c957b11ac57749bd937a2c624c2c121144a2fca4bfc327065a2af24b5c32f065a25aa4bccb6912fe0be44c247b3865e0c9c4bc43e38d860f8a2efc3270f650dce26f83728547177c1514c6d81823802630c0c722b10b6636782d887ab1a741ea41ff855607fa62fc7091d090ade13d82b6988b01d47a14c338d8e39ca612c4851cf1258e2968db08e731c1c4b143678dc20d9a39bc6c90e711b5e36b873684ef14dc13b462b8a5a18aa02bc05723612f3e13490c087ab1c2c1ea4ad78e5e50d2560c4db179d27be15f8dc493bf18cc6f2499993de137c26c89de92e325c4198832913312586195896092e32b04195897095930cb41938ac0934b2b2c19889a493472b5c4d1833115912b5e196832f12d126c66128ad7066226c2612c32d065e25c2603cbd5064e30925dcc32f064e26625d0c64d1bdd2e466688ea11703) (ReplayFast.packedGroup 6 0x2cf2124c24904f3285c22f810d2172422a124c5230dde0924432810d05be20bc2e28ea10722239a124c71325e228620f4c40703d2023c381812104f20b0c319824884f307a40478703024209e2203c1e902de023c381812108be043485c908b04f34db43198b9283d305bc0478121126207a413c840709be2d341938b3a880f2d241938b3484f31bbc432882f04f21ebc5c642798dde21944178279080e2d4c19785d71311101e327896309221a842038b8884f31ebc5bc41e982de117c38a82df04f105be047816f25322e1a0b7c703011e07a4090816f26da285c090808f02de1c0c0f4936d099e04344d68dc3072232420b7c16f011e10d63d98b5284f3023c0908279065e260c4c387f1131109e6090929b13962dd20b7c16f0242023c08281e90e064db450b936d099e446c7278391132d05be04789310242023c0b7832704f22cd459d8b3d06e62cca161d22916f109e6082854111ce0e4488d808f024238c47068b9282df2d1c0b78b4e8493285c9b641e98c6618d45b6416f969a0dcc5a4911b16964a6c26c8c3528720e545a24143951a14b429a8a04811f05bc04786d302421b1c0a186eb10ca21bc3dd878109ee26c40f48a0b163609e45f6833521261d8c124835c84f314ac6a841e982de023c27b84350da6050c09086eb10ca20bc2cb82c30a4607a42d6853504f10b0e047816f09ee0b0a0f4c10d0a0207a425644f7838a10d6369814302421bac437878102de023c21a84f71636498c54d42c393621b4c16144f793621b4c09086eb10ca165c94484f68b2f190459344f7824205ea21ac6d302860484375886f0f0205bc047843517da17dc58d443582de023c0a18ac90da60484375886f0f0210d427b87130e1a165c2d6852d17d217de19a8e0a8b5b1b4c09086eb10de1e046398a7c8b2f0484589862b15fd13de047816f02862b2436982c30e1613da161c121058510d608284350a861b4c09086eb10ca20bc61283e324660f5427b87130b460e440a984ac89ef1b4c09086eb10ca056c593443595ea2b2466881211a0e0ad21b6c6eb10ca219c417873685870f545f94279811e28420b7c16f011e050c5dc812126be36ba0f6c80103d9091631f82c282df023c369812102861bac43287bb020a05bc2a1808d0322056442e8bfa82df07140478ce502de446c04786d302421bac432882f048a3594681863f073209e2122c08f048a18fc6c042458a5e05bc88d808f0da6048412284df265a301c5f942458a5e05bc04786d30242091488d86d302422f5460393b482df023c67286d302421bac432880102de023c1b68d33039235921b6c6d3024209164158d8082df1b4c09086eb10ca1ee4417808f048a340c6588cf102de34340908cfb211e10742d142798b463592122c541020e023c67286fd11ce0e4436981210dd6219441785a31b01055626a836c8287023c62640ef8a4e2802047ccd30286023c592812101de1b4c3758c99048a219413c8155194103be0e280ef19a61b4c09086eb10ca023c0a1911b164a1eec3818435271e18ac4de421f9caa21dc078821e85d30cbc193899e8287050c04786d319a604843758865048a342c13c86311e4109e638182e91419091612280ef0da604843758865105e117c13c4143848a1b4c66981210b59023e669824501de1c0c369812109ee165c047868f08be17dc5f986330c6e2aeca3281428bef264419a8dae8b2f13dc2cb81c519a613dc36981210dd621943dd87030bee331c512862b17ce456c58745f781de446c27b84348b2f18cc991408f8c96023a27bc24501de1b9c27b812101de091466986110da61bac432882f08be165c30d85f70e2a18cc3c1d4631b5d17de36986eb10ca20bc22f85970bed186e0908703173e186c5f945978f5e165a2fbc6d30dd6219438182e9056a0c9c4a185f71329186e3198d128c231b4c2d6c6eb10ca1eec2a1808d080e04146a1819089ef13dc327872f1b3a170c0de81cf214a0d3c2ad881f0d62507c2d680b9244e1f1c333813b07de18122fbc4df2621101e8de8e0c811f13dc29d8d9d039e023c203449188fa258a13cc7af1a250916248812104f21c0c0e285f71f0a184415a82450c35184636986eb10ca20bc197878313b917de0778279038a27fc24881210e06493c2fb9253056917de1978826892318442488121119617dc49748cba3ea323a308c5f709221b4c090919f105e18443c187af18291e0ea1989428c231ebc61045f7838a09e2248c27913fe03ba13cc49101de1c0c09085f70c2209e48ff82b50c6618d466684df249d09e609084cf021a09e46e1852313f20e448548cde8c2317dc24880ef0da60484308832f0dd6219441787831196278c4e8943312b1232e19784df104f331c4f247838242133c0868dc3072238344a146118da6184466394668c23133c0868dc30722383462445f781de1244090911b0bee1b4c3758865105e18443c18155048a33323c1c7af1a01184626f86108bef17dc19386d302421bac432882f01de1e0c41388cb0f5e3332465d43317cd209e88d8d0b1a011e0e24884df0da603bc88d8d0b1a2517de24880ef223634d4a334491892204842fb8c3b13f2337a2fbc491198a04841978c3b1419124609080ef223612442fb86d31942337a308c703249e232a2fbc7030da618d412282b50a5e4c44680449181de)))) (q (q (ReplayFast.packedGroup 6 0xc418381430e6201340dd81cd03a205240998a8318ce117402983771c7e0bbc03283b305460f6c0b440658e620c1c1bb89150455014e0a18307006207340a481bb15060744633804d00a60a8c832405388ba0dac63381dd226641940af8aae80634074018830703a214440dd805300c344c4386405380620c1c02981d10a22319c0a1873106ee0134030937b00ca0ecc7108a6080cb1cc418381cd06ee0194302866522e901860f093730b7e45d40fb405380620c1c0298057a262074428881bb0e19014e09981430556014c0ff80310ba20c1c0a681d106d6052463381b705de254c5b08ab512fa2d645aa8b5d066205ba029c143055601341d983070c3500c60188c9f00ae0c1c018859700a6018488e82c90c350186026814903ba4dec5544057828605940f540538062050c18382ab00a64474164861b193d014e0a182ab006201341d98c9f029209fa018c143060e1cc433b8031099e44bc88887370d6e4474026825f06ee0734099807f03ee0ecc75191bb005a09b453082630e9200dc2208459086e018402b82191dbe3abc029824715bd015e3bd9013204a409c7d09029205a4fec13584b5033a015a030c43700c23fc47f98f9d1fea107425a8c5684c717e4131827111fa192c4938441063608647778ef91dda0a84757431b86360314812902726ca40c218dcee31dca3ba475682a1884e16d466b427184e208646cd4271a0263e9c81842639d8619dc13888fd0c96249c87e844104c601860308fff1e923fb421389fa80c33b4c7558edb1daa3afc766824700c1098e7f88ecf1e8e3e747f58ff9018a15bc213807304c6067439f42718bee18c47ff8f491fda400c21089fa84db133c13f407f8e620c1c1bb84cf039a06ec897807e84bf133c88886b7223a01341838731225e1cdc2fc85d105160aac345925106d60ecc7518133167e295c715827f04e209b412f82a108ae2fd418d82d51f5a3cd47d98f931f5e1d0405e8ec0854310dc45f890084db133c13f84411ffa3d247cf8ed1200209b405e84b503360042018c143060e1cc4018912f22221cdc35b911d009a07ac1d9813305420d5c9bd8a6086af0c1c71042a18ba20a2c1b5827f12a609c20f5c3070e6244bc14e81bb039a01fe5d68065806e45d2018c14303a20c1c398867706b21bc40b2861f0f321cdc0a4911d148608fc1648021006201240f5837703764f9c2eb83570c221064130828900ca18dc2bd40659d320e3c0328eb91d8e3b7c03f8eae80cb030c10c82a10f5a01921c7d027204a0f2c77041eb8286059418381491486012488e82c90de21e6439887370c3e07442e8828b0d1645cc59f8441027e4f9c0f5861b04e20e3c1db90491eb640fc775903d017a4d921dbc38f05aa1bd47608f35120a3e4a18dd0491eb640fc775903d017a16d418d438f9ffe3d2476889051f9909c655a8b5b043a2cc212fc26b04e609c480f41eb8c36512c31b8f8682cb0c1c0a18731055607cc0fa864d053a07340a4888d223a1b0c35e86c1175e0edc0b2843104be10bc1c74143a03a050c0f585f50f4e327a386d3b902ad050e30481eb06b21b9c0a143b3a6260eca2fac5f50e191e6618393ef057e500c09c82f4887f10fc20a4737a4da44ec1bb470d83d60d640a143dba0f60f6c78945f58dce50c20f5c30703d60484373940f03a217d2385c1d10a22319c18390648e074fbc0998fa48dfb0a245e446858d96140a31bcc87220e3232218c3ad219210c47344635a276184401b91d6800700d401980028c633fac7438ff48c573b2465145f79dba3b5a2f3cc59119d171635f86b51925100e20183c7080911969ac846489230f841e68eee88cb3bdc1e8905a881b1b041c7410b82160b3a0f5c1d103d6329495e8d7683d707ac18384650c0643520f5c49103d628240f58a1308d627220f5c5f703d6133c9268d75191a34e46b485e71a1107ae1838e930ba21cb40f5814906ee0b3c0e6828b0d861b0493691d70ca209f48d0887103ea20841c783910b8a208c65186310d0a214c4288bb1081a31fa2e2c46b0b8a36120f5c3070db61844a0984f70d861af436081ea8c3743dc83e8eba8c2302dc8fb45f78e5a0c1c0a482cf0d6e180c37c45d783662eb448945c59d4220b488685c51a56277a2e2ccf317ae15b467e45ad8d921ea20a1cc4d028616b46ca81d11ae2028c8898d1d09a235022d6cd95060e143c42383070e5a44bc87d90050b5a0c1c39686fb0d6e0b3c897904302663ec416a8b968b5b19b46c9836b22e1050e0a18c4c8b2f028c88981d105030a0463c8c6f09a23222140c28122fe134c6994281a2d2340a0a1cd950286141c1404143860e050c296d0d51d221adc27bc149059d050e0a184ad88ca180a0a1cc9f0ba214346c98143222611ac6998d031aca18e41cb91af231512460a493ee880f27b42958cfe85bf1cbc6ce864b0bf6207a15dc539266e12b213cc82f10823a8495d92fe84ef1b44487838284970aec44b88908493304c1cc8c1e82df1b4426c8da6811f05bc0478b9683d30e4413b416f811e05bc0f48249038a2602124c5230e261c5c09086c70a0227fc08684ad072207145158ea10f3a25e485c88ed15822df4295898283d3023c0f48b930242477a0f4c08f02de071421a416f82de023c13c8121011e1bbc432816f03d209243cc882f0f5e2d3c5188ab70496) (q (ReplayFast.packedGroup 6 0x25e62c1831292eb17ec131496d8be629120aac6d102a9126e1cc849a8847108c708496b8c7e101a497c537080d231e31f839906d9217e2e88aad04c626e23d5c9b9113a29821b6c6c706da1a7c34e8e5283fb07f43d5432382ba0c8a353c3990d4d1e161cb892e8e1b176442f458d8bf61c321c7c58d071d029624280a4871320dc1c442cb8156231a164c2cb05911136295878483330664226473986561ce24b4c4df1e01258e31f863919d12586504876317d5234e46989598da62dea4a9c2ab14a1101e1ea840684db28742ea8a1e80bb1ccc2e881210c8a09b44dd805c925f13847af42b981a60ae2493c0c1166d1a9e36386a710ca1ba434e92928d4f20043534917816e44da48ac91509b2138c63e4915922a3232088c541003a044467a491589b634e2104c209001d164e1f2857c81a314e4068944d00e214042c9490f8e0e2922041c0c101052416a27875f07722e52480c1bd039e10aa47ec157034604c2353c6a70c2923b65ec8c2b1a322a0416c8b7a91a733245ec8cb713da2a04690870706564d0a467cc2b24c62c12448c2f70786224464b48cb89c221da376c8cb0dda267a203c40717e5232e194832b12ed07fe32281fe916b1d8c4e6430d95022a844af8a73061a2a2a457c5d104c611ca44ec6450cbe17ec02e43f18bf60fc244cc95f0a562a3a44ac70717991cf630f85d78e7a33d402485d6905b20b451048918412213a3c6c53707b508be3c6822e911313c46e14875865e3cb2416cf19189e3c644164871881202e2427c0fb18d1187630e87ae8e7b1cf484e48418226239c1d483a111a91eb619390a08c771eb431d8a9c907b3f041948960905b0a4c56d463b8c763c8a415cb031612134458b4827860e2262411cd3b1a21207e11394448feb18fc65947f1866a213a3e3c39911a51eb631f8f228f53245c54a8a8909a229fa3ccca0713d613444fa45df82ba177a0b7c61f02dd181e3038af90c762ca2321c643136a0cac5d345038ba20f6a255c52b0a050e4e976860c821f0e4c08743b18d7e16341d884aa8c870cbc193899c8a37158c28d858d0821181e321863d19cd10fe070802e870f51a421f4127a65615a43a48126822b19044b441038206045401783870c0d1e2e6a084d51a391dee61884d51855101e34f83da81df101c29a80ee8e871474942847d19dd1d063a0863d0c82311a3a0cad90c722b4a39fcba9065626da386c65f0b0e4792385cb9528c218d44d5443f99be190c59043df887e0f7c56d46f58d9250aa1efc43f07bd1bc65d482bd16a5195e1cc91b3081d18d6793852b1872293c19a8b8a8c6304542174607822a2b9a2fbd463072e51422fac6390c8225ca2ebccf50126029c0b845a9873e191c9b444a7816e473a206c6c3081910c621884a71b05169e5f58c43066a2e3a2cbc00d08c910e6690918d1a390f7e1978974879f0f3c1ef83d7079a41e21ecc70517150f3e21c83d9079e41da296cefd07a241c2253c6390c7e339a1c9c4a707263442283c2b5172512b62f2837280cb191c43a80650a250e4e1c9839719b9129e1ca83971969124628384a70e461bea220c96b134910fe198832d136910c631d863919b910be2ca8b7288431c243fa43db8d921d0a1e5c83d20d50ede69084df1ae90ece9378d5283671adc36181b311690e3e205887486ef1b243658d0e86af1c1c5f84345868a18f431d863915e10d161a28b1d0c86336a1a2c63f0c822bda18fcd771ac215246a34031a03a00c218dc1f303ea1a8a018c1d1060e0a6c01841b78e3e1c743848085283e10fa018c031222606dc18d81f3006230dc9cc82bf26020d1218dc1b700620aa661b81dd05ed07be0f7878b133906de154831b036e1cc4325830700620c7c302881e836f0c6c3038307036d0c6e01886e105520c1c1ab8731115e0ddc167804d0e6e0e3c01481e70636172c345866511310dde39880310dc21b040dd831f0e6e33b21abc0310dc20c1c1bb82cf009a0e3c0f38356871f0b2c07180fb11290dde3048bca86af078444442a98062444c154431f863e0b3c36186b724850c7e099814909890c6e37088970b9d0aa6183803105520a869f78c37057e04ac0a482a08553028c1d683070c3605a2150c6e505ea078444e4271866201f49ae426d8c8a1a6a135c7090b0e49aa018c1c3014600c2131c65f063e4cd212fcd7f010a460489e91fa83ff197c18b4165892205920afc15f1da107ae42a8e3d06ed06de23281688217208408541438e5a195a084c55f0285018603085a90b564172030d0010b4e402a02bd053084e3d92018d01d0061014e99a86048063014c030805701f604240188645039a06ec22e842b02dd01860188053036e0c1c0dd943100c2013407d81eb0c0a191432f88fc83d71914155868b02dd06de18387310c8a07340dd81eb02921bec35981b683d7191488e86c1036f10ac2b18e1f11f905be751807e82cb415c1e88ef282bf0f44800400f801e158a0a1c63720c50196141823880a7014c03284730e1501fe058856280cb0c2429640538c120c2439680530df61ad435b86b32185014e02980310c06161c396830906ee07340a493ef0c69014e0188e1f0c12034c0dd8053029212b2029d3ef223a49b4360805310e2475c30140538c92158c3018669055100c680e81430062014c02bc307059e1adc462805680a7) (ReplayFast.packedGroup 6 0x369452488d906ca2f3c3864337866e35ba1f8c86f0f0221943dc88010f0e090c5c78b8b1192262c1af836511f6099c5c287b71686514450b815d06721e8c6aa88771b46152c5ed43d58186059c3648c4b136e30e4621858116a61ee49508ba90ada205c618847d0f6e23b20bdc6e702ce023c38480c3013e170c95086eb10de1e04435875910ca2004121841b0c0a2b8c0bd817d07aa0f665ca835e87ab21bc3c0835f10de1e044358759066a29241b2921f0e190cde2d38a9714b62faa0beca4710de1e04436877710ca1e1c5c78b8b146e23244c58b4309c605f40ae93b31d4e0d940bf854b0a9a0cdc14b91ac82f7312c5298b53187216ec4658c3108be23b204fc167011e027c0bd829f8cbe4cd413ac5fb1c3e1a520bdc16725421bac432882f02f61c546fc896e82f70a7c95086eb10de1e04435875910ca20bc33b8167011e182c52383d5062605ec5918a23117222ec0fd870d1d5236bc1b28453067a09d414b880e8627312c529913f15b90a7e0b380c3061a023a04fc167011e030c04f933506260a7c3478227085e291c37588650f760f548498ac502f719040bd43d587b2491455c429f82ce1a3c0b389a918722b742178705053d0c4e2c3865f0c8e1cbc6df91050d2d027e95086eb10ca20bc400886b0eb2027c189886f0f020f541f8845d16450fc6523880102ce030c1f88aeb161a288c46585bb0a5a233a1f8c82f02b644fc48743d5a5421bac432882f100221ac3ac83f106274a840b380c3062616e424b83d48b732b3c5638ad51436232c2dd8acb0a5b117c585409f8dce1814061816712562e74066868f15c60d3c9ca916f013e1e9c29684cf0e15125e4a5913f12dd11769318aa687ab1904529913f07aa30244d78e8918790fc655c92a10dd621bc3c09263146d0c4e5a88ab3227e289a136d44f17be19ec4fb41ed8b02373a0bbc6051255059e0b385b302ce04840618c5f00621c242f685d50ba21cc422e905910c2493448792a10bc209b439f873a82cf030c018831302ce1b4c9508e3113161edc4c081d1142e25f45a188ab2671059e8c780a30dd621ac3ac886503a20c4c0188167155228445cb8a0302ee364c8578bfa82ef45d422e86510bf61c346c54167862607440b387150e2e1bac432886d0eee1ee440086c912c20c1c0f6876317ca2f6482a847d09be03c40bb84971ba60b3c6aa83911fae07d436092c9104107b61838801018627b47bc8a011ba241541c880f1059e07d4410840b0819059e375886503a2059c1f886c90c7234841db8b991abe07b45fe416786260aac8ba81670fa10c4e0e88313085f1a7c34e86d315722e3c4c5883d0c8214c41ed431381461bb418943f187aa2fcc42c89ed11fe3422189c1d1249a1bac43286e70d924e545f99245160a517455c8ac503da2c3213cc65104f10c3629d8686853f19045f94231860e0a72111c3a50575059e330882681870c341f8830d01862dc44ee8c1b065e2ac46d740c381860c3446989dc818708c4217830d0c66339431c863300620d641898243061a29cc5b889630da6085c3758ce110d607ec2c087970eb216e411082231d5209a406184530cb2059c14f4313861a0c4c1f8c5ed14e50c4e186823107e20c4c4d19469085d0fc657a925d0f66101a189c0a3062610d418683d507e2217a21ac97500610fc601883450e620fc2189c30d086a028c18944358e2a484c3df4313a5420c341188cd528d2242c65b430d862617942f6830d08691cfe4ae826c861b00c405183130bda04844dc85b30b1a0c32189c23106261eac174c2e90e7d22a6625832f141d1eae31f842fa4ba101a189c231085e028c31f83130d3e1bac432882f0b460e6469084671a1110be21787ab1152254e4be8030915318fc90992a112f2362a189c63f062645843698a168f5700c43e88523042e18fc9098407141e0cac5fb446d9ade0dcc68c42178cbe085a217c63f046249743768406884719948f64231884608c409085e50baa17ac2f68a6f14aa2274536423183a2254c3d5842303ea07cc1ea86e718362dc44ee8a7319d2258c369832f053239742369213115233240fc8ce10ca210bc11847ab92a60744211808f0e1219246f7872f16e229cc6658cb70da61bac432886b10021e5c3ac88cb18ca0fc467087ab248e4222465c3971195254e0e8842313460f54a348b7113ba0ad42958cca91a70cac5e6485f96e227745398ce919922bec36983311cb91efe579833113a91ece4ee833115f51eae5b88ce10e1a29ca211c7ab084617942f6843590be023a211c7ab084607d421a81f30c7e1ecc2178ae3072a168c3a2886b0dd6118c99c47b38c7e33242038b9f0732168c3a2886b0dd61efc36987b288471eac21a863f0d1e101c4ec8b5f0da6108a21ac7ab011e1c24397864511a643bc6f785230c7e101c21a89530dd510d6369843492a7219441785a307322e7a469c7ab011e19143848def0f563324347896a8f57234c2f685b3024200c41e287aa857713fc15d48d3814618fc4c189530da61bac432882f0b460e64469497193ce0cac5e9495393061b4c018863f24260c4c375858310ca20bc2d18399130e275c203897103e6254c0fa842f0bf634524c3d21300621c24322889d1bde34624c1c63f16be101c4c5832b1685074e8ba829d0cc2074c01b497f87324f024bec5fb08b9))) (q (ReplayFast.packedGroup 6 0x7444398dcb048607d41f6820521761f4c1f98121029e0514114405d8e5e15f429e8d9d0a46176c05f868b01a60bb41a08343037e01741b7906486871a2c4398dcb03ea0fb485d82050fa60fcc0909156868309f434586e700620eb41a086650cc20a8c04782fd20c90d060188dcb029a22845718c97131e01bc7f4936d20f610945d542ed8d160f1480e87a6817f1cbc6ce85db017e0a1e1e2901d050d0b56480808e850f0f141d6827e817f1cbc2be8d9d0e4a1a6c2e885db017e29cc5508a811b8e2a3a05fc1d1017e06a6067814f028a44c40de842b011d02fe397857d0a7a3674392869b032e098c33b856b017e03141438d9d0e5e15f429e82630ad619dc05f80c505a902fe7738eb71e223b6405f826500b201cc22384750fee1fa43c78ecb033a06a4762428784323d64143903a85ab40447a68287888e0a1a0cbc5bf032d0a1e23a87fb238e38e207cc0f905d9086e258821a8453386c83089271ec9086e1e48e350fca18a4273421380ee21a20fccbb5164106de01081b703f2084c422808484270084015802d1096100a0fcc021036e00b40fc8ca30426086c3d0858508aa1a041fe421b85361c24015802d0776086c37e92fb27620d0c1fc8171068e0c6409e8b3105aa0d6a10dc6b90d621c2422a85cf0c55084e65186b90d621c241a082131c4e11542e38ec88427161410783fd050e19fc22a41f9804206dc14d82130ba200840db802d0bf20eec10d81f91079086e01081b7005a084c2e885f907761ae4358821b0f9649e41a183f9080a1d7c18c85cb0b560aac3da822915c9086e1098021036e0ff410d8a608bf31c6c38e8585275a083a0fcc5d10d721ac40fc85ca842700840db8169068217e45b18021036e00b410983bb2706326a422c031069d20f65988a3b03f62eca0dbcf7300e202ac89e81b689230434344849090431cac84b48178c7a4b023ccc13926f51c3618588ee875731f478782a31936325464f8ca50b020eaa352c6f10c051a4e2fc88c4887f0bfc2c387090dc644c48968413009a10fa343c53d0d0d1a26361911c8baf0f4400144a58e1a311c526829315a5000e0018066850726643cc4263819647ea11fc05b00f2112c6ab41ffa066403410c8efa83630cb492b401b8036457c08041538d12440a080c26d011d006e00d83e30dc6197c0ff85870e1244b404481b08037098c17485871c5a197c99a8d630bf604040a981130a8224440fa801a820315042e786b51252129400f810080873a8c02880430a160fba11cc06f080d022e045823f0c8a3a8c026801d03c608e470f85d705061a921d9c3b31a79022e11f864501163a8a331c1e30472387c11f86630c8a1a4a1c9c63907250a9e058851284f31cbc29d864b173a1a5c2e882788413390c10482a6901f110c20e87d888a31dcc8bd84bd08a2514c22740f99f6a03e212cc2590565197605b865c8f7f0e3420847b38d921b2c53c47aba7220ae2158c0b9062a0694158478780aa016c777473f8e7e11842318b148e7f2af457b43cb8cda157c18f83ca8e770a841e182f7041a4e8c6e4470d8e1a0a44891470d943a0a5454e470b9816318c4e38ae90522093a378c47722611a9e62e8a7a8d2b3a9405c467b844e429a32cc63d1c8e4b0231ac1e1054d0fc60f083f0886f0e7c21b45e78e62500c4be81ea8b731b244f045618e0e2b122a6c5470e7111de36f8729241a1bec09c84768a5b44ac24bc50f006111de15f8a5e88db1b2429987c688bb33ac1cc8d2285971cbc1658696887b2a7c653442f82563c0c44d820b1b3d0e8e4838dfa871f374c6ac410b83e60e8c085433b873e0e3c205894e84d71224017417b8c7214cc13541078a82041c93386bf090e05ea088c70906750226044811088271c24324838b17c10fc68108e3d0d2d0f8e384838b1c590f6621591748763470c92582f081ff50942aa866926f9006e32683b108ee1a24896851301fe006a1d1c53f071e0e8c205825508790ba604f83d905d209b404780ed0812158407684091d3608d443f43db84c60a8a1ecc26d011e0ba4323809f0a861c241ec8ae3216a041430f808b1d4605bc3e9868919ea3dcc21685e687b309b404f808f05d2191c19e816f0cc6198443f408b8a86022c8c443d58b0e241c8f2433d8a86022c8be42e985d20cde0e2809e864708d474d42e984da023c3238709013e1b9c24f4275881600ba136c1c3013d09ae20986a682fb0fbc304417b8c9233d412a85550ac611649be416788da3382061c64107b5027e04f85b302ce0ba404f86c9272a030c0be86d30dd6219443787bb0f0209ac31c817b0c2909ae5fe884510b905f60b382e9013e2e644c58b8b0c7214ac20340c3813e059c5a986d3018505ee44c86352491030e6288a53136e30e431c852b1cb9027e04f86e702ce023c4a0829f115d027e0618167011e1c2420d809f0486170c0bd865f1c5a4cd43b683f7044e09d457182e906460cdc27186ef10ca05f43dd88010f7251145f288cb211e2f6413683e304d50cde3738b8f17d6511448a845f18e90c8e1748a53136e30e46218ba90de20c8c5d2417b82ce4a843758865105e05ec38a8df9115105ee95086eb10ca059c04787090186027c2e1817b07aa0fc4437878110c61ec40b3833707b221bc3c0835f078a21bc3c0886b0eb221943c381670186106c793833d066a) (q (ReplayFast.packedGroup 6 0xed2020c18b200a0f342228385200602ec3fd806b000215ac0628161008211ba05dc18b200a0f348e9851727bd0296800818b200a0f3422280d3000215ac01981cb070a02948018e8d1e92030420f81b908de3b443fd823b23a602ea0e5c48f2002062c80283cd01a600042b580331c66072c11d8ed1018a0b543fd91c70f26002471c84e91e921b9c02383a50b86182216ac0c5031640141e68445000215ac0b0846f1e92106c1ff423b891e40040c59005079a1114000856b068231f427283e9074a202c804917b27be0f0480190bb00c1072e2479001031640141e68445000215ac25784e510161e4c8bd87fb27be400c8ec845727e6424420d8f49018211ba0dcc18b200a0f8471c87550d5e02f4000856b08de1124221900b20060d1c11d8fee82c3034c019804703164014000856b018a0f840b0418b8002052c768856b1c6640040c5815f088a03140c08fff094606e420d82d508de16943fd91c7001238e47a484330a76375430241b983023ffc06280d3000215ac0198e8d27763d241c28e3920061d5420f94788317142c000418181a600042b581db285244e43ec40d381a6062c7a44161883610b41a1846e81a705140b98001030206e40e58fcd08063b4405e805500e60584069809a82c33b443a5815f1c71026e0ca877301361e3c2d7816104c20cfc168834d1ff9046e71c80bd10f100060998f9f01a605248028001096a4002000d001000206542a74041883e3d22000c149200a01041e2800102361d2c0a28d2f1da1046e8bd8773077a005408d406b828a3b4200bd3e1200100268048ed1006638cc8e991c71c72019c0358f49001244cc3e187eb00c209f400b43dd945e215a020c1490081076e019841b008e109c7a44041821a010463a9004808301042af84551ffe12bc2cd81da80831b9c01990070b560f740208ed087bb401c802856f200a12bc22a8fff07ba139c099880b1f3e1dcc2c245aba00a11547ff85ab1da20f7431b45ab88aa3ffc09a8f9f09660f5c63e4455829211548029001079a145c63e4455895e40042e38ed103be43ac01985ab08a9171e027803300e116ae0c0803122a5166e01980408b0b036c2a7ca571f990ffe1ff8517896a100a1ffc1df07fe18a480184e5098f15bc9f9900688ab3f3409980db1f3d0ffe1e988bd1c710ff676880c51c660ff49ee8ffd11063a3c7f643fd80661faa1f6c27d08b20c521ddc0c128ae02021b7c13f1f3d08ee224844720162214803403b884e00ea0edced128521d2c065d17b10ae4002019c03301963d22069c445200100ce1dd8fff01a602ac01980a90fba3fbc0678ed103b640141b78e391c9a1d2c3aa8243048e1e243578fed0fc608ec805860b0c420df480143bb81a602ac01980a90fba3fbc0678ed106de393412182471fda014475143438886400a069c41b01a600ca1a0c4b5026a3e7a0edc0330156029c2ba856481a7107c801842728223ffa05dc4af27bd00ce1a09001014e02a405590070f223d241a1900307fa0d0c80180a7015202ac3c88f49019e3b440698fef088e00cc12182471fda36e411d900b0c1609a43408517101a1ff2019c0a7015202ac3c88f49019e3b44019805501a63fbc2b79005088e0dbc05d87c10eb61d748e991c70d5e0fb46bc84710cee0a3c0ed854f10ae0f047ff85a507ca180a1a1c0d31fde029c05480ab0f223d240678ed1088e0dbc1bf841f06863ea43ad875723a61e249ef854907fd0d0e20f836f017602a412182471fda08ec30584010fde1e248e387f71af20a4c2384341a00e032c7a480cf01a60d041dd90028683033c76880d31fde0d04223836f0176115423787f923d60d0c3e0445581560ff620d842707f9100e0998f9e87fb413c7ff4341a0160d040698fee87f311bc20d904e86830dbc63087fb238e033c1a043ed931a35e21ddced100663fbc1b780a9124e090c1238e1d1fd90eb61e6900086df033c0af414182823e7a1adcea31fd90d1e72683438486091c6dc8fec868338e476842ed8d9218e430942d5888a031423787fb23a6471c73142c1859a408a157c29312050a1e36f934a84c746f42cd4229a5e63a6a102c6df05fe1be474b912e837f46ac0b841a98a721f6a0aac5410226239a05fd24b27de0bec0f191c31335022e04593348107411481f84b120850176397857d010602fc02e84b7225e00c4606853d139229845b18c871936177c5dd405d817e020c02e8ca4817f05540d480bf00ba1cbc2be87250ca21a6c2e885ff0bf6074417e8d8726de36442c08b9b155e1b5c5ff40bf82aa1cbc2be853d0e4a176c6ce81bf040a08a40f980be84530b3c02689c117f108160aa820500a20fba102c72f0afa1c940df86b70d8614f438f88290582367405f41bf82aa06a634583f282ab01740a2901d029e04ec89882cf03a2131c35b834f055e4dbc07c8d46817f02fc35340838e5e176c6ce828680bb1cbc2ed8d9d050e07446ce872f0afa14f404187250d36176c16a805d0d4e1744291868f120206a44e0945b07de32548ef8c9e817f240497d405d8e5e367411381970ba201742ed865112020bdc4c2861d19ca35040aa8d1c81073674397857d0a7a098c2ed86770ad61a2c06980bf006240744398243075a2b8c03782fd1eca3bdc83480570066111c04140bf81a61a2c6ce872f0afa14f413185db0ad6) (ReplayFast.packedGroup 6 0x112ca1480c50e961d545d187890d5e0df49fd80158ca64b34805400980123e7a005c7e5250e43ac3aa80992709002620d8003200600cc20f841d1e923ffc0258dbd23ba221c0b9818f1f9a002c0638008801706540008f7b01ae4004001900300161dd48da9183047e058c1308519200e069c3c8845b201609a41378fef04a63fb2005c19500023dec06b800320064004225805b00f24e1422784b5200e40140d381511da2057c01a806707fa026c3a5400984ae3fba001d00100160dbc222800b0012005c0018fff002a3b44a14874b0ee6471c06280550066113c803857505ba0b8c7e6826100ea06546ab401780023dec06b836e802b0544005400980063ffc00580090e9650a40274009895e000c0658ffe8007002c00080371e92002480080c102a23b440af80030e9604fc7cf84510142401a005c00b1e92005401f8021200e40140008f7b0066400425880170122106c2168fff10ae50bc9ed40178042401c802900100023dec00b8fcd01b2002c7a4817300d600dc7ff40158042401c1fb8014804300047bd800b1e924014010841b085a3ffc01c8ed128521d3431393db200100e6010800b1e9210b47ff841b200a00047bd900127b61f5c8bd93e101d1008622b800b1e9200cc01c80930042104201cc00b1e92012401c8fff08ae00047bd80171f9a03640058f49200a00cc048817310361dac01d8414808b04ec768403b8c92182c0b984571f9a00cc17182351fda08cc7fe87490a3500e600580371e91005e0008039200e06b400b8173217d005e802800b1e9200e4803845721223ffc0008f7b229a3e7c06b881b0ed645ec00b403980163d240c1800b1e920fdc00a900500023dec064842d1ffe04ec7cf80612001005676880c50029002e0008f7b00723f340ba800a80730fdc01d8039200e400422b800b02e6039487480451f3d01869f190ed1c6900ee800900500023dec005817302ea3f3409d8f9f008a0184803856f0075018622b90e8808b00047bd856b0076401c2bb8e250ae600ac9f9842121c500ee222819d014900e676880bd002b401480180011ef63b4401a805507c215bc223806728b21d2c3a8917b0c5200e400a8fff1c6a400201cc81d22f6111c2b7900300023dec22c9001201612c433e8f7d0b6218b427284e70caa1bac2a8838109261fa48854015a00a15bc76883e1088e00047bd803500ce1d5435783f8802322f4033400b80163fbc0228ed1002a01440af87c90486091c1ad400b808a057c022803b04863b4400a805100023dec00880d71f3e002c06a80d3018200e4019811b1c72106c20f91c720060e1442593f303c6401c7f6844707da0adc8058ffd033e084a022c0011ef6004406b80e880773b440af87c8802300047bd8039007640141d680111da249fc71c4011802a00ec802807b075a00047bd80392002004420d804501ea1dc43809411200e12c42b784e4808b00ec03d8015070a004420d8045091e0ebc1f480612012020433e90bb201502068008445007640141d680c100023dec01c937880c3106c26390048023400422280150076401403d83ad018200047bd8039006602041dd875b0eba474c3b786af01ea11bc247856f09a2401c1e082e300220fa4804868300c209f47f74011802231f203dc03b200a005406080011ef600e40199003083e02043ad876f01ea01ec76880f3078a5132079c0011ef600e48029003083e0304040875d0d5e110c23784d11e2e400203dc3e1023500ee0a88ed1018200047bd803900f6400493f85d6802b00047bd80391ffe21ec41f8ed10eb61dbc00a83d7007500567ff883f0eb61dbc43d8ed100023dec01c80150077401407980011ef6035c0a04015907e1d6c3b780c1092a206c00a803a81a703040008f7b0072034c80281611ffe0f5c24a883f00761d6c00a823c82c3034c8028677018200047bd803920020f3422283bb0836107c80194112002111480283cd0cee401c2b7945908ea3b443fb845101d304ec7cf40d3a00219dc0008f7b007211140698fff084e0f1c1dd40d381a600cc1f3944c81a700047bd80391da221ec7ff815f1c72046c3a5841b083e400c80080d32822401a069c45106dd00de019842d1d1a0e1418d91dc80130e14257803300e6034c1e283e707ca400476887872012031471c844500121d2c3fd917b077a0f0400a806102c211647cf84c1200e00dc18a40d381a63b44278801081a712bc1c2900101a603040008f7b0072019c3aa86af088a1d2c8bd83bd002a05841b74037806e09840748ffc82c3077c875844500023dec019942d089e3ff480382e327e61d2413d841b201612ec7f740119bbe3d2406080d3070a40042228151027612bc80080331f3e13143a9845705c60984008819b1ffa438c40a80370a29034e80083cd02be02ee0a89004814b035c25e8719089d01ae71a92b71035013e0a88ed0808350a489c880e80034004201818b200a01047ff83c9096a000499b8c7c8003062c80284b5022e013c7a480411ffe0004262855d1f120f747e6404f831640140208fff0792034c000856b088a076c060818108de3b443fd813523a64f847cf4047879a4012020d001031640140698033079a01043fd91c70176400c0238f491c7201aa023c42d008d010680080a50082062c80283cd088a013c000856b028a3b44062846f0836))))) (q (q (q (ReplayFast.packedGroup 6 0x2a420c1c2e9064e38c437588650306062e06c8bd882cf04040c5818f032a066c0b3858d033a2e3c5bd84ad1731067631f86d30b661bac432819d064e25fc5ec419d8b661b4c917863f033a2a445f9419da45e18fc1cc836d0bca0edc3a3419b8c7e484a0b3c19505d226e40b341959272027a0c7c09f2236062c080826d188630ac1b985d50bca312c2c68c50831709b41748c1b013e24e4080860b05d20594917818b25422dc467091e710ca218c43787b10f022f343dd8707064e0cd49e68aa32126036c01d81fd06b9062e080858d05d2258c0c581010b1a48bc174890d272a0ad45b8418b85d2060e1938bcc830317ac3c2416582ca01ac0c0416583020ba40b286410486028c3478a47047106060b2817302ca044c2a082430e7905ce47b809e82cb0594136824302e6457c376416582ca4d8c0b9c06f03010596121809f02020594045817282cb09b40b282e903060cb4621826d183617941b98c2a830717940c0d22f0c82101a0b9c26d245e19041748173242624dc20341738c820cb49098c3d1846305c3cf837282cb09b4917864104862ab42f682e9080e0cb46138c3f06e630620b1c163013e18fc037816502e60cc4497417382c6282431f809f0a5e1a3c11c416582c625dc04f806f0c7e14dc11c879b06e623dc220416396422a846248a0d0522498c983827082c30d242e6415f8c961a5a09ec10d09e2057c262813d01fa23dc09d816502d1057e0d384eb21e2446c0ea41518c9a0aac35341438ba61bd207ec48301fa4fda016c02d0c92163c11b814081fb050c1d08483102603f40f2802f024a196a07ed11b02a2049407e93ab05c2451a0a8c3a10906204c46a414389da1edc47b871f2292446c3848d7f010a097c51989a6808b011414d41418ac6248c2aa413f8b0217640614137a7e209ac26440d3881e1aa40694037861200da073c48b01cd04c69f984c482470b4c26240378e5a1bfc01b85ff006100de0e8872d026e04c40918e49006e2a8470a88350eca028c0a04037828644ac87d8131027e00dc5c7413f828644ac87d8131027e1cb40a1912b026e04c40918e491c2a20d402a8765170a37dc0518b7a82832a2c54b8df7150104fe5c98037154104de6c280a30262160439686fb026e048c366912b027e07446ba413f8d922e645fe8d210e0e0af4404413782621cb40a18e4922562e0c87d8037155904c639686fb0d6e0b3c0988143021a3462098c72d0286392469f8143024604c40e88d6e826313446fb8801104a0e3a091c72d0df61adc91c404b80962012029c0530c1103de093878b130a048c6a089850262023c8af80f702421dec2ab89f682630744096c2ad024f04340518e9f011d04768af81c3011d03de07b81c501de2bf407b84cf023a1b4426d8127025a00e41c8810d07d504b64eb82231385049e26d852b0246275c1118c8082470484368918e823b2bf407b8713024204742c189f70a560dc4855411d93e614ac694411b93ee14d467b40f7948e245491780f7245e4b6482f8cd104ee0e4401c8d4881ef14bc29284e309b231f496c8cb881eb225c64540f394c2328c14992ca805709cc01540e99f8e419409b8f9081cb4a9c6b540db8d92201a06cc63f12fd035e03786ea81ab1384620400b803a002a069c5330935033e2a088408197017456b40c985a20ba2062c58b1061011e3678046800f19a400340c188b6049a05ec709023102ee36487c6814b1c1c3f840a189aa1f1204dc6c9071102662938684812714cc32b40918a1200c2040c30120c901ee38481b7273d01c61ed847280d7457c174406785fe1bc2019c8010f7200ca030c65f0b0e359a02dc2b32071015687d8036809f0c2c248404b872e3eaa024d32b0be1011e36a8d46808b033c038404196d23baa01fc8e103e618c201dc0c706c900e60908e0c806f07ec00040358dbe4aa2019c47d043d00aea3d85b527ae1f9a010c53b1ba9005e2fd83f2802b3be410c9030802343ec000400b805204b2004c307005600a44464003909e0b3a000c00b00124004001900300023dec09d8ed102be00d406280108017400400a90050012002c09d8ed107a600047bd8035034612bc001900308960314010806709a21d348b180170262035407b4017a00200548028009001600dc09d8ed107a6000c80180011ef600d406280670e9645eca0685a50e9a47ac3c4844b004213642589007095e005c7ff8033034607541bf8e33024644ac01c8f491b7a35cc025841b0866489420093dd053a182c1e540398012068c001900300023dec636816b1f9900de8008015200a002c00480032006112c2b583cd008a0086001900300023dec01a80c50082019c7ff87550d5e11bc20d841f1b7a3d2200ac13f0011002e004813f001612bc0008021003a005447e4021895e00240d18015026200a401586a2802b0004898400b827600268008f9f0016002425a80ba8013002c0048f9f0006400c800801527be0544023401580023dec06b800320060dfc22580330fc21f946d490eb0802047422780db285a0b448038fcd1ffa1d246938e9480173e7c8008003200600047bd8ed1006a00540af800b27bd005676880091f3e400425784bd096a401c802815f0aea069c0008f7b006a000c801900106fe112c06280670e961d548bd87890d5e5034200801508e1005e0d380032006) (q (ReplayFast.packedGroup 6 0xd3c470855f1fc5037e3e68f8c80f30ca432c4075866204fa039c543055645d43e88228805300a4039886500ea035c367893b0da201bc377891911ee242426f8367125901d645b807310ca00a446686d30dd617b449a407380f223743dd807300ea2174097407992121ee403a80791aaa249203bd14d0016048a039c935005201cc0908189127d01ce47280730e6200a43848645126a09b461b82fb27de1c9c06f82a100ed01ce039894480ef00a403a8925125a368448c407391ca00a4039807701ae396c014826d115901de014867700e61b44367893b00ee23940188c3705f610bc48c40778052233445b941b128901ce4728187128a21943dc87bb105e00a40d0819d00ea01cc03b82fb27de02fc7a8921b1f9d068646e8029033a1f442918031005201d403c807700de0bec9f785e713360ccc19083250e2a1aac356859d0a42247206fc07500ee14f406f81d31d463f3a0c3c8e5030e00a40cec26d1269061e4728865105e24d431c819d034200a4037807500f201cc61b82fb057e4fbc0f98df90b3a24ec2bf86e30d8a03847ec8f61030e3e8a0d0c7090359038637180e1071600ba0cec07500e601dc61b82fb27de3a8c7a88fcf1f12061c8a141898f5e210c6cc40298052227c0ce8189065e23920c4c94900ea01e40398925089a11f4240890912321b74027412f91ee233202fc6c922d900a64a4819d038a00a48af88dd1176239451c8075119a0cd4a0487bb0f9a31ec45b40298312017c622914d005204bc36e84cd09164e6a097c18900e601e402f8c45229a3cdc0148f71123212f47b5405f80520624039805f016e02d422c8353034e04bc0d18df511d61c2420486230d8a06e40d0405f80be069e039818900ee00a47aa8e2b1bae37640d3892d11ca237449281b9064e14940e392df126a0bb44a2405f80520624039909900be1b740d0c6df0db624ec23f81a7036d017e02f8db7025e37d447581a30e123c7a097c18900ea01cc79f88e511ba0cd446682ff1e79017e84c818923561c24896812f0a861db40d0805f032104be014818900e64df482787bf025e45340dc8919034e379c79c8f6d1ed212e4496807911d2239447c88dd124a0c9c21280ac825f00a40c4807500e63d147a0812f034f24644968549124904be03a807309de06cc09791971e7e17dc3af4029834e062446f90e100f201cc6f18c4502e237d48b280290d8a1594039807900ee3d4c05b845b048224ec5a082111e9506260c48e17011a06fc39488b1245e01d403c8073124a23e44848d5510321d3c0e48429073224d20e4c63f1269071e8fe910d00ea01e403b852111ba2394356934e8313062439481bf925a023447c8467128906e68a686dd1f1e13343df80b511d506260c48111035a09720dbcf4f1eea16d47b641ad80f201cc03b8e17035a37640d18de2835b488470b4091812200da0d1d1cb037d06764a4819b892e00da0c2c1392261060e79983f105e105ce34f92711152283c31f878c82d300c4044c33b08d1007e2b5809f00de05cc68c8c4b12a21bbc43293ef100203c482a8d5880371b9c083801f02d2118408386e704da040400d8183013e0ba409e81a3145205a42f5801f0c7e0e447cc81850dd5006e00f863f02ca027c0c1810705d20224570839511162c4400d873e8113007c0b281072701007e0b282e915f6041c3738169013e060c044809f0dce041c0c1826d05d204f408081a314520674271801f280e192442580b10a2615543288227035a07b460d819b178a51145b7419b8306027c2a08101022209b4373819a835b30445df944516cd068e2438485005a0224017419d84da060c2f582e90dce04f47cc86eb10d61d6465d8b6b033a16ec534419d84da027c080818305d21b9c2a08111199e066e00d873483070ba40c18cd505d2060c684810718b648bc31f8ae301ab17ac06a4183820e060c0cd83730bda17ac530419b820e0ba4632818309be17ac4b483970dde1aa4432882f0b3d060e0c1810705d2066c62a8b65033a2ef416c8a62833b138c1748b65020232bc0ce846b1965067699a881f1779066e0ce85eb033506760838ae2833718fc27183950dde0616432882f0309060e08382e904da060c0cd8c0f08c230020cdc2e904da306c1b985eb15c5060e083826d0dce30a491782e9182609246848c050c7e17ac62041078306041c0ce82e904da306c136818f1855041e136818305d2040404f81650336041c568419b833a060c1368165033623ec567419d84da059c0c182e90202027c0b28acd1822041c6168c1d14960dca0c1c1650306067458c4183813e04040c182e9020e068c04f818305d205940d68541036e044c84e41b78752417a0d6c1591b422c320d1c167033a0594585419d8306066e08082e9020e027a0cac32721264f3424e87bc8307059c17481830bda065421e8a651d7a219440082e90bda48bc363889503360c9c30a85991146298a0cdc2e90bda28f20cac5e50bda175491786c70c7e06540c78d090fbe21940cd8a910c29066e1938a3e832b29d431f922f02021b9c3638399032a2904193862506ea1dfc2a984df1a0a424c7978d30832b1c1c5ef418f8da2072426a8dba8307059c0c1922f05d21b1c71886eb10ca20040c7843d032a1c1c9b68b71196e32fc451847b038d06561748bcc831f18fc1b68bf30732) (ReplayFast.packedGroup 6 0x1b1204ac6df057e00c404a925b05e5025636f81850df500ae36f803100560acc394920d006a00c4159868d22de0afc0c1402b80a200c407180510062037c36f8035057e0b4401582f51f42215414281970b4a0d4c9d19031204e064c81684bd023d00ae028861f0062037c41980950536245c36f82bf05d606bc43e80011b6e0a2480981d901d240c41689027058a00ac449837b204903a6352803481c71bc407940df8dbe0afc4a382f080af302c4e38557193901260288c950d920c7401884a114c2053402482390e15012602882da806b0124074803508e60bf415f82cf01f6013447b80e30dc601440248ca301d200d48af8a61006239d480e90651dee037c12181f30ed2015c81782991816225c08c8c0280af49447b280571c99038e02480e9006a0bf40288a61057e00c49cc8a5d203a037c0fa82cf075603ec05886490c6a1eac89940df856603cc817404980a2037c9cc8c7d01d200d417e88f701c64194633872f037a0eac322905b009212c483440e381d200d415140df81d200d417e82bf0dc60b3c02680fb01be225c085805122be01bc4e388f718e214d40188c0b065e0bf415f82cf009a03c40a681f308d232541f18c85193a11f43198cd912f6318c48f8c6701c61cea06fc8f705fa0afc16786e301d200d40188e7520ca037c0f983bf0ed238b4829810f26062242087cc6701ee170c08740df85fa407415f82cf009a037a085c1dd0b95037e371805114c20afc01881dd01bd03a617e82bf09ed037e8998dff05e1014617e80510c36014415f8031012a003406f9131026a052c9078605079d037e15f8833050d014617e80df022e0afc02889db05363a7c078810d0272213436f86e30c0a0a8c82d8ef707a603a2083c20d1299037e01882fd01be1b7c3718107106602543028464820f0bf417780df0dc61b7c302859681bf3e5c17e82bf05ea0a140188c9680071b042c4800281ab348c50a809917fd018e0fa81f3111901862538912809f4c54444401d809e04346f44009803a002201cc7292439006600c8d61007214b461c80191ac200e40308d5280732a3c5c580191ac200e4643830b108e061a01dc50f006d006600c803b161a05946a9403b80c61b4c5c5806f1e121a8400c8d4f0072321c07e8d5319fe48bc01d84df18721bbc9f78e8310c9018e00c8d4f151e00e46438d5302ca17b40838b0d0dd60afc432882f0f5e357438480631abe18e470a90ab1ab215fc35486e30d8a07cc6d68cff245e00ec26f8c3911a2392a031c0191aa605945868a8f0bda20bc3d78d5d0072321c03181f501aa00e46438ccb053e18fc9098d5881ab07cc324810b0a7e0e9459740638032354c0b28b0d0072321c0838a8f0bda33fc01d80d9187205a4665401981be2a3c06a8d5f0be630e414c83711cb621ac3cb822500c61b9c01c8c871aa600647088cff072213fc0be83f481bf354c54780d51abe17cc1b8863904da4fbc06b90ab01e221942c1882f1002357462f8ccb0146034c67f40d5951e354c2f683710dce00e464380df187200643758cff10ca088c4178ccb0c7e035206fca8f1aa617b41b8826d01ae219441787af01aa357431f8c5f1995035601c8c871bf21ebc6ac889d1ab900e66a98039078a00c461c801919fe035447b8b8a81ab354c01c8d6101770b44025c337003500e601c86db0d2602ec286804a817700e436d80bb0616208205dc039096e012e6af846b1a9d00e602583c50c0602ec01c8b8a8177354c1818c3900c300ec3868cfe8097354c6ac8a8f0e5200e45c58a670fe61b649178d2d19fe012c8c54039951e35640fd82d100d500660528039003100ee052801900c200e66b0803b199618fc1cc818f01aa484c6968c871ab216346ae812100720dcc1c140618176018464340bb803217fc90c406180322a3c05283970bde02ec06f88050e8a38242cf8d5d0b0201846ac40dfa31613f469640bb8e5212dc8978d59171607ec035c30b002100ee20d80a5003219dc49082e900de01ac500832f151e00ec6a783830e5e14ec375939510ca19c40ad8633161a04446ae403b80520cbc26f86ef1d4e21b443787770f024ecc01d8365088e067c1468087045a06042ac40a5891e03bc0e2922e8033123c00c8d61014a03bc0359252814b357c00c8d610bca18e405d8ccb014a280419784068177357c00c8d610bca18e41cc818906d9029600c806b1ac100669ca8d5f151e17a431c848f014a357400c8a0101de0cbc33885ad10a2321c97086530616211c6ac40199abe2a3c2f480a51aba160c14c80bb0c72123c06f922f0e562f9410e8b0d2146098c00c88370ef2089206fcd5f151e17a40528d5d0312477a052cd5f01761c2432380a514024d346a7846b01be321a0c4c32717c9037e32385a9067a223a052cd5f151e0a6431c86c90a6a2f940528b8b14ce4a3c6a740bb9abe332c91a80df14020cbc0c48c87151e17a49ca8467017648dc6a741899996118c6af40df9996357c06f8463190d037e1ac818901be2c320c4cd5f151e17a414c8ccb0732214c2338d4f1c821bdc16b40df98722a3c14882430566357c0c48d4f0616396472b80df140204148af8a3517ca2e2c19a902281bf18f4a1b80de83132a3c1858a6710422e2c36d818780aa3562097c3070021048e07e8123007e0c7a091c15d01fa028c08688f726de))) (q (ReplayFast.packedGroup 6 0x12c8af868e80ef506c43282d1013e006c08c80c9179a01dc0c584ff02bd01de4b385e512d901b64c2805381da021c0c080ed014e060c0c382f706d606ec0be816701da04ac03784af00a602047d8902b0b7e415c03b90671fb609a4229946a80a7082c173812b0dca014c0b9806b098a116c09b806d07de37740ab83a716fd061e09580232349060e27d8130814f03b40538567192e0f0a0c0c2fd01d905f69cc80ec82d7137c2b841679c7603b605380ed03a2041e04f811481db029c076809f0232037407e810716da028c0b141078146040a076c0a7013e35a4053811909f603b40838307001206ec04f8d13013e137c00c816b1fb628340ae8bf081db027c1ac8114814f1b9c0da81c50382070c8af8119011e1c240b3817d0c8e127c215833d02de03b4053887082cf04640b38c4882fb070c8af8119038a059c047911b038206d40c182c30da6061c0c087cf10ce05f43754187864e28b45f541838386457c08c81c502ce13ec047945f10de1e040c0832728c60d8c1a78d6917862914145904308ce053c5f781ff0b1a43ea0c0d46306bd05f62e883d50bc105ce267893c82d3134c035405585a201546c8415f82264ca447188c082b315cc2bc805d22e905463648848811b02342a18c53020a457c0c88b9b02b21eb45ff414d942a00646298bff02ba1eb45cd8089000503560188d8700c60354319833b1b2903560dd800902d6006450a8bff02ba00c4031839f1faa0374691847d0d96035439c8495063e13ec7ed414b84d209cc110414984fe0fbc03541399a7e2a1c532846d14e904c60018118825f0afc61b82fb03ba483a096c9590dd5047e31c87f482371b4c5a941198096045e0188c49022e00c4373808f00e21e0c5c94117864e2fc208ac103172501c62e88070821f0e5c035410b8e660de206ec10d217100a62238028817f0bfc4238002805f489c2e1400f83e630dc004802f001e4fbc00180bf073e05140a483ee801f0bec9f78c37001e161c05880dd14ed003e004862f0e12003c3988db5055638bc4139174801f18bc08581f3021e4dcc0018c37005e0cec17d83490a5a4fbc007863b0c02387c0a29132821f18bc08581f3186e00bc1a58413039a241a085c2fb27de30dc14e8703021608244cd410b967202c205fc0bf02a2338a084c11513a5041e04f8c4882070b4404f8c4905a2027c0818aa105b22fc2081c2d1013e250c0478103020e16cc1689335044e518c5f891352125041e168809f1af9040e36982d1013e1bac43787810206250ca31835c82071b4c168809f0dd621943dd808f154235f414c8d85266a089c8498bf081e707ec09740e9a1a6000a071c95b1045035e6c086531b09032e1c3861480d701ac06580d70e560c2c28686fb0db6326a06bc0030062303407180cb0db61a4c06b8c950d9229845b18ca3053218e4a118bba80bf43cc3c0805e81af035c91740e380d6326a06fc6c90c8206c2035c5a5000629845b181fb000601ac06540d7803a032e652800315c5031613380c70051029e152832280a7138402940958e0a14ac30a4057845e1a6201ac00b10ca1b1c9ca8614801701bc005803501ae1b446a2805722be046c69e86391fae101a02bc06f0dde002c07b80d70d9e1b4469f8587006a351438486cd057e1b1400c8d3d014618e48f788e31616059419684070a5607144fb400b91ee002a029c4e31a11002e03786ef099e015c03786ef00a6133c00588da80a701bc37786e700a6021e1b3939880a751740b28051a64e012201ac05103a200d2028c03500de1bbc06b86cf0da2014407b8d3f113a000a028c03501ae01bc02887090c8a021c00180531bde00643678d7d0c8a1cbc34e869f1a32071429388a902e614ec48081cf0d2e1a5415280c31645021e01a872f00de1bbc2678e2d0b0e197c095805702623674003815f1b7e1f7202bc489224d014e0de803480a3000c028803500de1bbc2678e3b0bf6032c2ad932f0aba041c1a9941f15560b7c86b8489272d014606b86cf1afa362c5fb863301ae1b3c03780351afa1bbc26786a10d3a1b1c00c81c502e6283c2a68d9c806b01bc377803501ee035c36786d10d9a245469f85fb0b8100d647b8034809335a4022c165163100d603786ef099e035c36786e718ea254409585fb018a478444d402b86020a82014c029010d00367cd92c510222b72001c2fd0f4a00d40018605006a00ac0f0800d0536011415f86e30b7a1b142ca93750dc60afc015800d053600d40f085bd0d8a16540ee80350056065c02280030ba201442098c9518fa329453586d12622327a022c02b000600d415f80450c0a07cc0fa800d0b7a0a6c08c4045a2624b94015c2f722be0afc01a8003008a181490786e305e206bc01580311bfe36dc1a982890c1243d4029815f009101168988051000604342888c67021100ae00180350ba2014453082bf00620b3c0268c950c0a18240f986e3241e0bc406e8045035e00bc125889707c64c0c6d685cf026a04e48af868b29060b949bd805d025a015a001c2bf0dbe00ac167809505e200c40f982f5035e00d423b860300061ffc8eb40958056003414d8035032e07cc15f82cf009a1b7c02880950e4643d439486f30206180c2de843f023203841d881090abe18dc2bd8280812b003414d82bf0dbe00d404a80b3014e02d471b85bd0562) (q (ReplayFast.packedGroup 6 0x645c0806c806b04c406e801f0c8e00cc02985870dc61c243628065006a187c246406582620374917801f0066014c2c386e30e121b1423c800b10ca1ee4009801902f20ecc28e83f700c9011659088171b0900ce00f803300ee1924022813080ef007c2c386e30e121b1432480ff00ee2f84334823500660bf40e782b080ef007c38481f3077d00ce00f80530b0e1b8c38486c508f2002c0198077245e21943dc801300320ecc28e83f71c5a35a4040ccdf08ce361203bc5870dc61c2447186c480db0ecc28e4033803e014c32485870dc61c243628479001621b43bb88650f72004c373813111c600cc917895b00320ecc28e83f71c5a127c6b493b31419012e2c380a9016608d41d1401f80260474506801f00262c846c0804b00ee120c08e87d50d8e0064036809719be270403e83fb0262105c7b084ed059a07a4254406d811e01b4025801f01ba020408c408f8a56006203bc07702610206005886700261f5436381f90c1901de07b806d0096007c08e89c100261f5409080dd15ea2bbc04b8019082e36045908d6919be13fc7b7406d8096007c08e801301462712025c01f023a004c4b281210026012c03b87d5002601b49b64077823a004c478404b803e004c0fc401f823a04840098a0d003e012c689853500a603dc69e86d10dd22194400944701e23a7c0e8808e8097007c012c03f0261007e0938121002635a468984df0dde21b43bb80191ba6014c69e401b9542004e009804b0036007c03b80810049007e00d801f0232499c04f40818146006a03bc02d1b590096047801f91ee006e009801f0202006c04f870911862434012801f013e004c080801b0e12230c0258ce9004a012c00f826d00ee02ec5a340778c72009400f80130202182c025824316e21b4c375886510c621bc41787bb0f621e045e68df90329009600f826d00ee00942998081118e0c9c08d80a10dd5009603b801f013e004c080801b0e12230c486801f04da30ac19386c7025a219c0124077803e027c009810100361c24461809d166a2f5c03b8a3e813b007c04e80a10dd61b4c5a140a181b2219204ec01f0103027c009810100361c24461890c803f007c040800b10ca01bc02580d91799007e040800b10ca2004417806f003e027446880d2813b004c04e87090c92007c050808100162194400804b00261b1c18093ef22be0a84078800f288e22d2050c5231b1248ba00fc707003e002c432804b0d8e258c05083270c2a457c66440a1803e0204037804b18a2306c0bd80530ef50276025808100162194417806f0f5e002c432882f00de09146724081809632dc8af800b10ce1b1c0408025804a0062040c04b002607cc0fa801f023e01bc0058865105e168c1c8859d0afe37e43d78717173e25c404093ef05f61c2432480e10aaa095445f401f803e457c04e80a10c7e002c43386c700322e7c17c40a1813a012c65b409da2be01bc0058865105e1ebc00f804b048a04c41e28677001621944008c1b11ea339466489dd0056335444e8e9f273203c4a238cbe80570cbc437878110da1ddc26f93b306be0d94223819f0189007e025802b00260aac1ac864d00162194417806f27de0bec4a984bf053a46049ee818d02b2003c6848df9003d00ae00982ab0c9a002c4328801105e01bc02593ef05f6254c07884bf053a46049ee8523031a511c007802b1bf234fa02bc29b0b85012e174806f0016219441780130f5e3a7c07881f303ea012c09880dd013a03dc432880100ae006204ec9ef0256226a040cbd513d242bc68d40579caa3472025c13100260224174404588d200d629d840b013900ce15f86e30b0e1c2436280dd27de0cec86d40298a4a137c0194013802601140148035164e1914384826d00162194417806f02624fbc61b82fb1b6a05bc07885230cbe2c8c1508df916160e1c05080dd16090116014826d00162194417806f0f5d004e014826d00162194417806f0f5e011431c8035005209b40058865105e01bc1688c3705f6500c0fb8ea31c2a168c00081d700ae012c3ca92870026405a025c00b10ca20bc70a886b06a21e5c03782d10406081c147814b2345011601a802904da4fbc07882fb00de457c4b980a3160214d415080a1160d00d601481d102c900a601481650ad60112014c03500961b9c36381310ac22b14040856b0036002c432886d10de16e43bb878115ba2bec06e922f01b61854014862f0bea2c94384849e8103011458c4035810200d42b58165158a020401a856b02ca25dc04080350ad6058c098809f001621bc3c0886d0eee059433b804b15ba00a629883c511724d9c511836506be0374146829706722c14014816a812b1504089873c8103457c0808687003501160e28035808a027c0258131006a0374040946900162194363809500310206098803501ba020431f810881031b1c025809f0016219c01a813101ba029c4ee4035813e002c432882f00de00649ca8081006a03343d78c4c819b14ac005886500961b1c0ad8bb7012902069ca809f0016219402580ef248a25da01ac0190262027c0058865105e012c01a8081113a0c4a01ac0190a564e54098809f001621943dc88670096056c0a88035158a0e1c5958b0502ba14ec397847d1aaa147c1fb85471102164c06640818e82020461540c9868a00d2053c2f90031020629380348097) (ReplayFast.packedGroup 6 0x21c00788f3095503be00c8c33010e014c07a808f0116006c077800e81eb30cc0e2803d245e021c029806f064e1fb205dc13f0141021e043802d011b18fc05e4087810e03d402a80bd0c66002c04680ba81eb02f43208006810f00d431c80bc80bb29c469f404f803a013c043813c809f017422f810d009d021e018805d821a017404385fb0201017600e80bd0142160406e80fd00ba120c05180f507224fda07ac5a1106e1e04022800724c600f2043c10d01ea13b400c8705003a120c994808f1b860e4407e80dd010e028c0448101017a050c050410189da370438f8dc3075223dc2418c6b1cc903d62768dc10e3e00742418dc3075213ac47b8601236e39943708129024a159405b8f9501e903fe31980bb001503de29390b081e700d4233801e81df057406040ed803e1524012406b878e01aa075c3d100d5038e1e9806a81c317bc03540db877201aa06cc4d700d5035626e806a819b1b241c940cb84b6452a064c067040903162ee82ae81831c1c56140af8006014a047c08f001d02ae005806b0c9e02843978177017a4844328868b0b6e09e441c40738ba20e4437a4069803e00f443a800e80ab00c402a800b00d206ec1ec406980aa002c3e882ab0e62193434b80ab104d015602a807301821cc4118897d06d207ac30893ef057e04cc17a8069015d03064be82ab0e62193434b860b0cea08c202ad175017a194432682ab0e621a6c2e881c3039a29ec113861c800b001402a40bd800a361a046c005011902ee002814c815f001406a40a9800a20aa053c005024502860028d90813f001410d409d800a1172045c0050c85022600283de810f00143034081800a10c203bc00503dd01be0028d1e80db00144164065800a3caa02ec005163d014e002936e80a30014841404b800a34da024c005152901160028aae8087001458b403d800a314a01ac0051b2d00b60028cea805700145ff4025800a351a00fc0051aed006e0028b9a80270014691400f800a2852006c0051511002e0028d94800f2cb4002c01b002600146be8fdd10c61ec45f8800722be2e4c0fd8a5b00220c1ca3140078056002c0068007001e007c04f86490e121b9c39a872711ee1512005c02d001e00ac00286e70c02004c00680070016219403781310d8e250c1ab8615068a009404382fd0a162614832402d801a004c348400f80260034003800b10ce007c3638357001e18bc32489650d221832007c007003e30dc006800f0c3e270475180b10281003e00f80070026003400588650e12003c01a8ded137e00b201ac0130016219492f802d80261b1c506876317e100ae003800b10ca007c38480130d8e1914016802b001e36d450688a517e100ae00382fd005a00d40028131003e191439783f103e6001c15f81f5005602f489886450a1603ec01e85e304a201fa01ec0c100b900d6006802d000e07d400f8645001621943dc806f000a1c24009925f00320bf447b93991d3e03ec2a283b30abe1d0c83483f702a60a9a019c1350f3100b6016800d013e007c32287091b6a148c00680070016219400986c712ca0d5c065402d803e191400680070262270402181410b1e20ea015c0eb14ee06bc799400d803e1c2400685c302620034003801f00563a7c0fa80fb03e609d43e9884f04aa10da015c00d0cee04c406e841b000e002c43287b9078a001400f80131a2624cc5068049005631249cc8c37001200f475187d2805326849f7400d8262001c00f80890262037400f8647000e002c433806f000a1c2400986e7005a0c44159800d11e218047338028805b04c406e80070016219c91780190e0a00a600986c71b0a2c8442d8a0c800f001400d8013172635f40798102800b00d400280290066007c00380810091001e00984350116040c0b18b6c800b00a40098033022e007c00d86e701ba001c01a80e328be219443587b906a200f400286511c5a00b201ed22f07ee00641d98742806b00cc00981d1038a0452003c0130066045c00f80070c8e00a437083170cd600d429d84f302161df408340358052004c019811701ba00d40098050806b007c32380290dc2004c0198117062e19442c6801b28be21ac1a8802d8b660112014c0130066045c1e2801f0e12006c016803501ba0c3c0258bf1172635a4689941b10ca1ee401e801900521e8c0ae8a0c807b1ee440084df0836182c00980190a9600a443b9055141a00f40ae839c8097004c0198117005a007c10b8d84806b0064009801f0066045c016821706ae36145f88cdf0b663cc429485070656070c506402d8096007c0098033022e0a7c016806500a6518c01a801303e2090c2d2860b0b921744375886f0f02218c3d888650f76004c6c28bf1189206545c940658b0e358c107866b1165014e009803328c6007c2c391d1006b194401a404b8066004c00f81170e121b9c083943f009625d439a404b8096001c3be40358036004c6c28bf1189216cc7988327015d00ce15f803300a600d4032834500da01dc1598013094a0272040c0130101027e009816319bd0276009915f05fa058c4e2925f1cb232f48a28ccc80ef01b4019803500ca0d14029806f00260d5c8af80a3195a25944ad936c80db07440328033006a457c00989c50d220322032c03500a6007c032889d0261019637185870e121b1471683f708f2002c43287b90026)))) (q (q (ReplayFast.packedGroup 6 0x5a44829056802f001400d800f0a1a007c80e834f002d007e002801f10421adc8c3401f800a007c00d8039001e208436d90fb0d661ac4012802b0002010432e82590996387c0108563082900ae00280390e22009400c870507ee208435b8df10ba21b6c00e84f50f6600b4015853b0c761c3c09c861909021d9c290895f02ba2922015c0050e22007c01280190e0a208436d84f50ba21adc358850d003a1cac017802b21460b3c088813902664b0c07c402b800a1cac00d8821005e00e4556801d0f66006438286b71be200b43588dab0c2a1f34511836114a50096002803910421adc6f886db003a00940178019005a00aa017c70f000900b6293852b12ad00ae3828aad154203345534025800a007c00d8039001e208436d90fb0d6e1ac439580012082010412c8727059e295c2b993510031007e007834f0037024400240179dd6410c071903e8027027c822400f94ce0012006ca8b0a922a5a005c68909850026a3185d925d5001e00e8005801600b405e863f001a003c003801f011e004c04586c900de00ac002804f004a184c886856d0031001e006800f0026022c04780bd001600b431f80310d9201bc01586190fda1d84004800700fa093418c817e80130024002801b001a00c4009808b017a1b24005802d0c7e023c15d806f22a20e843f68333002e2e8200dc00d001600d2006c00b000a006c004c013000a013c017801901da157c004800c805f00f4017872f000a14e4280857c807b002c017872f000a14e40098003069e01ec877803d0086002402291651fc2043404b8f8b1ece05d40074045a77a0012017c00b038a00d2005c005009e002c0228018801b000c021834f20dd002e006800b000a0374017400d8026001406e800c805f002402184730c1241c200bc08508ae19e2005c00501ba005c00580d100ad002e002853f0e5e14048a781cf01ba002c186864f00960024009804f059600bc05c86670142011c0554017800a013c2808d9d0a7e1cbc8a7800b061a193c02580090026051c0a793b7035210146c685690876032c165400b8096004c044808f000a037405e810d277a06a41c880490016005c280853f00a10126002850101ba000c03880530e5e0124302891a80a70024009806d0c12016a028c64b1b3a073c6c688a68097071400c8005009e0116076855f01ba010c004801320de0036001834e801300240038005001a15040f98dad0402003400280130086000c1a78155038251340f98dad01d63734775401b8a0a057a004c005009e0024050801b00490026002800d048624442a08009000600f402286b50d761afc2e2860902a6192c2e7927d03b901166e68004807b0254002401b801a090c06d80098c3e0022006c02b001a00b4007804b00360114002803d00322e840b680a6807b004c00280bd0d9201bc046803d00d1012e006801b008a004c03780bd0d920234002804300060d3c03d8ba100d1011600680358062004c0458081011e001401a803d91ee014a01ac01300de02f43648065216d00c6009803c803700340078007005a004c01e80bd0d924e54127829100890036047801300360224018800d000e004c00280dd017a00f401a829506ba01ac3c0809a801b006c003801b001a002c9ca80bd0b06004c044800501ba023c02280e1018500360098089000a037404780bd009e012c00380510142036c89f800c80a302f432086c9000a013c716804907ee006407680ad09020092025c79d272a004c044808f017a1b244e7800680931cbc009865f0b0e36fc882802e8087004c057401b805600c400280dd0006006c0078013011602f436480ff011e03040ae80188063004c00280dd015d005e23990a88027028c0024009800a03740678094800b011400280090bd202f2004c031002e006c0228009000e001405e8013018a0282009c009017a004c3658045000a001c14980a5010e01bc0158329043a002c2c3867b017a194405280871bf602748734017808a004c36580050012001c14980ef010e4fbc61b80f10062194405e8ea303ee079c037802b065208740058dfb002e00b2018c009000a004c3658045000e02940378079005500a605991208013002401680050cee040407940178a66183c30687451006034a004cc330012021c015800f002601bc195801701ea006200bc009001e0fdc00c801301de00ac0188087013203c41838063059e0e7c2064009838603ba002c045006a03dc08080170012006c0778731002e1cdc018800508462cfa004c0170012001400d4009801203bc39880170e6e00c421189130bf601544e081c30356198c99a841900a23f3c80d90190a32006200bc009245e03bc0188055002e02a43d4915f050602f4a018029039a0cc40b0806f084602ea00bc00901de4fbc078922f006201540398d0900860124025847b017a500c0148017093101ce009800901de4fbc078803100aa001c02280251bee02f4a018029002f20141a58745227e02840978423045600ca004c0ef00aa0aa40e18077017a00c427d800900de48bc04389c1002e1b0c35e86b701fa0b2470180a10b02140c1fa401781de00c402a81c3059e01dc27d806f028a02f491780ef0062021c00b83f3029201cc050410183a203ba07ec5fb179503de18380ee81eb057407b40a5814a004a077c02b01de457c07780191866) (q (ReplayFast.packedGroup 5 0x19c556801700122a8431c890f14a62a4c3f6401b800a002c15f86df255e443c0f0813305e9006600280bf00150046008800b0006003c91785310a5e4fd406e89548023003c54b400b8042002a006c00f01ca10e4268902b18960a646c7400b800a004401c8005003e003400d8d3f0032004400580090046009400e850f20860ae4268902318560a6468b4025800a00ec0084023800a007c00680190016004401d800f1ada002461e82990572408a00dc0190016007c10a80010022001497384f92226002415c804102760514011911c8033007c553800d801a00464228009203a0092006c0050016169410a80010012003488992e70022447c6f093d0802300140069113069e1694006801100160854000800927a100460028e810e364b9c27c91130dba12bc00582150002016400484cb0ce602d42538459208641048229023234e15bc063826501ce06640b88fd2801b00142d2800b0012004400c80372456003433984a708b6020a006c0190022001401b800b0b4a08540008009001e4f4433780610019004600285a50022143c002800b0012003c01b922b0ce634e4253845b208a15bc82140198a1e0012008c0050016169410a800100124f442878005006e06941aa400d8002009c86284b311ad002e00c8005016e02cc004800f0aca006c00f8021208a004400686dd00150046008801f800a007c0048847203a0d3c012ceeb01d640fa006c00d03f6017200dc00500361b7405980b7001e1594005c4fd004a04140054025800a003c8898566803702cc05b800f0aca002400d904500430d3c00fc19b00090026002819b0011006e6a68b8e802f14b40024009800a00240018847000a002415f83330dbe003c178915f0ace38da004c005003a518c0049451021e005ca27800f0b4e036491788a31002209400c80d91ba5005e0028009001e169c027945101aa005c27e80eb20ad005e0028009009e514400785a701aa407427e8ef280130014a3192eb001e00242fe85ff172a005ca27804f245e00440fd8b4316a62e64383832700bd005e00280090bfa2e542ff92eb001e169c00e850f28a2134487d800103f6005c8158b5305322e6200bc005172a43ec28784cb004d002600292e3289e003c2d38009003a143ca2884d120c900260028009108e2e52007c005003e003c37b90fb0a1248ac00b801b25d62e54a31800103f60084a30893116a62e6489f88370f0243ca010c005001e006c00b801f0dee2e5497590fb000207ec70c94630b0213d4a27872b0a121bec35b86b10ba2428c16780f1007e514423d809316e1007e0028017001e006c27a944f003a143441094510db6) (ReplayFast.packedGroup 3 0x19c15f86df0b4a0324390801f255e013407d80b104120bd417881af0ffe008600580171b6e01fa00fc0050b4a002c00182bf0dbe007c287912f0e364abc2c8802103e6018c449838d0046009617a81350291008e00285a50016019c3368011002e002472193731c7a0b0480a904120920a6430b8c4c8043001400580030b4a004400f92af009a0c148af80670cda003c003922f002e0afc36f80090566077417a8001006604d41cd80150526035c72c80df00ea26da00fc00b000e002400280671ab6005c1bb915f18a2284c7908874803b0014005800325c617f49cc4011800a002c15f8df1000a002c00387b30022))) (q (ReplayFast.packedGroup 2 0x1c6c95780fb1126000c28780248003001400f801d000e002c00180090002006469f88550a1e410c2688d188003001400582bf0dbe0bd4000818501d10006002800b057e1b7c17882f5035e000400e8011000e005c00180671a7e03243ff92690a1e0b1c39092af009a04d4010800d0029007e002800b002e) (q (ReplayFast.packedGroup 1 0x400e800b00060afc36f8009001e032438d850f255e03ec00d81f31126001c42a8e37208640fc81e80290025001e002800b0dbe0afc00d81f30192) (ReplayFast.packedGroup 0 0x2830b000a002c0018847000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37901 : (runProg 6 (evenMask 217) (s37901,get4 s37901 0) p37901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h69 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h114 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s37901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R (R Z7590 u28 28) u99 99),(R u1 Z3 1)⟩,⟨Z940,(R (R (R Z5035 u63 63) u109 109) u127 127),Z940,Z940⟩,⟨Z1894,Z5588,Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u114 114),Z6184,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨Z269,Z3879,(R Z7829 u99 99),Z269⟩,⟨(R u71 Z1169 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5683 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u40 Z2888 40),Z6592,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z473,Z4570,Z473,Z473⟩,⟨(R u76 Z1426 76),Z5274,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2281 76),(R Z5768 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3124,Z6857,Z3124,Z3124⟩⟩,⟨⟨(R u80 Z679 80),Z4956,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1674 1),(R Z5475 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,Z7124,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,Z7683,(R u65 Z23 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5071 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1931,(R Z5611 u114 114),Z1931,Z1931⟩,⟨Z2761,Z6264,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1207,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1207,Z1207⟩,⟨Z2175,Z5705,Z2175,Z2175⟩,⟨(R u57 Z2940 57),Z6700,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,(R (R (R Z4645 u63 63) u109 109) u127 127),Z519,Z519⟩,⟨Z1471,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1471,Z1471⟩,⟨Z2320,(R (R Z5787 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u126 Z3201 126),Z6890,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4979,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1740,(R (R Z5515 u93 93) u114 114),Z1740,Z1740⟩,⟨(R Z2585 u18 18),(R Z5914 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3525,(R Z7238 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R Z7735 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z5106 u84 84) u93 93),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R u62 Z2790 62),Z6448,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4334,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5231 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2222,(R Z5725 u109 109),Z2222,Z2222⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4722,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1574,(R Z5427 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2393 126),(R (R Z5813 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,Z6924,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4996 u114 114),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1790,(R (R Z5534 u93 93) u109 109),Z1790,Z1790⟩,⟨Z2652,Z6008,Z2652,Z2652⟩,⟨Z3596,(R Z7274 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R Z7757 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1129,Z1129⟩,⟨(R u40 Z2041 40),Z5660,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2854,(R Z6508 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4459,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨Z2256,(R (R Z5746 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u121 Z3058 121),(R Z6829 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,Z4922,Z620,Z620⟩,⟨(R (R Z1630 u16 16) u64 64),Z5452,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2449 u109 109),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5013 u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u40 Z1836 40),(R (R Z5562 u93 93) u109 109),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2675,(R Z6076 u99 99),Z2675,Z2675⟩,⟨Z3644,(R Z7363 u99 99),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7595 u28 28),(R u1 Z7 1)⟩,⟨Z954,(R (R Z5041 u63 63) u127 127),Z954,Z954⟩,⟨Z1900,Z5593,Z1900,Z1900⟩,⟨(R (R Z2718 u84 84) u114 114),Z6200,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩⟩,⟨⟨Z290,Z3931,Z290,Z290⟩,⟨(R u71 Z1175 71),(R Z5163 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5689,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2909,Z6616,Z2909,Z2909⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4587 u63 63) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1433 90),Z5283,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2285,(R (R Z5773 u63 63) u127 127),Z2285,Z2285⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6865 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z687,(R Z4960 u114 114),Z687,Z687⟩,⟨(R u65 Z1695 65),(R (R Z5482 u109 109) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z5863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,(R Z7135 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z1032,(R Z5091 u84 84),Z1032,Z1032⟩,⟨Z1949,Z5615,Z1949,Z1949⟩,⟨Z2769,Z6284,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z321 71),(R Z4162 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1222,Z1222⟩,⟨(R Z2186 u122 122),(R Z5709 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4666,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1509 62),Z5310,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2356 62),(R Z5792 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3301 126),(R Z6894 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4983 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1753,Z1753⟩,⟨Z2620,Z5942,Z2620,Z2620⟩,⟨Z3545,Z7244,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3821,(R Z7740 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1080,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1080,Z1080⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z2807 126),Z6464,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4365 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5236,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2239 u99 99),(R Z5730 u109 109),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6772 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4731 u63 63) u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1584,Z5433,Z1584,Z1584⟩,⟨Z2402,(R (R Z5817 u109 109) u114 114),Z2402,Z2402⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5001 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1820,(R Z5539 u93 93),Z1820,Z1820⟩,⟨(R Z2662 u99 99),Z6028,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3613,Z7289,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3861,(R Z7766 u28 28),Z164⟩,⟨(R u7 Z1139 7),(R Z5141 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2046 40),(R Z5664 u109 109),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2863,Z6528,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),(R Z4523 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5256,Z1381,Z1381⟩,⟨(R Z2268 u12 12),(R (R Z5751 u63 63) u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3092 u64 64),Z6838,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4926,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u80 Z1638 80),(R Z5456 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R (R Z5842 u63 63) u114 114) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3390,Z7013,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z5017,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R Z5568 u93 93),Z1860,Z1860⟩,⟨Z2679,Z6092,Z2679,Z2679⟩,⟨Z3651,Z7393,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,Z7627,(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5053 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5599,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2726,Z6224,Z2726,Z2726⟩⟩,⟨⟨(R Z295 u69 69),Z4078,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1193,(R (R Z5172 u84 84) u114 114),Z1193,Z1193⟩,⟨Z2147,(R Z5695 u114 114),Z2147,Z2147⟩,⟨(R Z2925 u104 104),(R Z6640 u99 99),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z484,Z4602,Z484,Z484⟩,⟨Z1450,Z5293,Z1450,Z1450⟩,⟨Z2289,(R Z5777 u114 114),Z2289,Z2289⟩,⟨(R u62 Z3190 62),Z6878,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4969 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R Z5495 u114 114),Z1712,Z1712⟩,⟨(R Z2556 u114 114),(R (R Z5868 u63 63) u127 127),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3503,Z7168,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3778,(R Z7696 u28 28),Z35⟩,⟨Z1047,(R (R Z5096 u84 84) u114 114),Z1047,Z1047⟩,⟨Z1968,(R (R Z5624 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u62 Z2774 62),Z6408,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4171 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5208 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,Z5713,Z2194,Z2194⟩,⟨(R u121 Z2954 121),Z6723,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z545,(R Z4682 u114 114),Z545,Z545⟩,⟨(R u62 Z1520 62),(R Z5419 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),Z5797,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3305 126),Z6899,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4987,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u114 114),(R (R Z5526 u93 93) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2630,Z5968,Z2630,Z2630⟩,⟨Z3572,(R Z7253 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3827,(R Z7745 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1103 82),(R Z5125 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1995 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z6484,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R Z4382 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨Z2243,Z5734,Z2243,Z2243⟩,⟨(R u57 Z3021 57),(R Z6808 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4908 u84 84),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5438,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2422 u63 63),(R (R Z5824 u109 109) u114 114),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3355,(R Z6972 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5005,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u40 Z1825 40),(R (R Z5545 u93 93) u114 114),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2666,Z6036,Z2666,Z2666⟩,⟨Z3617,(R Z7343 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3866,(R Z7780 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5146 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2053 40),Z5670,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2875 u127 127),(R Z6548 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z440,Z4542,Z440,Z440⟩,⟨Z1389,(R Z5262 u114 114),Z1389,Z1389⟩,⟨(R u76 Z2272 76),Z5757,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3105,(R Z6842 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4933,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1650,(R (R Z5463 u63 63) u127 127),Z1650,Z1650⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5849 u63 63) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3420,Z7024,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z856 65),(R Z5023 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2683,Z6124,Z2683,Z2683⟩,⟨Z3671,Z7580,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7646 u28 28),(R u1 Z18 1)⟩,⟨Z976,(R (R Z5059 u84 84) u93 93),Z976,Z976⟩,⟨(R (R Z1923 u69 69) u109 109),Z5605,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2738,Z6248,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),(R Z4098 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1200,(R (R Z5178 u84 84) u114 114),Z1200,Z1200⟩,⟨Z2159,Z5700,Z2159,Z2159⟩,⟨(R Z2929 u104 104),Z6664,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4619 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R (R Z5297 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2310,(R (R Z5782 u63 63) u127 127),Z2310,Z2310⟩,⟨(R (R u62 Z3194 62) u64 64),Z6884,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4975 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5507 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2572,Z5890,Z2572,Z2572⟩,⟨Z3515,Z7185,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R Z7716 u99 99),(R u1 Z40 1)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5102 u84 84) u93 93),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z1973 u104 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2783 62),(R Z6424 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4249 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1233 u84 84),(R (R Z5221 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2204,(R Z5717 u109 109),Z2204,Z2204⟩,⟨(R u121 Z2958 121),(R Z6738 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4702,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1556,(R (R Z5423 u93 93) u109 109),Z1556,Z1556⟩,⟨(R u126 Z2386 126),(R (R Z5801 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z6914,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z788 80),Z4991,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1773,(R Z5530 u93 93),Z1773,Z1773⟩,⟨Z2635,(R Z5992 u28 28),Z2635,Z2635⟩,⟨Z3589,Z7262,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1115 82),(R (R Z5132 u84 84) u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2019 71),(R Z5655 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u63 63),(R Z6495 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4417 u63 63) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5244,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R Z5739 u114 114),Z2248,Z2248⟩,⟨(R u57 Z3034 57),Z6814,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R Z4912 u84 84),Z599,Z599⟩,⟨Z1606,Z5447,Z1606,Z1606⟩,⟨(R Z2427 u63 63),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3373,Z6988,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z5009,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1830 40),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2670,Z6056,Z2670,Z2670⟩,⟨Z3633,(R Z7356 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R Z7801 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5151 u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5676,Z2083,Z2083⟩,⟨(R u40 Z2881 40),Z6572,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4551 u63 63) u127 127),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨Z2276,(R Z5761 u109 109),Z2276,Z2276⟩,⟨(R Z3119 u122 122),(R Z6847 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z660,(R Z4952 u93 93),Z660,Z660⟩,⟨Z1659,(R Z5467 u114 114),Z1659,Z1659⟩,⟨(R u80 Z2493 80),(R Z5854 u114 114),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3427,(R Z7058 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z917,(R Z5029 u109 109),Z917,Z917⟩,⟨Z1876,(R Z5581 u93 93),Z1876,Z1876⟩,⟨Z2697,Z6148,Z2697,Z2697⟩,⟨Z3690,Z7585,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨Z941,(R Z5036 u114 114),Z941,Z941⟩,⟨Z1895,Z5589,Z1895,Z1895⟩,⟨(R (R Z2715 u84 84) u114 114),Z6188,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩⟩,⟨⟨Z270,Z3881,(R Z7830 u99 99),Z270⟩,⟨(R u71 Z1171 71),(R (R Z5157 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z5684 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u40 Z2897 40),Z6596,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u90 Z476 90),Z4574,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1427,Z5275,Z1427,Z1427⟩,⟨Z2282,Z5770,Z2282,Z2282⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6859,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 Z680 80),Z4957,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1675 1),Z5478,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),(R Z5860 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u40 Z1935 40),Z5612,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2764,(R Z6268 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),(R Z4146 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z5184 u84 84),Z1210,Z1210⟩,⟨Z2177,(R (R Z5706 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u57 Z2941 57),Z6704,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1472,(R (R Z5306 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2348,(R (R Z5788 u63 63) u127 127),Z2348,Z2348⟩,⟨(R u126 Z3202 126),(R Z6891 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4980,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1743,(R Z5517 u93 93),Z1743,Z1743⟩,⟨(R Z2586 u18 18),Z5918,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3528,Z7239,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3805,(R Z7737 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1076,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1076,Z1076⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5637 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2792 62),Z6452,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5233 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2236 u99 99),(R (R Z5726 u109 109) u114 114),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2963 121),(R Z6757 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4726 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1577 u63 63),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2394 126),Z5814,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4998,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1791,(R (R Z5536 u93 93) u114 114),Z1791,Z1791⟩,⟨Z2657,Z6016,Z2657,Z2657⟩,⟨Z3609,(R Z7277 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7763 u28 28),Z141⟩,⟨(R u7 Z1132 7),(R Z5138 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2042 40),Z5661,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2855,Z6512,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4466 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5252 u114 114),Z1375,Z1375⟩,⟨Z2259,Z5747,Z2259,Z2259⟩,⟨(R u121 Z3059 121),Z6831,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4923 u93 93),Z621,Z621⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5453 u63 63) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5838 u114 114),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3385,(R Z6998 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5014,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u40 Z1837 40),(R (R Z5563 u93 93) u109 109),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2676,Z6080,Z2676,Z2676⟩,⟨Z3645,Z7367,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R Z7596 u28 28),(R u1 Z9 1)⟩,⟨Z958,(R Z5043 u114 114),Z958,Z958⟩,⟨Z1903,Z5596,Z1903,Z1903⟩,⟨Z2719,Z6204,Z2719,Z2719⟩⟩,⟨⟨Z291,Z3939,Z291,Z291⟩,⟨Z1182,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z6620,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z481 76),(R Z4590 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5284 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2286 76),(R Z5774 u114 114),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3181 62),(R Z6866 u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4965 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R (R Z5865 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,(R Z7138 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨Z1038,(R Z5092 u84 84),Z1038,Z1038⟩,⟨Z1955,(R (R Z5616 u63 63) u127 127),Z1955,Z1955⟩,⟨Z2770,Z6288,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4166 u84 84) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R Z5190 u84 84),Z1223,Z1223⟩,⟨(R Z2187 u122 122),Z5710,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2946 57),Z6718,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4670 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1510 62),(R (R Z5311 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2358 62),(R Z5793 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3302 126),Z6895,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5521 u93 93),Z1756,Z1756⟩,⟨Z2623,Z5956,Z2623,Z2623⟩,⟨Z3546,Z7245,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R (R Z7741 u28 28) u99 99),(R u65 Z68 65)⟩,⟨(R Z1098 u18 18),(R Z5118 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1990 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2812 126),(R Z6468 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4366 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5237,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2240 u99 99),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6775,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4904 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1585,Z5434,Z1585,Z1585⟩,⟨Z2403,(R Z5819 u109 109),Z2403,Z2403⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z800 80),Z5002,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1822,(R Z5540 u93 93),Z1822,Z1822⟩,⟨(R Z2663 u99 99),Z6029,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3614,Z7291,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3862,(R Z7767 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5142 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2047 40),Z5665,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2864,Z6532,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),Z4526,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5257 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2269,(R (R Z5752 u63 63) u127 127),Z2269,Z2269⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6839 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4927,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u80 Z1640 80),Z5457,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,Z5843,Z2454,Z2454⟩,⟨Z3412,(R Z7016 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),Z5019,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1864,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1864,Z1864⟩,⟨Z2680,Z6100,Z2680,Z2680⟩,⟨Z3661,Z7567,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5055 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u69 69),Z5601,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2731,Z6228,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1195,(R Z5173 u84 84),Z1195,Z1195⟩,⟨Z2149,(R Z5696 u114 114),Z2149,Z2149⟩,⟨Z2926,(R Z6644 u99 99),Z2926,Z2926⟩⟩,⟨⟨(R u90 Z485 90),Z4603,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1455,Z5294,Z1455,Z1455⟩,⟨Z2299,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2299,Z2299⟩,⟨(R u62 Z3191 62),Z6879,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,(R Z4970 u93 93),Z705,Z705⟩,⟨Z1723,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1723,Z1723⟩,⟨Z2561,(R (R Z5870 u63 63) u127 127),Z2561,Z2561⟩,⟨Z3505,(R Z7178 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,Z7701,(R u1 Z36 1)⟩,⟨Z1049,(R Z5098 u84 84),Z1049,Z1049⟩,⟨Z1969,(R Z5625 u109 109),Z1969,Z1969⟩,⟨(R u62 Z2777 62),(R Z6412 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4178 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),Z5209,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2196,Z5714,Z2196,Z2196⟩,⟨(R u121 Z2955 121),(R Z6724 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1553,(R Z5420 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z5798,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3306 126),Z6900,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4988,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u114 114),(R Z5527 u93 93),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2631,Z5980,Z2631,Z2631⟩,⟨Z3574,(R Z7254 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z7746 u28 28),Z88⟩,⟨Z1105,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z6488,Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4386 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1352,(R Z5241 u114 114),Z1352,Z1352⟩,⟨Z2244,Z5736,Z2244,Z2244⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4909 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5442 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2423,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z2423,Z2423⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z804 80),(R Z5006 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1827,(R Z5546 u93 93),Z1827,Z1827⟩,⟨Z2667,Z6040,Z2667,Z2667⟩,⟨Z3619,(R Z7353 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,Z7791,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2054 40),(R (R Z5671 u63 63) u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2876 u127 127),(R Z6560 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4546,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1390,Z5263,Z1390,Z1390⟩,⟨Z2273,Z5758,Z2273,Z2273⟩,⟨Z3114,(R Z6844 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z652,Z4934,Z652,Z652⟩,⟨(R u80 Z1651 80),Z5464,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2484 80),Z5850,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3422,Z7026,Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5025,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5577 u93 93),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2684,Z6128,Z2684,Z2684⟩,⟨Z3675,(R Z7581 u99 99),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7649 u28 28),(R u65 Z19 65)⟩,⟨Z977,(R Z5060 u84 84),Z977,Z977⟩,⟨Z1924,(R (R Z5607 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2740,Z6252,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z311 7),Z4114,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1203,(R (R Z5179 u84 84) u114 114),Z1203,Z1203⟩,⟨Z2161,(R (R Z5701 u63 63) u127 127),Z2161,Z2161⟩,⟨(R Z2930 u104 104),Z6668,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4626 u109 109) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1464,(R Z5299 u114 114),Z1464,Z1464⟩,⟨Z2313,Z5783,Z2313,Z2313⟩,⟨(R u126 Z3195 126),Z6885,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4976 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R Z5508 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2581,Z5902,Z2581,Z2581⟩,⟨Z3517,Z7187,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7727,(R u1 Z42 1)⟩,⟨(R Z1072 u69 69),(R (R Z5103 u84 84) u93 93),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1974 u104 104),(R Z5632 u114 114),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2786 62),Z6428,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z334,(R (R Z4251 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1234 u84 84),(R Z5222 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2206,Z5718,Z2206,Z2206⟩,⟨(R u121 Z2959 121),(R Z6741 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1558,(R Z5424 u93 93),Z1558,Z1558⟩,⟨(R u126 Z2388 126),(R Z5805 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4992,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1779,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1779,Z1779⟩,⟨Z2637,Z5996,Z2637,Z2637⟩,⟨Z3591,Z7264,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5133 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z5656,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),(R Z6496 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R Z5740 u114 114),Z2250,Z2250⟩,⟨(R u121 Z3046 121),Z6815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,(R Z4914 u84 84),Z606,Z606⟩,⟨Z1608,(R Z5448 u114 114),Z1608,Z1608⟩,⟨Z2432,(R Z5832 u109 109),Z2432,Z2432⟩,⟨Z3375,(R Z6992 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),Z5010,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1831 40),(R (R Z5551 u93 93) u109 109),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2671,Z6060,Z2671,Z2671⟩,⟨Z3635,(R Z7358 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z247,Z3876,Z7813,Z247⟩,⟨(R u71 Z1163 71),(R Z5152 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,(R Z6576 u99 99),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4554,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1421 90),(R (R Z5267 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2277 76),(R Z5764 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3120 u122 122),Z6852,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z669,Z4953,Z669,Z669⟩,⟨(R u1 Z1663 1),(R (R Z5472 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2499 80),(R Z5855 u114 114),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z926,(R (R Z5030 u109 109) u114 114),Z926,Z926⟩,⟨Z1879,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1879,Z1879⟩,⟨Z2698,Z6160,Z2698,Z2698⟩,⟨Z3691,Z7587,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨Z942,Z5038,Z942,Z942⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨(R (R Z2716 u84 84) u114 114),Z6192,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z271,(R Z3903 u84 84),(R Z7831 u99 99),Z271⟩,⟨(R u71 Z1172 71),(R Z5158 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z5685 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2900 u64 64),Z6600,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4582,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u76 Z1430 76),(R (R Z5276 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2283 76),Z5771,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6861,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4958 u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1692 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3451,(R (R Z7130 u28 28) u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z5088 u84 84) u93 93),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u40 Z1936 40),Z5613,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2766,Z6272,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z319 71),(R Z4150 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,(R Z5185 u84 84),Z1212,Z1212⟩,⟨(R Z2183 u122 122),(R (R Z5707 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2942 57),Z6708,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1473,Z5307,Z1473,Z1473⟩,⟨(R u62 Z2351 62),(R (R Z5790 u109 109) u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),Z6892,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4981,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1749,(R Z5518 u93 93),Z1749,Z1749⟩,⟨Z2613,(R Z5926 u99 99),Z2613,Z2613⟩,⟨Z3531,Z7240,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R Z7738 u28 28),(R u65 Z65 65)⟩,⟨Z1078,(R (R (R Z5109 u84 84) u93 93) u114 114),Z1078,Z1078⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5638 u114 114),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z2800 126),(R Z6456 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4358,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1276 121),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u99 99),(R Z5728 u109 109),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6760,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4727 u63 63) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1578 u63 63),Z5431,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2396 u109 109),(R (R Z5815 u63 63) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3335,Z6929,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4999,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1818,(R Z5537 u93 93),Z1818,Z1818⟩,⟨(R Z2660 u99 99),Z6020,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3610,Z7287,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,(R Z7764 u28 28),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5139 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2043 40),(R (R Z5662 u63 63) u127 127),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2857,Z6524,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4467 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5253,Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R (R Z5749 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3060 121),(R Z6832 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z623,Z4924,Z623,Z623⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5454,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5839 u114 114),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3386,(R Z6999 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5015 u114 114),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1858,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1858,Z1858⟩,⟨Z2677,Z6088,Z2677,Z2677⟩,⟨Z3647,(R Z7379 u99 99),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,Z7601,(R u1 Z12 1)⟩,⟨Z961,(R (R (R Z5046 u63 63) u114 114) u127 127),Z961,Z961⟩,⟨Z1909,(R (R Z5597 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2722,(R Z6208 u99 99),Z2722,Z2722⟩⟩,⟨⟨Z293,Z4062,Z293,Z293⟩,⟨Z1187,(R (R Z5165 u84 84) u109 109),Z1187,Z1187⟩,⟨(R Z2131 u109 109),(R (R Z5692 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2917,Z6628,Z2917,Z2917⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4594,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u76 Z1439 76),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),(R Z5775 u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3182 62),(R Z6867 u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4966 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1704 65),(R Z5488 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z5866,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z7145 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R Z7694 u28 28),(R u65 Z33 65)⟩,⟨Z1044,(R Z5093 u84 84),Z1044,Z1044⟩,⟨Z1957,Z5618,Z1957,Z1957⟩,⟨Z2771,Z6292,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4167 u84 84) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1224,Z1224⟩,⟨(R Z2188 u122 122),(R Z5711 u114 114),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2947 57),Z6720,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,(R (R Z4671 u63 63) u127 127),Z535,Z535⟩,⟨(R u62 Z1515 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2360 62),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3303 126),Z6897,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4985 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u114 114),(R Z5523 u93 93),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2625,Z5960,Z2625,Z2625⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3824,(R Z7742 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1101 u18 18),(R (R Z5121 u84 84) u114 114),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1992 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z6472,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4367 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5238,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2241 u99 99),(R Z5732 u114 114),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3018,Z6806,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z588 76),(R Z4906 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1600 u93 93),Z5436,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2405,(R Z5821 u109 109),Z2405,Z2405⟩,⟨Z3352,Z6967,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5003,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u40 Z1823 40),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2664 u99 99),Z6031,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3615,(R Z7322 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3863,(R Z7778 u99 99),(R u76 Z182 76)⟩,⟨(R u7 Z1143 7),(R Z5143 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2048 40),(R Z5666 u114 114),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2872 u127 127),(R Z6536 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4530 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨Z2270,Z5754,Z2270,Z2270⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z4931 u114 114),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u80 Z1642 80),(R Z5458 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u40 Z2456 40),Z5844,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3413,(R Z7019 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5020 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5573 u93 93) u114 114),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2681,Z6104,Z2681,Z2681⟩,⟨Z3663,(R Z7568 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R Z7643 u28 28),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z5056 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5602 u114 114),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2732,Z6232,Z2732,Z2732⟩⟩,⟨⟨(R Z297 u69 69),Z4086,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1197,(R Z5176 u84 84),Z1197,Z1197⟩,⟨Z2151,(R (R (R Z5697 u63 63) u114 114) u127 127),Z2151,Z2151⟩,⟨(R Z2927 u104 104),(R Z6648 u99 99),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u90 Z486 90),Z4614,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1458,Z5295,Z1458,Z1458⟩,⟨Z2304,Z5779,Z2304,Z2304⟩,⟨(R u62 Z3192 62),Z6880,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4972 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R (R Z5502 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2563,(R (R Z5871 u63 63) u127 127),Z2563,Z2563⟩,⟨Z3506,Z7179,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R Z7714 u99 99),(R u1 Z37 1)⟩,⟨Z1053,(R Z5100 u84 84),Z1053,Z1053⟩,⟨(R Z1971 u104 104),(R (R Z5626 u109 109) u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2780 62),Z6416,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),Z5210,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z5715,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z6725,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,(R Z5421 u93 93),Z1554,Z1554⟩,⟨(R u62 Z2367 62),Z5799,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3315 u127 127),(R Z6907 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4989,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1763 u114 114),(R Z5528 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,Z5984,Z2632,Z2632⟩,⟨Z3575,(R Z7258 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R (R Z7748 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5127 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1997 7),Z5653,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z6492,Z2832,Z2832⟩⟩,⟨⟨Z387,(R Z4406 u93 93),Z387,Z387⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨Z2245,(R (R Z5737 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u57 Z3032 57),(R Z6811 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4910 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1604 u127 127),Z5445,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2425 u63 63),(R Z5828 u109 109),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3359,Z6979,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z808 80),Z5007,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1828,(R Z5547 u93 93),Z1828,Z1828⟩,⟨Z2668,Z6052,Z2668,Z2668⟩,⟨Z3620,(R Z7354 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,Z7792,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5148 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2055 40),Z5673,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2877 u127 127),(R Z6564 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4549 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,Z5264,Z1391,Z1391⟩,⟨Z2274,Z5759,Z2274,Z2274⟩,⟨Z3117,(R Z6845 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R u80 Z1652 80),(R Z5465 u109 109),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2487 80),(R (R Z5851 u63 63) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3424,Z7035,Z3424,Z3424⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5027,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1870 u104 104),(R Z5578 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2685,Z6136,Z2685,Z2685⟩,⟨Z3677,Z7582,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R Z7650 u28 28),(R u65 Z21 65)⟩,⟨Z980,(R (R Z5067 u84 84) u114 114),Z980,Z980⟩,⟨(R u40 Z1925 40),Z5608,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2741,(R Z6256 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4118 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R (R Z5180 u84 84) u114 114),Z1205,Z1205⟩,⟨Z2164,Z5703,Z2164,Z2164⟩,⟨(R u57 Z2938 57),Z6672,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4627 u109 109) u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1469,(R Z5300 u114 114),Z1469,Z1469⟩,⟨Z2316,(R (R Z5785 u63 63) u127 127),Z2316,Z2316⟩,⟨(R u126 Z3197 126),Z6888,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4977 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z5509 u93 93),Z1735,Z1735⟩,⟨(R Z2582 u18 18),Z5906,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3519,Z7216,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R Z7733 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R Z5104 u84 84) u93 93),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z1975,Z5633,Z1975,Z1975⟩,⟨(R u62 Z2787 62),Z6436,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4319,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5224 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5719 u114 114),Z2207,Z2207⟩,⟨(R u121 Z2960 121),Z6744,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4710,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1559,(R (R Z5425 u93 93) u114 114),Z1559,Z1559⟩,⟨(R u126 Z2390 126),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,(R Z6922 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4994 u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1787,(R Z5532 u93 93),Z1787,Z1787⟩,⟨Z2643,Z6000,Z2643,Z2643⟩,⟨Z3593,Z7270,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5135 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5657 u114 114),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2851 u63 63),Z6500,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R (R Z5246 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2253,(R Z5741 u114 114),Z2253,Z2253⟩,⟨(R u121 Z3047 121),Z6817,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,(R Z4916 u84 84),Z609,Z609⟩,⟨(R (R Z1628 u28 28) u64 64),Z5450,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2434,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2434,Z2434⟩,⟨Z3380,(R Z6993 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5011 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,(R (R Z5553 u93 93) u114 114),Z1833,Z1833⟩,⟨Z2673,(R Z6064 u28 28),Z2673,Z2673⟩,⟨Z3641,(R Z7360 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z267,Z3877,(R Z7827 u99 99),Z267⟩,⟨(R u71 Z1165 71),(R Z5153 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5679 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u40 Z2884 40),Z6580,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z470 76),Z4562,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5271 u114 114),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2278 76),(R Z5765 u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3121 u122 122),Z6854,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z675 u16 16),Z4954,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u1 Z1666 1),(R Z5473 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u104 104),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3430,(R Z7118 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z932,(R Z5032 u109 109),Z932,Z932⟩,⟨Z1888,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1888,Z1888⟩,⟨Z2700,Z6168,Z2700,Z2700⟩,⟨Z3694,(R Z7588 u28 28),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨Z1898,(R Z5592 u114 114),Z1898,Z1898⟩,⟨(R Z2717 u84 84),(R Z6196 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z289,Z3915,Z7850,Z289⟩,⟨(R u71 Z1174 71),(R (R Z5159 u84 84) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2905,(R Z6604 u99 99),Z2905,Z2905⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4586 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5282,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2284 76),Z5772,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6863 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z683,Z4959,Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5481 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3452,(R Z7134 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R (R Z7690 u28 28) u99 99),(R u65 Z27 65)⟩,⟨Z1023,(R Z5089 u84 84),Z1023,Z1023⟩,⟨(R u40 Z1937 40),Z5614,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2767,Z6280,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z320 71),(R Z4154 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1217,Z1217⟩,⟨(R Z2185 u122 122),Z5708,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2943 57),Z6712,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4654,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1504 62),(R (R Z5309 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2354 62),(R Z5791 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6893,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4982,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1751,(R Z5519 u93 93),Z1751,Z1751⟩,⟨Z2619,Z5930,Z2619,Z2619⟩,⟨Z3534,(R Z7241 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z7739 u28 28),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5112 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5640 u114 114),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z2806 126),Z6460,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4362,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1277 121),Z5235,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,(R Z5729 u109 109),Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4730 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1579 u63 63),Z5432,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,(R (R Z5816 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3337,Z6960,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z798 80),Z5000,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u40 Z1819 40),(R Z5538 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2661,Z6024,Z2661,Z2661⟩,⟨Z3611,Z7288,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,(R Z7765 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2044 40),Z5663,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2858,Z6527,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4510 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5254,Z1378,Z1378⟩,⟨(R Z2267 u12 12),Z5750,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨Z625,Z4925,Z625,Z625⟩,⟨Z1637,Z5455,Z1637,Z1637⟩,⟨(R Z2452 u127 127),(R Z5841 u114 114),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3388,(R Z7002 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5016,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1859,(R (R Z5566 u93 93) u114 114),Z1859,Z1859⟩,⟨Z2678,Z6089,Z2678,Z2678⟩,⟨Z3649,Z7392,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R Z7614 u99 99),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z5050 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1918 u109 109),Z5598,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2723,Z6212,Z2723,Z2723⟩⟩,⟨⟨(R Z294 u69 69),(R Z4066 u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1189,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1189,Z1189⟩,⟨Z2136,(R Z5694 u114 114),Z2136,Z2136⟩,⟨Z2922,(R Z6632 u99 99),Z2922,Z2922⟩⟩,⟨⟨(R u90 Z483 90),(R Z4598 u114 114),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1449,(R Z5292 u114 114),Z1449,Z1449⟩,⟨(R u76 Z2288 76),(R Z5776 u114 114),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3183 62),Z6870,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4967 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1706 u99 99),(R (R Z5493 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2551 121),(R (R Z5867 u63 63) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z7154 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R Z7695 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨Z1046,(R Z5095 u84 84),Z1046,Z1046⟩,⟨Z1959,(R Z5619 u114 114),Z1959,Z1959⟩,⟨Z2772,Z6404,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z328 71),(R Z4170 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1228,Z1228⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z6721 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z538,(R Z4674 u114 114),Z538,Z538⟩,⟨(R u62 Z1516 62),(R Z5418 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2362 62),(R Z5796 u114 114),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3304 126),Z6898,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4986,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R (R Z5524 u93 93) u109 109),Z1760,Z1760⟩,⟨Z2626,Z5964,Z2626,Z2626⟩,⟨Z3550,(R (R Z7250 u28 28) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R Z7744 u28 28),(R u65 Z70 65)⟩,⟨(R Z1102 u18 18),(R Z5122 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1993 7),Z5650,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z6480,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4374 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5239 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4907 u84 84) u93 93),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5437 u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2408,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2408,Z2408⟩,⟨Z3353,Z6968,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5004 u109 109),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u40 Z1824 40),(R Z5544 u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2665 u99 99),Z6032,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3616,(R Z7333 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3864,(R Z7779 u99 99),(R u76 Z185 76)⟩,⟨(R u7 Z1145 7),(R Z5145 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2052 40),Z5668,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2873 u127 127),(R (R Z6544 u28 28) u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z436,Z4534,Z436,Z436⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨Z2271,(R Z5755 u114 114),Z2271,Z2271⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6841 u28 28) u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4932,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u80 Z1649 80),Z5459,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u40 Z2459 40),(R (R Z5846 u63 63) u127 127),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3415,Z7023,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),Z5022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5574 u93 93) u114 114),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2682,Z6120,Z2682,Z2682⟩,⟨Z3665,(R Z7578 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R (R Z7645 u28 28) u99 99),(R u1 Z17 1)⟩,⟨Z969,(R Z5058 u84 84),Z969,Z969⟩,⟨(R (R Z1922 u69 69) u109 109),Z5603,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2735,Z6244,Z2735,Z2735⟩⟩,⟨⟨(R Z298 u69 69),(R Z4090 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1199,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1199,Z1199⟩,⟨Z2157,Z5699,Z2157,Z2157⟩,⟨(R Z2928 u104 104),(R Z6652 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z493,(R (R Z4618 u63 63) u127 127),Z493,Z493⟩,⟨Z1459,Z5296,Z1459,Z1459⟩,⟨Z2308,Z5780,Z2308,Z2308⟩,⟨(R u62 Z3193 62),Z6881,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4973 u93 93) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z5505 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2566,(R (R Z5872 u63 63) u127 127),Z2566,Z2566⟩,⟨Z3512,Z7184,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R Z7715 u99 99),(R u1 Z39 1)⟩,⟨Z1056,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1056,Z1056⟩,⟨(R Z1972 u104 104),(R Z5628 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2781 62),Z6420,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R Z5216 u114 114),Z1232,Z1232⟩,⟨Z2200,(R (R Z5716 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u121 Z2957 121),Z6727,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4694,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1555,(R Z5422 u93 93),Z1555,Z1555⟩,⟨(R u62 Z2368 62),Z5800,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4990 u63 63) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1764 u114 114),(R Z5529 u93 93),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2634,Z5988,Z2634,Z2634⟩,⟨Z3579,Z7261,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1114 82),(R (R Z5130 u84 84) u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2018 71),Z5654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,(R Z6493 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R Z4411 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,Z5243,Z1359,Z1359⟩,⟨Z2247,(R Z5738 u114 114),Z2247,Z2247⟩,⟨(R u57 Z3033 57),Z6812,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4911 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5446 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2426 u63 63),(R Z5829 u109 109),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z811,Z5008,Z811,Z811⟩,⟨(R u40 Z1829 40),(R Z5548 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2669,Z6055,Z2669,Z2669⟩,⟨Z3632,(R (R Z7355 u28 28) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R Z7799 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5150 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2056 40),(R Z5674 u114 114),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2878,(R Z6568 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4550 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1392,Z5265,Z1392,Z1392⟩,⟨(R u76 Z2275 76),(R (R Z5760 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3118 u122 122),(R Z6846 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z658,(R (R Z4936 u63 63) u127 127),Z658,Z658⟩,⟨(R Z1654 u94 94),Z5466,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u80 Z2490 80),(R (R Z5852 u63 63) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3425,Z7042,Z3425,Z3425⟩⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),(R (R Z5028 u63 63) u127 127),(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1871,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨Z2686,(R Z6144 u99 99),Z2686,Z2686⟩,⟨Z3689,Z7584,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7659,(R u65 Z22 65)⟩,⟨Z989,(R Z5068 u84 84),Z989,Z989⟩,⟨(R u40 Z1928 40),Z5610,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2744,Z6260,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4119 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,(R (R Z5181 u84 84) u114 114),Z1206,Z1206⟩,⟨Z2173,(R (R Z5704 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u57 Z2939 57),Z6692,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4642 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1470,(R Z5301 u114 114),Z1470,Z1470⟩,⟨Z2318,Z5786,Z2318,Z2318⟩,⟨(R u126 Z3198 126),Z6889,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R Z5511 u93 93),Z1739,Z1739⟩,⟨(R Z2584 u18 18),Z5910,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R (R Z7734 u28 28) u99 99),(R u65 Z62 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R Z5105 u84 84) u93 93),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1976 u104 104),Z5635,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2789 62),Z6440,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5229 u93 93) u114 114),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2210,(R (R Z5724 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z2961 121),Z6751,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4719 u63 63) u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1564,(R Z5426 u93 93),Z1564,Z1564⟩,⟨(R u126 Z2391 126),(R (R Z5810 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z794 80),Z4995,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1788,(R Z5533 u93 93),Z1788,Z1788⟩,⟨Z2646,(R Z6004 u99 99),Z2646,Z2646⟩,⟨Z3595,Z7271,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R Z7756 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5136 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2035 40),Z5658,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2852,Z6504,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),Z4442,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5247,Z1372,Z1372⟩,⟨Z2254,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2254,Z2254⟩,⟨(R u121 Z3048 121),(R Z6819 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R (R (R Z4920 u63 63) u84 84) u127 127),Z615,Z615⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5451,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3382,(R (R Z6994 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z830 1),Z5012,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1835 40),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2674,Z6068,Z2674,Z2674⟩,⟨Z3642,(R Z7361 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z268,Z3878,(R Z7828 u99 99),Z268⟩,⟨(R u71 Z1167 71),(R Z5155 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R (R Z5681 u109 109) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2885,Z6588,Z2885,Z2885⟩⟩,⟨⟨(R u90 Z472 90),(R Z4566 u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),Z5273,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2279,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2279,Z2279⟩,⟨(R Z3123 u122 122),(R Z6856 u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z676 u16 16),Z4955,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u1 Z1672 1),Z5474,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z5857 u114 114),Z2507,Z2507⟩,⟨Z3441,(R Z7121 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z938,(R Z5033 u109 109),Z938,Z938⟩,⟨Z1893,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1893,Z1893⟩,⟨Z2709,Z6172,Z2709,Z2709⟩,⟨Z3696,(R Z7589 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37901 ok37901)
