import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s30506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112162400952374) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 125356406571060) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1130488177992351752) (lf 1663051) (lf 1663051)) (node (lf 2056381) (lf 855785093665898508) (lf 2056381) (lf 2056381))) (node (node (lf 352267) (lf 1008923973335646294) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 15302295604) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 1103478675795738646) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195173) (lf 8781650062872800903194) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 1116991671687872536) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 123158993305658) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269373654) (lf 1130514568553513002) (lf 123160269373654) (lf 123160269373654)) (lf 3424599)) (node (node (lf 1946329101) (lf 6715425576528734748700) (lf 1946329101) (lf 1946329101)) (node (lf 12819284142) (lf 15436709990) (lf 12819284142) (lf 12819284142)) (node (lf 909417) (lf 1130525566220091472) (lf 909417) (lf 909417)) (lf 119856096296984))) (node (node (node (lf 1138823) (lf 116557292929082) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 125359359361120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849485) (lf 1103496267042521096) (lf 121509793849485) (lf 121509793849485)) (node (lf 3162371) (lf 828753600833699860) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 1117015860944044043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 8265006136212335362102) (lf 7449600047) (lf 7449600047)) (node (lf 16577650839) (lf 1130534358420930582) (lf 16577650839) (lf 16577650839)) (node (lf 3375413) (lf 8781650069469870669862) (lf 3375413) (lf 3375413))) (node (node (lf 117108525670547) (lf 954868679756480536) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 126459138850874) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789635) (lf 1130517867491098672) (lf 15369789635) (lf 15369789635)) (lf 3178857)) (node (node (lf 778271) (lf 100066027552796) (lf 778271) (lf 778271)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 2007267) (lf 666607516339306504) (lf 2007267) (lf 2007267)) (lf 85771235573788))) (node (node (node (lf 2483134469) (lf 9329164346) (lf 2483134469) (lf 2483134469)) (node (lf 15637880999) (lf 112162266103860) (lf 15637880999) (lf 15637880999)) (node (lf 7449731143) (lf 134702523580428) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 6125057705276382412822) (lf 3293449) (lf 3293449))) (node (node (lf 1433735) (lf 1032203) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 8486466144289054965814) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 1103478676735262756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 114361557975110) (lf 3309887) (lf 3309887))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184565) (lf 954868682575216704) (lf 136902151184565) (lf 136902151184565)) (node (lf 61029808136231) (lf 134705745166440) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 6510092313) (lf 864776898818342940) (lf 6510092313) (lf 6510092313)) (node (lf 14295802051) (lf 8486511200076538052698) (lf 14295802051) (lf 14295802051)) (node (lf 2007221) (lf 8191102041038283653128) (lf 2007221) (lf 2007221)) (lf 11543199755))) (node (node (node (lf 319495) (lf 105562445430848) (lf 319495) (lf 319495)) (node (lf 1044936280432230536) (lf 8043735278220454035508) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1008921229322190992) (lf 138001058529300) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277079) (lf 936849887629803542) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 85770362912792) (lf 11879456909) (lf 11879456909)) (node (lf 819754100241744018) (lf 125356540411958) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832738461) (lf 1103489671985922086) (lf 14832738461) (lf 14832738461)) (lf 3342663)) (node (node (lf 50031738724379) (lf 123153758814232) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 126456722931776) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712016103) (lf 1130525565414785092) (lf 16712016103) (lf 16712016103)) (lf 11543863320)) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 136354475212896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943)) (lf 954862086109429812)))) (node (node (node (node (lf 155659) (lf 981884783653765174) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 12215222326) (lf 15369412773) (lf 15369412773)) (node (lf 113813212455107) (lf 1130494775062216712) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007261) (lf 6272568606372032331796) (lf 2007261) (lf 2007261))) (node (node (lf 1400971) (lf 14362001419) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 864791188308705334) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916693) (lf 1103486372377247766) (lf 14295916693) (lf 14295916693)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 954863182198259736) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 981902372551442490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 1130531061228175402) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 103914386186381) (lf 8043591149838238384156) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 1026938377012428884) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944113) (lf 1130534362313244752) (lf 7449944113) (lf 7449944113)) (lf 126452897726488))) (node (node (node (lf 1204363) (lf 119855827861562) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 15302230142) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769868) (lf 1130531058946473992) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3252619) (lf 855785094202769428) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 1867787) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 864791192469504054) (lf 16040468655) (lf 16040468655)) (node (lf 1843415) (lf 138001058578458) (lf 1843415) (lf 1843415)) (node (lf 3522869) (lf 936849889374634032) (lf 3522869) (lf 3522869))) (node (node (lf 117110136348821) (lf 1116998268757737496) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 15435874362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1035953273856082082) (lf 1130531061630828592) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359091)) (node (node (lf 4228112407) (lf 112160655491100) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 9150593984532266614870) (lf 6644359235) (lf 6644359235)) (node (lf 2023635) (lf 6493929528659879837704) (lf 2023635) (lf 2023635)) (lf 954848892238331932))) (node (node (node (lf 4630814725) (lf 963875882702389312) (lf 4630814725) (lf 4630814725)) (node (lf 15637815461) (lf 98964502691892) (lf 15637815461) (lf 15637815461)) (node (lf 16040730831) (lf 1103496267310956556) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 8560027923010472411158) (lf 3244301) (lf 3244301))) (node (node (lf 1187857) (lf 810733698323546136) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675162) (lf 1103489671851704356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440961) (lf 936859785516154954) (lf 3440961) (lf 3440961))) (node (node (lf 100065692762246) (lf 125358687567896) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576050203) (lf 1026940574693539904) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365787996386) (lf 1130511271360757822) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3441023)) (node (node (lf 10625756967207314882576) (lf 8043735265026314502172) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 125908377182403) (lf 15302606938) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121147479) (lf 882806691161735176) (lf 8121147479) (lf 8121147479)) (lf 116559776374868))) (node (node (node (lf 1368199) (lf 13691314302) (lf 1368199) (lf 1368199)) (node (lf 10994520702000933650442) (lf 116560312827956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704933443) (lf 1103496267847827476) (lf 5704933443) (lf 5704933443)) (node (lf 3522841) (lf 8191210135125922136086) (lf 3522841) (lf 3522841))) (node (node (lf 14027202705) (lf 123156845821976) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 12214845494) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 1103496269055787046) (lf 69825498701915) (lf 69825498701915)) (lf 3260747)) (node (node (lf 85231410240267290920763402) (lf 15301853208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 125358554316884) (lf 69823350956079) (lf 69823350956079)) (node (lf 2040041) (lf 134704133701702) (lf 2040041) (lf 2040041)) (lf 100064886702104)) (node (node (lf 15235113123) (lf 9150593952646429409308) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1117019166726881382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 206716307161192) (lf 666609715362562060) (lf 206716307161192) (lf 206716307161192)) (lf 963869285632622644)))) (node (node (node (node (lf 548883) (lf 12214919222) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1409082) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 134702523547656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438225983) (lf 675621312663830548) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9887580933094851559428) (lf 1008926169741606923) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 1008906378532044854) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 137998776188950) (lf 1761367) (lf 1761367)) (node (lf 3162411) (lf 101166210400294) (lf 3162411) (lf 3162411))) (node (node (lf 46731190542357) (lf 100064014286872) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 117656200593466) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321425) (lf 1103486374122078256) (lf 15101321425) (lf 15101321425)) (lf 3277151)) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115557171377) (lf 1035953272848695380) (lf 106115557171377) (lf 106115557171377)) (node (lf 663601) (lf 1103512766159634536) (lf 663601) (lf 663601)) (lf 9329164312))) (node (node (node (lf 1597603) (lf 15301296139) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 136350985601144) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 1103464381473275916) (lf 5436465227) (lf 5436465227)) (node (lf 3449251) (lf 999900282278887444) (lf 3449251) (lf 3449251))) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 1117004869988712502) (lf 12819226791) (lf 12819226791)) (node (lf 16711950549) (lf 1130517866014703642) (lf 16711950549) (lf 16711950549)) (node (lf 3522871) (lf 104465953243198) (lf 3522871) (lf 3522871))) (node (node (lf 954862087519248530) (lf 126457528238104) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 954875284074168384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003056068993060733092) (lf 138001461477438) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375481)) (node (node (lf 6510092319) (lf 125354795024412) (lf 6510092319) (lf 6510092319)) (node (lf 14161633475) (lf 1117018066275729494) (lf 14161633475) (lf 14161633475)) (node (lf 2056371) (lf 8191029983444245594120) (lf 2056371) (lf 2056371)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 1008911878976176192) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 1026926280236859444) (lf 12416589961) (lf 12416589961)) (node (lf 1071978771065200842) (lf 1130534357749841932) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3244303) (lf 8191102048734865047574) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 954848888546885656) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 981884782781349942) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1103509463061299236) (lf 15101305051) (lf 15101305051)) (node (lf 3195205) (lf 1071971072872398928) (lf 3195205) (lf 3195205))) (node (node (lf 1677910037) (lf 1008926169741606936) (lf 1677910037) (lf 1677910037)) (node (lf 1414162721943142426) (lf 1026943873228472384) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365787996326) (lf 1130517868430622782) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 85770966892555)) (node (node (lf 2885984291) (lf 116558702215196) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 136354072559706) (lf 14295801989) (lf 14295801989)) (node (lf 8523800631) (lf 1044936277747367944) (lf 8523800631) (lf 8523800631)) (lf 123156845821963))) (node (node (node (lf 1188959098322862084) (lf 1008922873824018516) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218878664867) (lf 1026938374864945204) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916739) (lf 1130534358286712852) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 1812111379) (lf 98959939239960) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 981890277923356730) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418639) (lf 1130531060959739942) (lf 69825364418639) (lf 69825364418639)) (lf 3244369)) (node (node (lf 120407060603027) (lf 1032216) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 14362968150) (lf 69823216672815) (lf 69823216672815)) (node (lf 69826438291535) (lf 138004279394374) (lf 69826438291535) (lf 69826438291535)) (lf 105562176487448)) (node (node (lf 160532187619362) (lf 1117018062383415324) (lf 160532187619362) (lf 160532187619362)) (node (lf 1908933) (lf 136354877866086) (lf 1908933) (lf 1908933)) (node (lf 16712130745) (lf 8559955859918876213260) (lf 16712130745) (lf 16712130745)) (lf 1035926879402246196)))) (node (node (node (node (lf 1138821) (lf 100064618856502) (lf 1138821) (lf 1138821)) (node (lf 56628540137507) (lf 123158993928288) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 1103489669972656136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018081) (lf 7010456383720266088468) (lf 17249018081) (lf 17249018081))) (node (node (lf 112711552868493) (lf 119855828156506) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 1116992771199549494) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 1130517865746268182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211569) (lf 1044936279760633894) (lf 3211569) (lf 3211569))) (node (node (lf 46732801122309) (lf 15301296152) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 14630469690) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564942032) (lf 134701986136112) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408225)) (node (node (lf 990895282651824268) (lf 7822239228152575868956) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1153027620231151800) (lf 14228111444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 679987) (lf 6124985639985762959368) (lf 679987) (lf 679987)) (lf 810733703893778460))) (node (node (node (lf 1409359877) (lf 475147) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 8264961099116549947444) (lf 12416589991) (lf 12416589991)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 6125012669280108625942) (lf 3178761) (lf 3178761))) (node (node (lf 1433745) (lf 126452897923174) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 954863185017077814) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 936856486981271620) (lf 3506491) (lf 3506491))) (node (node (lf 1237015) (lf 1008922871206674456) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1117004870659801152) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616135) (lf 138002266783818) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)) (node (node (lf 6509797393) (lf 7896071240443822080028) (lf 6509797393) (lf 6509797393)) (node (lf 1459212463387459588) (lf 1035945570495938646) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224480056518695862450) (lf 7010501413119470108680) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 98967590330420))) (node (node (node (lf 13221798021) (lf 12885426187) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 125358017249332) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448525) (lf 1103473178103300116) (lf 14027448525) (lf 14027448525)) (node (lf 3195157) (lf 792716002487304214) (lf 3195157) (lf 3195157))) (node (node (lf 401425) (lf 125354794778648) (lf 401425) (lf 401425)) (node (lf 12148170915) (lf 1008906380545622070) (lf 12148170915) (lf 12148170915)) (node (lf 15101305037) (lf 1130500274633703462) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 1044957166320730182) (lf 3211591) (lf 3211591))) (node (node (lf 1261021641035644936) (lf 119855223881752) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058221) (lf 1008911878103760960) (lf 12685058221) (lf 12685058221)) (node (lf 197920146923622) (lf 1130534361105285182) (lf 197920146923622) (lf 197920146923622)) (lf 85770966892568)) (node (node (lf 11208532131) (lf 9150548916650155622428) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 15302656096) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791)) (lf 819754097288069172))) (node (node (node (lf 1187977) (lf 1117009264881107028) (lf 1187977) (lf 1187977)) (node (lf 95668988559498) (lf 981883683269722164) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 1103473178237517846) (lf 14698569875) (lf 14698569875)) (node (lf 3211553) (lf 999900282681540634) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 1008905279020367896) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1116998268757737530) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105785658223678075989245982) (lf 138001058709546) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424597)) (node (node (lf 119857170497674) (lf 954857689472204828) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 126459139686502) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407076245678) (lf 1130517869235929162) (lf 131407076245678) (lf 131407076245678)) (lf 117656804573208)) (node (node (lf 15369281699) (lf 10470015004) (lf 15369281699) (lf 15369281699)) (node (lf 1712265) (lf 1130480481410842632) (lf 1712265) (lf 1712265)) (node (lf 9445854497302812360888) (lf 7010456379322219577356) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 100064618299446))))) (node (node (node (node (node (lf 155653) (lf 954863185621057590) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 12081004596) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 1103472077786349576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105589) (lf 1044936278015803404) (lf 2105589) (lf 2105589))) (node (node (lf 614411) (lf 1008923970718318603) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 1117018063994028084) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227941) (lf 828753601907441700) (lf 3227941) (lf 3227941))) (node (node (lf 12013756563) (lf 98964502642712) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 1671226) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269373646) (lf 1130517867088445482) (lf 123160269373646) (lf 123160269373646)) (lf 3490135)) (node (node (lf 1279038238836817932) (lf 810733698726395932) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 126457528434790) (lf 1581121) (lf 1581121)) (node (lf 909393) (lf 1103509466014089296) (lf 909393) (lf 909393)) (lf 123154362794008))) (node (node (node (lf 1204359) (lf 116553870163979) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 126459139424358) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 1130517864806744072) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 7010510426915794632724) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 123154363039840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 1026926280371077174) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 1130494776270176282) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391797) (lf 1044936280029069354) (lf 3391797) (lf 3391797))) (node (node (lf 117110136283283) (lf 963875879145439256) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 1867834) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 1103503966308384816) (lf 15369789603) (lf 15369789603)) (lf 3211625)) (node (node (lf 2080595991) (lf 9150404801462079504412) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 981902374967394390) (lf 4765294659) (lf 4765294659)) (node (lf 2007219) (lf 8191020976244990836744) (lf 2007219) (lf 2007219)) (lf 864776899690758172))) (node (node (node (lf 4630618117) (lf 954868683179196480) (lf 4630618117) (lf 4630618117)) (node (lf 15637733513) (lf 1008905279020417076) (lf 15637733513) (lf 15637733513)) (node (lf 7449862223) (lf 1130507969470382092) (lf 7449862223) (lf 7449862223)) (node (lf 3326217) (lf 828752501456273430) (lf 3326217) (lf 3326217))) (node (node (lf 1695879) (lf 1138814) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 117659958689846) (lf 12953460911) (lf 12953460911)) (node (lf 121510733373595) (lf 1130500274499485732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 122058139484230) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 116556688949272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622837) (lf 1026938375670251584) (lf 16711622837) (lf 16711622837)) (node (lf 131407277777063) (lf 138004280049768) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 6510092305) (lf 954875281658249244) (lf 6510092305) (lf 6510092305)) (node (lf 15369543875) (lf 123159932829786) (lf 15369543875) (lf 15369543875)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543)) (lf 11543863354))) (node (node (node (lf 581639) (lf 117661435486294) (lf 581639) (lf 581639)) (node (lf 1044936280432214152) (lf 8265096207105371308084) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1728595) (lf 1103486372243030036) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 999900282413105174) (lf 3293463) (lf 3293463))) (node (node (lf 14026940557) (lf 98967589650456) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 134701315047462) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 50029859659795) (lf 126459138850840) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823350956091) (lf 136352327729216) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908967) (lf 1103509465208782916) (lf 1908967) (lf 1908967)) (lf 98965106622488)) (node (node (lf 12013854883) (lf 981870489130188828) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 15033417824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577650871) (lf 828743704692031500) (lf 16577650871) (lf 16577650871)) (lf 954862082686615563)))) (node (node (node (node (lf 286731) (lf 1008906381149601846) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 100067101884470) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 1130496974085505032) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007229) (lf 6493929535256949604372) (lf 2007229) (lf 2007229))) (node (node (lf 1663115) (lf 1117010364392734806) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 954863182198292534) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832803989) (lf 1130507970141470742) (lf 14832803989) (lf 14832803989)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 46730922074131) (lf 1008906378532012056) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512780695877238806) (lf 1008923970718318650) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338129) (lf 1130534359763107882) (lf 6510338129) (lf 6510338129)) (lf 3539291)) (node (node (lf 103914386137229) (lf 8264952078723155656732) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 963886876946251860) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449747505) (lf 1103509466953613406) (lf 7449747505) (lf 7449747505)) (lf 1105944))) (node (node (node (lf 1335435) (lf 119852807700491) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 15436447846) (lf 12282355879) (lf 12282355879)) (node (lf 990904631520952460) (lf 1130534357481406472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3285391) (lf 882806691967041556) (lf 3285391) (lf 3285391))) (node (node (lf 647185) (lf 1867915) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 963882482657837110) (lf 11745452199) (lf 11745452199)) (node (lf 16711950551) (lf 1130507970409906202) (lf 16711950551) (lf 16711950551)) (node (lf 3359031) (lf 999900284157935664) (lf 3359031) (lf 3359031))) (node (node (lf 117110136283269) (lf 105561572507672) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 126452293746746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474179749) (lf 1103512762401538096) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 6375596055) (lf 954848888547131420) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1008923972731666518) (lf 13624713411) (lf 13624713411)) (node (lf 2023603) (lf 828744803935240200) (lf 2023603) (lf 2023603)) (lf 963856091224653852))) (node (node (node (lf 9463472261) (lf 981890277923356679) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 918839889179967540) (lf 12416491657) (lf 12416491657)) (node (lf 14966972619) (lf 1130517865075179532) (lf 14966972619) (lf 14966972619)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 819740897712504856) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 1026940574022451254) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029609626) (lf 1130514568150859812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522881) (lf 1071967774337515594) (lf 3522881) (lf 3522881))) (node (node (lf 117657878806662) (lf 1035945568885194776) (lf 117657878806662) (lf 117657878806662)) (node (lf 1414164371814629418) (lf 119859653066816) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076870068535266394278) (lf 138001460543550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506559)) (node (node (lf 10625756967207314849808) (lf 8265096193911231774748) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 14295867589) (lf 125358956331098) (lf 14295867589) (lf 14295867589)) (node (lf 8121147447) (lf 101164197134344) (lf 8121147447) (lf 8121147447)) (lf 116559775957003))) (node (node (node (lf 1122313) (lf 963886877550231636) (lf 1122313) (lf 1122313)) (node (lf 1342097980609806346) (lf 9150539922645040398388) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107619411) (lf 1103509461987557396) (lf 6107619411) (lf 6107619411)) (node (lf 3162395) (lf 999881586957139990) (lf 3162395) (lf 3162395))) (node (node (lf 936845489248239752) (lf 15302230040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 169328347742228) (lf 1116992771602710582) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 1130517866820010022) (lf 69825498701911) (lf 69825498701911)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 15435874328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 14228750420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1957999) (lf 138002668585030) (lf 1957999) (lf 1957999)) (lf 9060171800)) (node (node (lf 8338730055520019054755) (lf 1008892086894460956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712325) (lf 126459139047526) (lf 1712325) (lf 1712325)) (node (lf 206716307161192) (lf 7453151215494289850380) (lf 206716307161192) (lf 206716307161192)) (lf 981883680853491723)))) (node (node (node (node (lf 548899) (lf 12214255627) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 136350985551930) (lf 125906229436549) (lf 125906229436549)) (node (lf 927853687049044106) (lf 138001058430984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1720444884563640414) (lf 8191029990041315360788) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1206973497100812292) (lf 1035947770391609434) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228259887) (lf 125356539854902) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 1103492969447112726) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 46730922074117) (lf 105557411708952) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091751) (lf 1008926169741606970) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248821471) (lf 1130507971886301232) (lf 17248821471) (lf 17248821471)) (lf 3318163)) (node (node (lf 990895282651873428) (lf 9150395794262824747036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197695665) (lf 15302557780) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047094321) (lf 1130534363923857512) (lf 7047094321) (lf 7047094321)) (lf 94568470077468))) (node (node (node (lf 7158066364012550996100) (lf 15301959738) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 819754092120686644) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 1130485979237498892) (lf 5436465223) (lf 5436465223)) (node (lf 3514795) (lf 1044936278552674324) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590002182) (lf 15436177510) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 8043735279319965663286) (lf 16040452263) (lf 16040452263)) (node (lf 2040021) (lf 1130525562596212762) (lf 2040021) (lf 2040021)) (node (lf 3359035) (lf 936853188446388286) (lf 3359035) (lf 3359035))) (node (node (lf 954862087049461892) (lf 1671192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 1008918479602712640) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099004218327990436) (lf 134703329247300) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 1946361873) (lf 10469457948) (lf 1946361873) (lf 1946361873)) (node (lf 15235375299) (lf 125358687895638) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 8781325793804024987656) (lf 1859795) (lf 1859795)) (lf 1116978478555529244))) (node (node (node (lf 13221601413) (lf 1035933476472012864) (lf 13221601413) (lf 13221601413)) (node (lf 15637881009) (lf 9150449850652492824628) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 1103464382010146836) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 8560036930209727168534) (lf 3260687) (lf 3260687))) (node (node (lf 139273) (lf 963856087935844376) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 1026943872557383734) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 1130534359360454692) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 1044957171689521246) (lf 3227973) (lf 3227973))) (node (node (lf 13745439023113) (lf 125358956036120) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 8486511185782886891584) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365720846502) (lf 1130525565012131902) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 116557292929035)) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 14630764634) (lf 15369543813) (lf 15369543813)) (node (lf 7986798679) (lf 1071957875511640072) (lf 7986798679) (lf 7986798679)) (lf 1409163))) (node (node (node (lf 1188963496369373188) (lf 125358553751636) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 783720904639398026) (lf 963869284760207412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 1103466581167652886) (lf 14295916691) (lf 14295916691)) (node (lf 3440925) (lf 8560054946807259938842) (lf 3440925) (lf 3440925))) (node (node (lf 1812127763) (lf 864790088797028376) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1008911876090232890) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 1103512761730449446) (lf 69825364418591) (lf 69825364418591)) (lf 3342673)) (node (node (lf 85772310036618) (lf 810742501396086812) (lf 85772310036618) (lf 85772310036618)) (node (lf 96111964126363120197550110) (lf 14631403610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13503584176538181550126) (lf 134706147213382) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 105562444922904)) (node (node (lf 160531180961796) (lf 125354795581468) (lf 160531180961796) (lf 160531180961796)) (node (lf 1613961) (lf 15436071014) (lf 1613961) (lf 1613961)) (node (lf 17249018089) (lf 8781316788803793485836) (lf 17249018089) (lf 17249018089)) (lf 1116991672695062580)))) (node (node (node (node (lf 1204357) (lf 100064887291958) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 1671340) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 134699301781512) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018049) (lf 693635711173345300) (lf 17249018049) (lf 17249018049))) (node (node (lf 112710479093893) (lf 119856096591962) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 100064014319670) (lf 7449468971) (lf 7449468971)) (node (lf 12618104419007622332438) (lf 1130525562327777302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))) (node (node (lf 83417800140907063963435012) (lf 475160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 119855223881786) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 138000521019440) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 253979) (lf 7896026204447548293148) (lf 253979) (lf 253979)) (node (lf 1153027620231151792) (lf 8265123247394833252438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1666396739890462770) (lf 6493920521460625080328) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 810733698323546123))) (node (node (node (lf 2483101701) (lf 136348502523962) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 1026920782678638644) (lf 11879637129) (lf 11879637129)) (node (lf 6375989323) (lf 1130496974353940492) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 828747003898052630) (lf 3211529) (lf 3211529))) (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 8043744286519220420662) (lf 4362477615) (lf 4362477615)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 999906881764573252) (lf 3522875) (lf 3522875))) (node (node (lf 30238247673875) (lf 125358553333784) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184567) (lf 8265096213702441074752) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029942616103) (lf 134704134553680) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)) (node (node (lf 6510092317) (lf 8043645193033766928412) (lf 6510092317) (lf 6510092317)) (node (lf 178125514752004) (lf 14362329174) (lf 178125514752004) (lf 178125514752004)) (node (lf 2040053) (lf 828753600028393480) (lf 2040053) (lf 2040053)) (lf 98967589650443))) (node (node (node (lf 1105927) (lf 1116998269764829248) (lf 1105927) (lf 1105927)) (node (lf 1044936280432230564) (lf 13691682868) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15101206735) (lf 1130496974890811412) (lf 15101206735) (lf 15101206735)) (node (lf 3162391) (lf 855785094336987158) (lf 3162391) (lf 3162391))) (node (node (lf 663569) (lf 1035913683047514136) (lf 663569) (lf 663569)) (node (lf 12148170899) (lf 1035953270835429430) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 134702523793446) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 1071978764487606342) (lf 3227975) (lf 3227975))) (node (node (lf 1269787) (lf 125359358738456) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1035953271506518080) (lf 12685058205) (lf 12685058205)) (node (lf 136904835916005) (lf 134703328313412) (lf 136904835916005) (lf 136904835916005)) (lf 85771235328024)) (node (node (lf 11476967587) (lf 8265123215508996046876) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1117018066946818144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712130775) (lf 6051198665889813790732) (lf 16712130775) (lf 16712130775)) (lf 819754097556504628))) (node (node (node (lf 1138699) (lf 116557293273172) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1026943872423166004) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 1130494776001740822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244321) (lf 8781505947684724785178) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 125356405587992) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 105561572507706) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 1130507971483648042) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 1286173) (lf 981879287236476956) (lf 1286173) (lf 1286173)) (node (lf 12886466742) (lf 1867980) (lf 12886466742) (lf 12886466742)) (node (lf 16040706222) (lf 1130525565817438282) (lf 16040706222) (lf 16040706222)) (lf 117657073008664)) (node (node (lf 99517413499043) (lf 1116978477951549468) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077577) (lf 1103463281693196296) (lf 15638077577) (lf 15638077577)) (node (lf 2056411) (lf 693631313126834188) (lf 2056411) (lf 2056411)) (lf 100064886734902))))) (node (node (node (node (node (lf 286725) (lf 963870384875814966) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 100067101327414) (lf 15369347237) (lf 15369347237)) (node (lf 1486230763019452426) (lf 1130493675550572552) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2105565) (lf 5682272796012252938260) (lf 2105565) (lf 2105565))) (node (node (lf 1155211) (lf 125358687969366) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 125356406194228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 134702523662358) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162407) (lf 936849888569327652) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 100059450884120) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 125358553333818) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269340878) (lf 1130525563669954602) (lf 123160269340878) (lf 123160269340878)) (lf 3359067)) (node (node (lf 86322065875085) (lf 7084360458003596869660) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 16644669560) (lf 4362592305) (lf 4362592305)) (node (lf 909361) (lf 1130531063778312272) (lf 909361) (lf 909361)) (lf 123154631229464))) (node (node (node (lf 1335431) (lf 117656804573242) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1867948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769924) (lf 1130525561388253192) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3195139) (lf 828755799856988180) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 126459139121254) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (node (lf 1761493) (lf 1130496975293464602) (lf 1761493) (lf 1761493)) (node (lf 3424565) (lf 1071957877793341482) (lf 3424565) (lf 3424565))) (node (node (lf 99516339626117) (lf 125357210992664) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 136354743648314) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007363) (lf 1130525564072607792) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 4228112411) (lf 819740902544556060) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1026943874704867414) (lf 5033730115) (lf 5033730115)) (node (lf 2056439) (lf 6124994647185017716744) (lf 2056439) (lf 2056439)) (lf 112160655245323))) (node (node (node (lf 2483200005) (lf 954868683447631936) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 125356405637172) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 137998105100300) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 738672806958759958) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 136348502573176) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 9150548930943806783542) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 134702523777060) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375425) (lf 127555697705030) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546408279781031942) (lf 981902372551442456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 117660629778496) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526567) (lf 134706147819630) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)) (node (node (lf 10625612833327407104016) (lf 1117004868243882012) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 117111747289283) (lf 9150593986731289870426) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523817079) (lf 828755799051681800) (lf 8523817079) (lf 8523817079)) (lf 105564659515403))) (node (node (node (lf 1122439) (lf 15302492295) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1026937275353301044) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1103489670777962516) (lf 5839167571) (lf 5839167571)) (node (lf 3326231) (lf 1044936278686892054) (lf 3326231) (lf 3326231))) (node (node (lf 11879456905) (lf 116559775957016) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 9150620988537844842550) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 137999849930790) (lf 53332690034775) (lf 53332690034775)) (lf 3195211)) (node (node (lf 50031738740763) (lf 1867800) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 12885934144) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016101) (lf 1130534361507938372) (lf 16712016101) (lf 16712016101)) (lf 98965375057944)) (node (node (lf 15235080355) (lf 1026943870812553244) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504384708614) (lf 1117015861346893920) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117028512710705334) (lf 7010429357724455305228) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 954862086377865268)))) (node (node (node (node (lf 548875) (lf 125356540485686) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 105564659515450) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 1103478674856214536) (lf 120410282221763) (lf 120410282221763)) (node (lf 1810621) (lf 828744804740546580) (lf 1810621) (lf 1810621))) (node (node (lf 1155085) (lf 117656804900950) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 963870381587251254) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 1103489670912180246) (lf 14295802005) (lf 14295802005)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 46732801122323) (lf 125356539822104) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503480342) (lf 125358687567930) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193520556818512) (lf 134702523875376) (lf 193520556818512) (lf 193520556818512)) (lf 3162463)) (node (node (lf 121506572181645) (lf 1026919681556381724) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744825) (lf 119860995244116) (lf 141300197744825) (lf 141300197744825)) (node (lf 860241) (lf 1130531064717836382) (lf 860241) (lf 860241)) (lf 136348502523928))) (node (node (node (lf 1335443) (lf 119856096297018) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 16644407416) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989720716) (lf 1103463281961631756) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3318163) (lf 101165002440724) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 136354743771256) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 981896881167351862) (lf 12819226795) (lf 12819226795)) (node (lf 2040023) (lf 137999044624410) (lf 2040023) (lf 2040023)) (node (lf 3408183) (lf 1044936280431722544) (lf 3408183) (lf 3408183))) (node (node (lf 810733704834072708) (lf 116561923440664) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 1032250) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1099005867797004484) (lf 1130534360165761072) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424627)) (node (node (lf 6375858207) (lf 981870486714007580) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1035953272982913110) (lf 14161584323) (lf 14161584323)) (node (lf 2056419) (lf 7010438362724686807048) (lf 2056419) (lf 2056419)) (lf 125354795655196))) (node (node (node (lf 10000343173) (lf 981890281211904064) (lf 10000343173) (lf 10000343173)) (node (lf 15637880997) (lf 7822284277342989189172) (lf 15637880997) (lf 15637880997)) (node (lf 16040714443) (lf 1130525561656688652) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 747680006213517334) (lf 3162383) (lf 3162383))) (node (node (lf 139277) (lf 85765799510040) (lf 139277) (lf 139277)) (node (lf 864788446912544912) (lf 8486484158687564480566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224362949183415074970) (lf 1103496268921569316) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 999913478834339920) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 1117010363385823256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 9150566950839874437184) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1071984270166999206) (lf 1130514569895690302) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3539327)) (node (node (lf 1335331) (lf 1026937273742688284) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 126458467762266) (lf 15369609413) (lf 15369609413)) (node (lf 8523800679) (lf 936849886690279432) (lf 8523800679) (lf 8523800679)) (lf 117659288002646))) (node (node (node (lf 9739988966106397196292) (lf 963886874261880843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1342104577880973322) (lf 8043744285419708792884) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14430150867) (lf 1130531059751780372) (lf 14430150867) (lf 14430150867)) (node (lf 3195163) (lf 8191291199919214952470) (lf 3195163) (lf 3195163))) (node (node (lf 1204243) (lf 1409048) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 112163071459386) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701903) (lf 1130525563401519142) (lf 69825498701903) (lf 69825498701903)) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 126452293746712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 116561923784788) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523735143) (lf 138003608223814) (lf 8523735143) (lf 8523735143)) (lf 3892510731)) (node (node (lf 1351717) (lf 1035953269090598940) (lf 1351717) (lf 1351717)) (node (lf 15638077637) (lf 16644866168) (lf 15638077637) (lf 15638077637)) (node (lf 25233924214) (lf 7674512144379207122956) (lf 25233924214) (lf 25233924214)) (lf 981883684142137396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 11543756858) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982156300426) (lf 1103486371437723656) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1720444884563640382) (lf 6272586620770541846548) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1206980094371930122) (lf 14630871130) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7449485359) (lf 1035927976698921014) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130514567211335702) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331))) (node (node (lf 46732801155093) (lf 116553870163992) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 125358956036154) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305041) (lf 1103489672657010736) (lf 15101305041) (lf 15101305041)) (lf 3342687)) (node (node (lf 990895282651873420) (lf 810733703289798684) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 125358553677908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 974931) (lf 5460866824533992112136) (lf 974931) (lf 974931)) (lf 94568469200907))) (node (node (node (lf 1089541) (lf 126452897726522) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 7084369478396991160372) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 3547567) (lf 1071957876316946452) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 1117019160485757030) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1026937275487518774) (lf 16040583343) (lf 16040583343)) (node (lf 2040033) (lf 1103509462390210586) (lf 2040033) (lf 2040033)) (node (lf 3391803) (lf 999903583229689918) (lf 3391803) (lf 3391803))) (node (node (lf 7822230220957683957892) (lf 136353133035544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 125358017347648) (lf 12416639157) (lf 12416639157)) (node (lf 1099005867796758692) (lf 16443179078) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424633)) (node (node (lf 4362313753) (lf 1116978477548388380) (lf 4362313753) (lf 4362313753)) (node (lf 1017928978064244931) (lf 126458199326806) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859763) (lf 828747002958528520) (lf 1859763) (lf 1859763)) (lf 85770967695388))) (node (node (node (lf 11074183301) (lf 1035933476740448320) (lf 11074183301) (lf 11074183301)) (node (lf 15637815433) (lf 864790092957876276) (lf 15637815433) (lf 15637815433)) (node (lf 6510223439) (lf 1130488178797658132) (lf 6510223439) (lf 6510223439)) (node (lf 3293455) (lf 828755799991205910) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 981870486713761816) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 1130496976098770982) (lf 14832853197) (lf 14832853197)) (node (lf 3342661) (lf 1071978769453793374) (lf 3342661) (lf 3342661))) (node (node (lf 1677910025) (lf 1035947767908483096) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 123158187999296) (lf 12953559213) (lf 12953559213)) (node (lf 1908841) (lf 1103509464806129726) (lf 1908841) (lf 1908841)) (lf 117656804573195)) (node (node (lf 3422871587) (lf 8043744272225569259548) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1117012562812010586) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798647) (lf 1071931485487415304) (lf 7986798647) (lf 7986798647)) (lf 136350985674872))) (node (node (node (lf 1188963496839159814) (lf 1035944471588290644) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 95669055742090) (lf 8265123228703135580212) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698602707) (lf 1130488178931875862) (lf 14698602707) (lf 14698602707)) (node (lf 3490077) (lf 8781415875692177211418) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 954862082686615576) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 125357210992698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105784551419033653416149022) (lf 1130534359494672422) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375445)) (node (node (lf 981870491076804746) (lf 94568469446684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251522628260181950494) (lf 119860458668122) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040902862) (lf 138004682096710) (lf 16040902862) (lf 16040902862)) (lf 116557292929048)) (node (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 15637979273) (lf 1117019159881777254) (lf 15637979273) (lf 15637979273)) (node (lf 17249018041) (lf 6051207673089068548108) (lf 17249018041) (lf 17249018041)) (lf 98965107228724)))) (node (node (node (node (lf 1335429) (lf 105562444922938) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 14228488276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 137997836664840) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248821441) (lf 7453178241490100633620) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552835717) (lf 15033491552) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 7822284278442500816950) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 1103509462121775126) (lf 14430134423) (lf 14430134423)) (node (lf 3260721) (lf 999890383050162214) (lf 3260721) (lf 3260721))) (node (node (lf 83418980732527781374738436) (lf 8456192024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841239) (lf 15033172026) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913024035) (lf 1130514568956166192) (lf 6913024035) (lf 6913024035)) (lf 3490145)) (node (node (lf 253975) (lf 8264961085922410414108) (lf 253975) (lf 253975)) (node (lf 1153027620231119024) (lf 1026940576169934934) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2023669) (lf 828743704423596040) (lf 2023669) (lf 2023669)) (lf 810733704162213916))) (node (node (node (lf 4630585349) (lf 136348770959418) (lf 4630585349) (lf 4630585349)) (node (lf 15637815463) (lf 819754096684089396) (lf 15637815463) (lf 15637815463)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 7010456384819777716246) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 16643981323) (lf 1433739) (lf 1433739)) (node (lf 1369129474381430800) (lf 8265105215404137693238) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1558297154224275530) (lf 1130494776941264932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 1044942878038360132) (lf 3244351) (lf 3244351))) (node (node (lf 47830836387863) (lf 1035944469373550616) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 1026937276158607424) (lf 16711622839) (lf 16711622839)) (node (lf 57731273252903) (lf 138002669437008) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 4362280977) (lf 8265006121918684200988) (lf 4362280977) (lf 4362280977)) (node (lf 178126521409540) (lf 1117010363788755030) (lf 178126521409540) (lf 178126521409540)) (node (lf 2007269) (lf 747672309632122888) (lf 2007269) (lf 2007269)) (lf 98967590363188))) (node (node (node (lf 73735) (lf 1116998270033264704) (lf 73735) (lf 73735)) (node (lf 1044931881714614408) (lf 1117004869854494772) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15101206733) (lf 1103478675661520916) (lf 15101206733) (lf 15101206733)) (node (lf 3211543) (lf 882806692101259286) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 10469212184) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 15302311990) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 138001058676774) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 8781695136252470034526) (lf 3260743) (lf 3260743))) (node (node (lf 32437539397651) (lf 15033171992) (lf 32437539397651) (lf 32437539397651)) (node (lf 12684992669) (lf 15302393920) (lf 12684992669) (lf 12684992669)) (node (lf 15638257893) (lf 138001863196740) (lf 15638257893) (lf 15638257893)) (lf 11543830552)) (node (node (lf 12013838499) (lf 1026940572277620764) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 125359358984288) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712130743) (lf 6124985642184786214924) (lf 16712130743) (lf 16712130743)) (lf 98965106671668))) (node (node (node (lf 106507) (lf 981902375571374166) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1008905281033994292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1103475377260806166) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 1071941381092065306) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 1035926877187244056) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 116561923440698) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 1130511270018580522) (lf 123710025195727) (lf 123710025195727)) (lf 3539285)) (node (node (lf 1946378261) (lf 125355869569052) (lf 1946378261) (lf 1946378261)) (node (lf 12886466734) (lf 136354744336504) (lf 12886466734) (lf 12886466734)) (node (lf 131407076245678) (lf 1103509465611436106) (lf 131407076245678) (lf 131407076245678)) (lf 119855827861528)) (node (node (lf 125905692565667) (lf 954862088592457780) (lf 125905692565667) (lf 125905692565667)) (node (lf 1908873) (lf 1103464381204840456) (lf 1908873) (lf 1908873)) (node (lf 2105595) (lf 8781343810401557757964) (lf 2105595) (lf 2105595)) (lf 864791193073483830))))) (node (node (node (node (node (lf 548869) (lf 963870385144250422) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 981884785868357686) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 1103473177297993736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105533) (lf 6124994653782087483412) (lf 2105533) (lf 2105533))) (node (node (lf 1269899) (lf 1035945571099918422) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 1116991672091082804) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 186922681532436) (lf 138001058545686) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211559) (lf 1071957877390688292) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 864791188308672536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 116556688949306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610177982670) (lf 1103509463463952426) (lf 122610177982670) (lf 122610177982670)) (lf 3391835)) (node (node (lf 103914386186389) (lf 918833290499489820) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 8043744303011894837332) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449944145) (lf 1103512764549021776) (lf 7449944145) (lf 7449944145)) (lf 15301926936))) (node (node (node (lf 1597575) (lf 117657073008698) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 136354744074360) (lf 12282290339) (lf 12282290339)) (node (lf 936861435992506508) (lf 1103509461182251016) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 1867911) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 9150449851752004452406) (lf 12819243183) (lf 12819243183)) (node (lf 16711868629) (lf 1130500273828397082) (lf 16711868629) (lf 16711868629)) (node (lf 3506485) (lf 8781695107665167712298) (lf 3506485) (lf 3506485))) (node (node (lf 117108525670533) (lf 12885426200) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 15301853242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007331) (lf 1103509463866605616) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 6375596059) (lf 864776894657544220) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 123159664394326) (lf 5033746499) (lf 5033746499)) (node (lf 2023651) (lf 6272568599774962565128) (lf 2023651) (lf 2023651)) (lf 954848891969896476))) (node (node (node (lf 4630683653) (lf 963875882433953856) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 12080070708) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 1130514566540247052) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 7674584207470803320854) (lf 3195149) (lf 3195149))) (node (node (lf 927837190414745734) (lf 94568469200920) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879686289) (lf 963870384271835190) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675210) (lf 1130507971080994852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408193) (lf 130854232637510) (lf 3408193) (lf 3408193))) (node (node (lf 118209782145171) (lf 1008923970718318616) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 8265123235300205346880) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135805726941351) (lf 138004682702958) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)) (node (node (lf 10625756948515482959888) (lf 112160656048156) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125907840311491) (lf 1008926171754922074) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121147495) (lf 855785093397463048) (lf 8121147495) (lf 8121147495)) (lf 13691617419))) (node (node (node (lf 1237127) (lf 1671179) (lf 1237127) (lf 1237127)) (node (lf 32438747488291) (lf 8486457135990288580660) (lf 32438747488291) (lf 32438747488291)) (node (lf 6107603027) (lf 134700107087892) (lf 6107603027) (lf 6107603027)) (node (lf 3490073) (lf 1071957876451164182) (lf 3490073) (lf 3490073))) (node (node (lf 14026940553) (lf 117659287601176) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856916) (lf 1035927978309894198) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034767) (lf 1130514568285077542) (lf 53332690034767) (lf 53332690034767)) (lf 3244363)) (node (node (lf 50031738707987) (lf 136354743648280) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956087) (lf 1116998269160849472) (lf 69823350956087) (lf 69823350956087)) (node (lf 1908965) (lf 138002265882694) (lf 1908965) (lf 1908965)) (lf 100064618266648)) (node (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504854511622) (lf 15436906598) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929)) (lf 963869285364187188)))) (node (node (node (node (lf 286739) (lf 1035927978913873974) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 119858310889530) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439491) (lf 1130500272620437512) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153058959936684220) (lf 7010438369321756573716) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 9887580933094851559428) (lf 117657073336406) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 981884780365168694) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 134700241305622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326247) (lf 882806693175001126) (lf 3326247) (lf 3326247))) (node (node (lf 29139004497941) (lf 12214255640) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 14362001466) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321437) (lf 138001058758704) (lf 15101321437) (lf 15101321437)) (lf 3244383)) (node (node (lf 846763051944411276) (lf 8486313007608072929308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 123159530176596) (lf 141300197744817) (lf 141300197744817)) (node (lf 860209) (lf 1130534363252768862) (lf 860209) (lf 860209)) (lf 9060728856))) (node (node (node (lf 1597587) (lf 123154362794042) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1409150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1130484879725854732) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935))) (node (node (lf 647199) (lf 15301927038) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 13691699254) (lf 16040452267) (lf 16040452267)) (node (lf 1843413) (lf 1130514567479771162) (lf 1843413) (lf 1843413)) (node (lf 3424567) (lf 1071957878195994672) (lf 3424567) (lf 3424567))) (node (node (lf 954848892909928580) (lf 15302492184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 136347898544186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099005867797004452) (lf 134702926594110) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3252619)) (node (node (lf 4362330137) (lf 1008892084880883740) (lf 4362330137) (lf 4362330137)) (node (lf 15235326147) (lf 15302574166) (lf 15235326147) (lf 15235326147)) (node (lf 2056403) (lf 675614715594063880) (lf 2056403) (lf 2056403)) (lf 1035913685262712860))) (node (node (node (lf 10000375941) (lf 1008911876090232839) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 8265006135112823734324) (lf 15637717129) (lf 15637717129)) (node (lf 16040845519) (lf 1103509461450686476) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 864776894657298456) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1130525563267301412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178821) (lf 1044949475108126800) (lf 3178821) (lf 3178821))) (node (node (lf 117659959222406) (lf 117656200593432) (lf 117659959222406) (lf 117659959222406)) (node (lf 1414164371814563866) (lf 981890280339488832) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108013067185963174) (lf 1103496270666399806) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 9059893259)) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 1035947769519194202) (lf 15369674949) (lf 15369674949)) (node (lf 8523800663) (lf 999900281473581064) (lf 8523800663) (lf 8523800663)) (lf 117659287601163))) (node (node (node (lf 9739988966106397196292) (lf 981901273039798283) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 8265105214304626065460) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698586323) (lf 1103512760522489876) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 8560289131788860375062) (lf 3244315) (lf 3244315))) (node (node (lf 1543675923) (lf 819754091852234776) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 963875879145439290) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 1103509463195516966) (lf 69825364451415) (lf 69825364451415)) (lf 3211601)) (node (node (lf 85232590957989897410068490) (lf 16643981336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 981902380201885782) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927727) (lf 134705744511046) (lf 7449927727) (lf 7449927727)) (lf 9328607256)) (node (node (lf 1315079680977813508) (lf 15302098972) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14027366537) (lf 1867902) (lf 14027366537) (lf 14027366537)) (node (lf 25233924200) (lf 8191020978444014092300) (lf 25233924200) (lf 25233924200)) (lf 125356406267956)))) (node (node (node (node (lf 1106053) (lf 1116992772475125814) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 12886310976) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 1130507969201946632) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1720444884563509310) (lf 828747003763834900) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 95118293082253) (lf 1117012563415990362) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 12214288438) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 1103496267982045206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801))) (node (node (lf 46732801187861) (lf 119852807700504) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1035947767908483130) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821457) (lf 1130511270421233712) (lf 17248821457) (lf 17248821457)) (lf 3375457)) (node (node (lf 8117414155484147122316) (lf 7084369465202851627036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 126458065109076) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 974899) (lf 5682263782215928414216) (lf 974899) (lf 974899)) (lf 94568470110236))) (node (node (node (lf 872488965) (lf 475143) (lf 872488965) (lf 872488965)) (node (lf 15637733541) (lf 7822239241346715402292) (lf 15637733541) (lf 15637733541)) (node (lf 7449747535) (lf 1130493675819008012) (lf 7449747535) (lf 7449747535)) (node (lf 3383707) (lf 855765297758978068) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 1117019160754192486) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 116560447045686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136354475983060) (lf 1130531060154433562) (lf 136354475983060) (lf 136354475983060)) (node (lf 3440955) (lf 1071961177267748926) (lf 3440955) (lf 3440955))) (node (node (lf 954862087519248516) (lf 981901273039798296) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 13691781184) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 16845832262) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 6509797401) (lf 918839887569354780) (lf 6509797401) (lf 6509797401)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691)) (lf 85771236130844))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (node (lf 15637880969) (lf 981896881033134132) (lf 15637880969) (lf 15637880969)) (node (lf 1513262256791076880) (lf 1103472078591655956) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3326223) (lf 765694404723032086) (lf 3326223) (lf 3326223))) (node (node (lf 5435957257) (lf 1008892084880637976) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 9150593966940080570422) (lf 12282405043) (lf 12282405043)) (node (lf 14832853149) (lf 1103478676869480486) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 1071984267011932264) (lf 3162439) (lf 3162439))) (node (node (lf 1677893641) (lf 14630469656) (lf 1677893641) (lf 1677893641)) (node (lf 12953559197) (lf 9150593972437638709312) (lf 12953559197) (lf 12953559197)) (node (lf 8121032807) (lf 1130531062570352702) (lf 8121032807) (lf 8121032807)) (lf 136348502523915)) (node (node (lf 6644097059) (lf 1026938373254332444) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 1035953273654001760) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986667575) (lf 5534689831825006821388) (lf 7986667575) (lf 7986667575)) (lf 136350985707640))) (node (node (node (lf 1122437) (lf 14227767307) (lf 1122437) (lf 1122437)) (node (lf 94569476931722) (lf 1026940573888233524) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 1103472078725873686) (lf 14430134419) (lf 14430134419)) (node (lf 3178785) (lf 936849887898239002) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 981883680853491736) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 12885426234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658228184424664121374) (lf 1130500274902138922) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391829)) (node (node (lf 119857237680266) (lf 112161730035740) (lf 119857237680266) (lf 119857237680266)) (node (lf 106115691372719) (lf 1117015866581385312) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040902830) (lf 1103496271471706186) (lf 16040902830) (lf 16040902830)) (lf 116557561364504)) (node (node (lf 12148056227) (lf 136349911810076) (lf 12148056227) (lf 12148056227)) (node (lf 1908945) (lf 16644030584) (lf 1908945) (lf 1908945)) (node (lf 16712016057) (lf 6272586616372495335436) (lf 16712016057) (lf 16712016057)) (lf 98965375664180)))) (node (node (node (node (lf 1597573) (lf 13690683403) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 14631141466) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303889002688) (lf 828752501322055700) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 112711552966797) (lf 15033171979) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 8043645207327418089526) (lf 7449468967) (lf 7449468967)) (node (lf 14967038103) (lf 1103512760656707606) (lf 14967038103) (lf 14967038103)) (node (lf 3309873) (lf 8560289140584953397286) (lf 3309873) (lf 3309873))) (node (node (lf 99516339626131) (lf 112163071459352) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 123153758814266) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 1103496269726875696) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 516127) (lf 1026920781068025884) (lf 516127) (lf 516127)) (node (lf 1153027620096901296) (lf 119861129461846) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2056437) (lf 7010429355525432049672) (lf 2056437) (lf 2056437)) (lf 819740903148535836))) (node (node (node (lf 1409392645) (lf 9060728890) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 864790088797077556) (lf 12416508041) (lf 12416508041)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 693636810684973078) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 1026938374999162934) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275482) (lf 1130496975964553252) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 1071964475802632260) (lf 3277119) (lf 3277119))) (node (node (lf 47832447000599) (lf 14227767320) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 116561118134336) (lf 12953526453) (lf 12953526453)) (node (lf 56631493189671) (lf 138003608961118) (lf 56631493189671) (lf 56631493189671)) (lf 3219847)) (node (node (lf 6509764625) (lf 105563585773596) (lf 6509764625) (lf 6509764625)) (node (lf 13758931139) (lf 1026943874973302874) (lf 13758931139) (lf 13758931139)) (node (lf 2007253) (lf 7674593206973476683784) (lf 2007253) (lf 2007253)) (lf 100067101990966))) (node (node (node (lf 188423) (lf 105562176995392) (lf 188423) (lf 188423)) (node (lf 1044936279761125512) (lf 112162266660916) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15101206673) (lf 134702523645972) (lf 15101206673) (lf 15101206673)) (node (lf 3227927) (lf 101165136658454) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 1116978477548142616) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1117018064128245814) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 1130507971215212582) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 50029725442067) (lf 1117015860944044056) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 125357211500608) (lf 1564735) (lf 1564735)) (node (lf 15638257893) (lf 1130517868833275972) (lf 15638257893) (lf 15638257893)) (lf 11542921227)) (node (node (lf 15235063971) (lf 8486484144393913319452) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 126458870415456) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781975) (lf 6272559594774731063308) (lf 16577781975) (lf 16577781975)) (lf 864790093830291508))) (node (node (node (lf 221195) (lf 981902372551442443) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1035953270701211700) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647172) (lf 1130496975025029142) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326241) (lf 8781559990880253329434) (lf 3326241) (lf 3326241))) (node (node (lf 12013723795) (lf 12080021528) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 119860458373178) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708973774) (lf 138000118366250) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359063)) (node (node (lf 1946378253) (lf 11544002588) (lf 1946378253) (lf 1946378253)) (node (lf 105565935550638) (lf 15302492286) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407076245678) (lf 1130534361910591562) (lf 131407076245678) (lf 131407076245678)) (lf 119852807421963)) (node (node (lf 125906229436579) (lf 981883686356729908) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309071496) (lf 1130485978969063432) (lf 127557309071496) (lf 127557309071496)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413)) (lf 864791193341919286))))))
set_option maxRecDepth 524288 in
private def p30506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33642d685a50b3e095c125854b1a5214bc29d8be69a2f0e9c24a83e887eb3e44042869119b205747de83f519ee074c14f80611f7e3ee414f80610d1218a43288f6101650fd60428fb919b20a7c03082ad04ea09fc1be838104f20ce417d81cd04b2096c10e868d0c5a0fd436f8d171a360e8c7e0c54107c53ef603f8081194e33dc7a682ad005a09e27dac061043a3d3c0e68cf7055a09e27c8c15d1f721a4466c829f00c23e4461f8f6500fa33dc7da8fbd1f8202cc1c080bd1ec3066c0ce8ca71ec2320a7e0c1d3053e018432886290d123efe10f85411a353ef60668c3e9f6b1a440ae8cd91f223d9467b81d3053e018417d821d0d1218a43288c3f00fa3ee47da8fbb819a02ca7dcc4411a353ed67da8fb70336329a7dbc0871ec13ed60ce8c829f6703b40798f4d19493ec6036800302813ebe04782bd1f5b191c34cc73f0d313eae0458445018d3e867d080b29f531cbc32f4fa7892a321a7d2c65f1f471cbc3284fa18ca63c1c0a0469f8c5a1a7a7cfc1a3034e326a7cec00707c53e6e03f808119491a4615886010bfa1a4232dc73d0cb53e4e02f803b01a605547b7c06d1eb702cc7ad86389eab12540a246718e4a19c2315c6010bfa3d520aec6010c563e4c042815d01320ac47b782831f33078413c4f6387160c4c1bd40999ec618ac04c8d2d1efb0a9c7b6c2c506f902660ae8cd319ea073c7c980850c56180415c8283055a09e40168f4d197201fc04c80d90d6102661568f93010a09e40128099085e031a358c29100c202cc7af8651070618a41bd868905f608720aecf930c560a0430085fd02ba0ac4348c38106fa0c4c1cf415d9f2618ac1408d2d1f3230ac06a827f1a1633d40e980611eda05ec7c18cb900a2026404280a3051e02047b186b106f60e0c15e869d0d2e36243118423083a18843488d651afe09a401e83a502ba00527b9cf730d093dee0d181409edb3db47cc8c2a9edb3e4c3158f6d056233d406082811a5a1ac41bd83831ef91ac67c9862b050234b413f8d0b03a60a3c17d8f7b0d613e661258d469e1b0af4786821c9f2f1cf43424f6d9f2618ac14086010bfa0e047b6837c9edf0a9c7b7837c9f2b1cfc3364f938c563e44153837d0c563dbc7c8c6011f1f0a1c1458089055a3d4a04cc62b0c0202d405c837d05920264143828b1ea7076c13c40998c5602e41be82c91a5a0e0c7a980bb016a18042fe85fb0132038c06f84151b120e7c6158d7f1ec60c4c02e808319ea0a4434e4f018bf6107c20e8d751aca3624031843307463e2c6c7844b0a06141c28484911e013e3639e86d69f1710cc03181a70166193432886230c521bb436d845709ca0f827c4c66d1f0f1cfc3274f858cee071a7c1c5fb1f03021c0bb4f578b6216940338069065a3d5a7becf7d02ae05546388ca11eff03d40a44f7d81b23d8c03081c50cf618a431e80749ef7018410e86850c4618e406a8f631ef60554001806c9ef701840aa8141043a3de633087250d153dde0a0806d1eeb196c7b9c73d0c713dc639f86589edf0e2c6a34f6d86720e7a7b2c0891ec93dae20e84149ed318b4346462b8c5628927b3c68d016618b432a4f618bf63d827b2c2ad04e93d8e2fd819b033a32e46508f5d810e3d827a7c1d304391ac63588ca08c573d3c1bd8f531eba02f4062828d05620a9c1568cf51a5a342c03080810c563d8c0cd8cb89ec717ec0bc80fd033a32827b0c0fd02f118ae1c1862a9ebf0af405986971eb71cf4326469d81ba0af434b86230c9a02cc2198d748c5717ec06c82bd0d2e1a74311862b0c9a19f40598f591b1e140c28481c902f63d6c0bb8cb89ebb3d3c1c04f5b82f605f40bf8c7118a2013c0504f59887e35d27abc0c107013d4e05c83809e9f3d3c2fe85a50b3e159419e85f89e9f3d3c7a98a2c9eab0e7c1be4f538aaa0d7c7798a2e9ea33bbc2f44f4f945a364c2d685a50aae15245154f0f84123c3a7a6c5fb1e5b021c0bc4ef38b8a3bca358c3151a8d18d631a86b083cb3cb435941e383c607942dc4f4b890218ce37d85ed0c661ce27a4c5c51e8e18de31b87429e8f171430b4f4585ce3d0e39986a38e821a8a79fc7330bd91b262e08f3e8c631cd431886c9070d18de31b87310bd93d0623284809e7f0b5c1794f3d86fa3cee06285049e7316641734f378b8a17b279ac1dd00651b1631b86c49e671be42404f318ba2185a355c7450d553cbe3a18f2d8e8a1a82795c2d105cd3ca609f83088ce719cc37cc7370df1199e31986668e0b1d143824f278c621abc184472d8b361c2439b872c9e4b1bd437fc7450dfd1a9639b86a49e4700b401785289e43175c09f84989e3f16b42d08ef49e3b0aac1394f1b89ba0f542124f198bd23c5e28687350e6e1c6a296c5bd0a593c562e88367060d3c4e232847e9e230ab41394f0f8b820cfc1a982f096f32df42ab8b789e1b1a1439e86969e170d543074f098dba3c1e392866083bf02fc061803283bb07740ef85b89e0b113c063447b81f611ea386c73d0e193c0e26c842c9e030f8477fc4570dae1cf43764efd855215f277dcc1f0976309277cc08b0756106c22284109def13841ae860e9deb0d5c22fc4e10c1d116e22d845f018d3bce2f58ef18c2a3bbe3988eed8e8a1d0a775c5c90bd93ba62e585ec9dcf11c423980329dcb0b541b0834a9dc70784155822e9dc3139476fc46b0979) (ReplayFast.packedGroup 6 0x21413e8274a0a30aa42bd4fd59faa02ca7c4c64f016519661a480b31f1205a208dc03900ba034c0be806f0cb2046a827ccf70692344a826c089132109ee044827b04ed412e80181c4a09316b42d2854ea08b4004324504381e6050281fc4e517b940c6153837ca05f0204134501f86c60e1a35ac7410d69403e02e80d3033a07140a08fef9f5219ea7f1c6f31fbf1b0c3254a69810a03841408fe293230784155827891ff3e6447f8a69022226427cccf99021e04544e84f99927e045c46e4f93993618446504ca78e4a194a39ac4671e951c1e2e285ea8e071d1c37bc7410e0d1b1639b87348d67195405945718e061c7c3a5432b8e821bda0bcc2d305cd05de3598fef0ae23edc1958c8b033a017c689900f0c0217fc2fd817902ee00b401780f703321b1467d8ca71f2635647cc842f087a10646a64f99851e020406c80b30c9e34c42c4873f1aae1a4c120826b03a6337a7c9cc8b0bfe16942fe85af0af611242278d511aa614646a584a30a1612545d34ca79a2633ec14780c5194e0acc66f90391fc1329e6898d59056e34c42c482411aad1b167db8c8b033a17ec817827904fe027c062828d055e331c20a8d591a9a020c21e8f931a62162460b82571aad0cae7db86010bfa1b14653900f0c0216c42d28331065608ac7cc823306720a0c80f46c5a01e18042d885a50706407c5748331065608ac7cc86c48ae33fbc65585711fbe2ba61c18ae920862cb27efc5fd0c021acc7f78cab0ae2329e1cd90308ae315c43598ca71fde32ac14985b10b4a0bec1158ca30652018419c8fdf055e32e40cf838501b221647af84411959407e5088a2f06c6285a7efc061194a3e6c7ef45719fde1acc80f85711945407e655900f0c0217f47cc901f207e28445178363142e0ce41cb503f8c0240fa80fccab0c02407c81fc283046632a2818cae915ed407e8248a108ae31acc7f786010bfa085c1cd8570a01f18040448085050e1f4a7fac0611e9e08747c88ca48ae33fbc65180610d66329c6558293033e0e1406c8af710b22d9415e8f5f06de1a6c217872f0d12088c2bd857119713fbe35983f52046403c31546c584660a0a359c5b10b4a1acc81186c5196e3edc8188ff506fa0cb4162822d0aee407c5154cb78d6632dc1bd838b195132de36286b32046167c2d285fd1fde0b141c58f65194a40fc11e822d0bf232dc5158557145940fe65182971fc214dc2b6857701313fbe3598f6da0460df2362c6b320463db451746b3a07e167c2d885ad0b4a1acc6559045058a2ba4362836320960ca4118823d1fdd412e2cf85ad048a094c7f7c52f17dd1b1681f86b3195641141628ae9057e16c42d28fef045a1b141944fef8aee3fbc65c50458d6632ac81f859f0b6216b42d28a2f06c60dbc50b8a0906720ca4118823d0a5e2892359d03f0b6216947db904504720cc43598ae9058a4126517836f14112ba6574836106de2d92574cae906c62a92359c5ad0b3e411412282530a5e3edc2d885a504720cc43628add207e0ae416a86b306991b162d6859f048a094c297904716b91ace1c386c50d65411e1628a24a08b3edc81f85b10b4a0cac82282c5145e411c50450458b621694195903f208a2a945b2904786de34c2822c5b10b4a0cac81f8d3106c60d84574503f8b6216945968a11058a0afc57b837d208e3edc822832b207d41162cf85ad2089411e2cf85ad1952411612282530a5e2c8a821c367152d41067a182e4a07f2a5c1b38d30a07b09bc34a872f0d1240ee7b590398a6e15d281bc5cf09d6185a81ac2d305c940ce6a6843d1ab140be043902ea063408c1c0502f84ee40b60168f4ca05700f403850298d521b3439d8ee8a04f0b94812c6a90d9a1cec2f65023856a408615383f4a03f15b40ae501d85aa0dbc1a6501b856a4066224857a8e871d143a18f468cb3196439f863a9df73bec6005017889e15ea80ac449018d404e147829119a932fe7df8cd519fe088c10e853d039e34241278cbe9f6714dc2bb4f5580be341467f8fb303563d52808c3a700293f4e18a838098ab037c7e94c3598aa30bc0be8c3498ab06040bf8c54a01f0ad47fa500d80ce0c540a44ff985a63fe2358c089055a09e40e686b0a017074c2a08224a01302cc803cfa31e9d40163978688a00719ec800c72f0c793ffe0aa81c49ffb017c0598fa502893fee06e80b29ff30b940f2834c9fef1d143594d718a7615046b84ff59fea0df27efc1d31fbe3d3a7fac33907013fce2fd808b082a311420e8d6a9fe311046724fef96c215b45b24fed9e8617aa7a2cf450bd53fae67385411acd3eb67d680929fd31cfc3234fe799d6343c61c43f582ba16141fa4fe58ada2f4a7f1c05101413f86040806103a63dac7efc26b0d0e3f7639f86929f473e8c3444fdb80c23daa7ecc19b02fe3f5e05980911fab193439e86449fa7021402580a09f3b18042ff804b009a065a687c4451a1d18be21e84411acd18b637080b30c5e195a311c6850d1a188c31686390dbe3e72314c6291fa319440594fcf8b16340a7e6c0b30c9a194431186290c721b6c7cecf9d00e13f2e05983e30ca23f2639786da9f8f09fc13a4fc58d1a1c4c36f4fc38b1633aa7dfc06100c633927dec21f1f23073413c4f6b83a6087a7b0c3a707c534a61d383e89a1f02142fd8f6a87eb0fd468780d3181d343e348815d1a1e)) (q (ReplayFast.packedGroup 6 0x35b41d390891aa6058c68286610c8e3e7a7ebcf4f1f66188a330c38102ce35ec1d3843100ba19847eb5091871634fa330c2fb1af610c406b807f00ba1b6c36e872f0e4a194433080b3052e33b4315c31f208642da0b1c38105f60df46c080d700fe01744c8827919da07340ed8ccf007601c431c873d0c4200540b1862aa113059c6b683a7017e10c406b807f00ba06941338d050532402605986510e5e1b6c7ebcfb307c5099e02e899104f233b40ed829d210a333a0b3c16708a6099c15782b305520a3406280bd0976069c010807f0bf63f5c687841907423f6481e805d0aea14dc8048b0b19c9402602e843f0c52402281ec0d5019630fa804c05d21113f660d3807f00ba430467f80cb006e10fc8434fd7855e0acc14680c500ba34045858ce69623035421f853d1f992c2e0e9903c82cf099c15a828d018a02f425d85fb02ce352c6a68d5108320e84868416784ce0acc154828d018a02f425d81a700fe17ec0b38b0b08320e8481c81a700fe2c446908d6b01aa10fc7e64b11834e01fc02e80d7086a434484a8ce4961701746bc8ce701ae10d40e98627a0723d9a133d0190af6008413384bb0bfe16942fe85af089a359c86d84a3216e2c4424a84e90a322c2a133d01921be059c14c84bb034e008403f805d1af2035c21a80b30c9a193c39e873f0c721a4c6bc80d70c4d059e25d81a700fe17ec0b382670116113401384188c4f189c1344f8b8922052a313c05d2131099e25d81a700fe059c86c8fd919fd059e6bc8435219500860b2816102ce099c0108f8b056a189c6a94f8b9936189c8048d52804305840b2807f00ba00847c5845321560a3415a909b2122032c01b8fd6a023009c0634f8b804201fc2ff85fb2022022c226841508320e841d5842d011a42ac14682b521363e2c6a550aba1be404601084bb04ce059c0b090b71a9a0ad4804c38106fa0bec1c1909e804312ec2fd8349219e009401080270182030c13c90aa84cf059c0b282670c4e354c15a86479fa634fa315cd8100fe10c43158d05052e4022315cd81086201fc04482750d620b14692462780fe0d24682808913220abc86c827919da35ec0e681db053a333c01d862720323602313c05d01ae10c4059864f0e7e18948088d6c84cf019c86782671a960ad4870426780ce433c25d816702c2059403f805d0bf610fc31590e308a6112480d909b1a9a032c01b808b08320e8404886490c8e1cbc39f86270c9e005413380b2a1c712ec03390cf0bfe17ec86d808b089a105420c83a1075610b404690e1051a0ad4868909aa1c312ec86d90df889a15ea86dcd4d056a436a315c62b0892435467d90dd856a15ea315c0670bfe17ec86e808b089a105486c841919f60eac15a8fd3085a031c070862aa1bb34046a682ad21b73f4c69c50cf89760d248678cff1ace436604482af04f200c42fd844d0831433e1a481651fb1432e02e8d011af202244c882af01ae432a7ecc43f00fe017486784530892435486080d3006e3f6486bc28d0af5435622490d3855e15ea867c43f097601fc2ff85fb219a022c2268415083200c41d083ab085a023486790d121820abc13c50d180fe3e2e06b8f8aa19f0a3414980c704f2038467b50cd80ba3404069808913220abc865c27919ce076c14e90c999964216059803b2109431e6c7849519412e8e2d785a5094617ec67d8c7f1a0a342c24a8611174543166268d0f1b01430e6288d0f1b11426e6a98d51188612ec84d50c19a0a30ec68184bb1a1e340285fc34902dd42f602e800700dd42ee8268cf88caf195c05950b9869209b285bcc9b0976325285ac72f0c4d3e4e7d88cfb053635626a4c419215a0eac6a444f99f3617ec27c8b1b02de03cc7c944f9a0ba0d2463f8d050c22125427c4c5b82fa316a859c05d02aa050a857c05d215d2c462d784e30b4a128c2fd8b1b162212ec858c4951929278e2fd86110976278a7d8c2991f6142be05990ad8c9a1cf431c805d205542ae20c8d00a1533d8c69f50a7a0021bc2852c2990692428e009826e9f9b01747e650a1892a3ff284fc155201d410e0aa90428c5f18bc6ba84391afd427632680b2a137343c6a65099800a01c2506c3850692283284bd067052633ea84ac1d31ecd424e1a48b12a12310fc6a5508fa11e0a7c1508cdea11f33d414e8d58a11b334c845c03b00e1422636d83e2a10f02cc842c64d0e7a18e403850838bf633ec680861109762f3a840c5411ed541fe308834916593d9e7b3821ea0fb16b42d2855316511d0600380708e571d04395859a95a317ec568836106ce2c6a54fc5fb153e2d3c1b78af0a0e70174839507b86920dca7adcf5b00e941e6069907780ba01d283ac4910a121402839c03b00d941c60aa80d305223dda837c5370afd41b6685827b19a541ae2ff85a50bfa16bc040807d010630ec6808cff1a1e125425185191a06142c441506980ba3dba833c299051e344a832c05d007a01ba7d8c2a11a153dde02e8fb10e261a3410e800f000a3dda7d8c05d0c82198c7d84f5988863d627d1cfa304452b462fd8ad106c62a3a831c43b0165418615383809f0f3ea43374ae995d22bda7a9c01501663e1c3124cc3998633dc0448f52a0bb417465c427b83b609ea82fc067093e052a82ec3491a151b4e39786d2a0b7076c14350598546335282bc0f52019415636186e0a0a7) (ReplayFast.packedGroup 6 0x1104045807f1a0a2644676829f0a82312c1ba8d53034a2caa625c0951a0a09bc06a8c4b05463492595cfcd1ad909be069826e963f33b46c785ad0b4a35b4587c5530e4f150459446298546414a137c0951af609bc3148d528d7f33b485486908c53008404a83f50ae70a9c848837c86eb01fc02e808913220ab4676827907020a7c0e682fb043a1a343898655033602ca137c021012a363c21e807f00ba069415080b30c9e1cfc349826f209a42e4682426f804202546c7843d00fe069402e82a10166193c39f869319da0dd4682834903a609ba1bac0950042363c21e807f034a017415080b306ea161469243758c9a1cf4322809500fe0a8c8298163a13231320afc15f0029025606980950042058c2b983750c560a6c7ac81a700fe0174059864d0e7a191431486911a26162c84c909a8c53008404a81630ae60dd431582a519fa160c6a88f631a790dd60d3807f06920dd415290ad06ea0a94314437580d2022c1ba80c901aa032c06b80c7218611143088d210d7e035c04580690192031c2228d6b01aa348429c823d1b091afe2d685a5165608f42a4437585320dd4314d07f1eb20a6402e80b30c9a1cf43228d2d0c52164c6a382411b2518a684c90c286eb41fc67e8f5900ba02cc32987250d7e193439e86ed0c7201a46ba8d890c520dd417d8fcd0a6e08bc0ec908c8ae702540b180210ae61c9c58780d50196035c84d82a720792c3e0108163012a15cc393808b0bf6031420c83a1051a3d640d3807f00ba02cc328872f0db64084010862b00ba352c7e08cde8e4f022c2fd80c508320e8414685a50b5a154c1328f59034e01fc02e835f06920adc39380b30196035c7f990c30c222cac2a08fe68e4f41fc328872f0db616942d685531eb2017467a8d75161e13bc1f0457381a602540108fd90ae61c9c7ac807f034e18ac14d805d01661944397868921020fd466f472787ea352a2b9c0211eb201fc0d380951fb218ac14d805d0166194439786890c9a1cf437681630bfe17f467e8d590c522c7c03f81a70536017405981610ae61c9a808c37d071634da6acd09f1ad515ce326873d0cee15cc28590108e4f337c6ac837c8ae719543898727053615042b950ab85f60e0267ec08b0bf633f284fc29b00ba33ac6a881d30a820e0417d8224a023352c1be838303913f660108163012a069c03f834920fe3f6406580d721853f6667a81d305323d6402e80b31e03193c39f869304d133f622280e920221062587cb2b0a7a364c1298d468c5313a422b40958b4a16bc04a8629209a33fc67d82b107020df417d831f070631fc25180f3092a427c0b08b0e8c53008404a862b1eb2069c03f862919fa0a3415682a31a96337c689854101aa3f3267ec629004202543158163189633f48478295053e0df466c8d598716337267ec5fb011609e401884170832111413a85a50b5a154c7ac81a700fe0174059864d0e7a191484c8f01083e027c8558b0b8ada2ca40b089f48c5705746ac4629812a058c0108f59034e01fc02e8d0b19aa33ec14f8b0b189618a43154b0b8042342c66a829f19fe058c04585fb018a10641d090d11fb118ae32f838105f63d5463f8fd319f102560b1808b00423d640d3807f00ba17ec31580c5051a10641d58095209a0a9467e8cf7007a0354843409582c6022c2fd862b018a1064018828d16160a8c13b8095215b035406b903da07a343c6904095804217ec0b1808b08320eac20a8f59034e01fc02e80b30c9a1cf431c902b0c2242ac6878b2d00fe0174059864d0e7a19140b080950b0a30fa855c5ff085a027c85589f8a05701748158d64961700845858d0a8c57058c0108f59034e01fc02e85fb189618ac8268cff1f6202cc8648ef9215a33f2864d04d1a063d6403f81a700ba3ec405986550e261c9c68586110ae614e4684823d2047162c67b4c4b8116032406a80cb01ae430413c8025018e11146909053189518ae010835f211e17ec0b1808b1eb2069c03f805d0166193439e86450c561844585827504f200c420b9023215705845965099806e024a811c05d0166193439e8645012a3c0404f89f89e0330e46228bf38a823f32585c611004216942d6855319fe33542a08bf28c57022c03f85fb1a1609e401881db082e334c780803b012631420b1c4bb0c56408c25d8b0b1a0200840b150958922053a585c0210c5612ec1518d1d0b0a35fa315c021097635fc5858d0105363d640d3807f00ba18ac06980b28c57008425d8d7f1616340414d81a700ba1944397865f0d12058c6a6838105f6059c3158ce6a0ff18445964d619afe16b42d28d609617008425d8d7f1eb2069c03f8b0b01aa032c68e9053188d408e8118d4c9ac3154c7f58b2a963f14642858b1e96170174044899104f2339c0ed829f2191059e02e8f4e82c741fc6bf402180fe01742fd802102ce058c045844d21b210646b68d050756358401e8b0b1b02343c62680cb21be0a341598ced03a6422613480710d2b400434a4b0b80fe017406b84330af60a3415a8d53034a421a0b1c167004201fc02e81630892422414682b3055e33b45858d048c4f01743135089a032058a7b0c0d508723f320b1c1671af601fc02e8d8101ae10c40b180c5051a0acc15a82af19da354c68281d3034a189a0b1c1630af51986218805d1ec1191e02e83e282c7059c6bd8d81017e))) (q (q (ReplayFast.packedGroup 6 0x99c061802118b5099e03f81a500ba02cc32987250e22193c39f866d018a02fc010815b09f2431c1338279092a07346658c7a9873194439786db0c9e1cfc336864d0e7a1bb431c81a50866008403f805d07c2001c008806f02d606dc22b46e1834a031406180bf086601fc02e86e1092243d40598299053a33b466a849504f231ec016814a8dc311340d2843300fe017487b80b305320a748668cd5074e18a41f08c390dc23f7c84c50f780ba193c328873f0e5e19b436d90f107c143d622680c50866193c328873f0e5e19b436d90f11f66191a879c0c318b7052c0d280c5017e01fc01680ed01ea09e40b7816b0692316a878c1a5004201fc00883a702de0d2486650ef8bf6141c2d885a5054e0df41c0838b093e0cb27d2c0b31f4a050a876c0b30c9a194439e872f0c721b6c037800707c11d06059864d0ca21cf439786390db61d041f050eb886601742bd828d056a0abc67d8cdf03a643ac1f083a1074e43946a650eb8dbe1c4c3469039043d20d618f838082bf41342fd88350a0500860af802121d317ec873c5070952140a84dc4410bf6141c248805d21360e841d390e51fd60f9a872c5fb21b7022c20c509b888217ec28384910a0601741f485412135057e0af8021089e111c86d8d5107ea03140af8021088e436c6a8837d071634f2871c58b1a254386594856d1659433e328872f0db6433c33050db82be008422785830c55433e2a0858b19b130de8628c370b163472862c295053e336285cc5ff011a10a458150919fd62ca20afc0d302bd357e2238d6a9abb01a415280c6961f2c3c6c44c519a1618a46284b0f8b5a16945878cea82bf00842fd815f05320d24862844b0a06357c6ae90d12171422621b90ce9abb022c2fd8021089610641d58d5d00fe33940e9803d00ba42226afd09100424314225815f088210cc86d8fe70d0b022c2fd844b08320eac1d0802f004e140c288829900fe01746758d5f03a600f403886390e7a188434280151e9e03cc17d81491931436e04585fb0042112c281841508ba3622868c08b0bf610641d58027082a0a9467e80c701c23c0a137c26f093e3242862c02102be424484f83492189433e7f38d74a18b10bc85c90c3a0a218ba85cc35f0c0217f468d839b215b0e1457b509f8bf610bc28184390866427a854c2a50af509be0d2807f04dd427e2888d78a12b01743a0509182be0a6403f81a500ba423605990758c9e1cfc136c69306920a6403f826c9fe714446c44fad888e113c6c44d4780ba17ec1f0907508ad057e0d2802100fe17ec0af808b0896106401883ab1a8e3ec486c8279054642346ba8d1b1aba10dc01e8ff31f5a42a2846c44108663594861902b007a41140494fb1811617ec2258503082a33fc219845d1a05351e2fd844b0a0e1244045841907560e84018835f00ba351c4c890d904f2423c15180b30c9a194439e872f0c721b6c81590ad00ba0f826a3c5fb0896022c20c83a100ba33fc84886db0e5e1944059828d21be3ec20afc0211a8e18bc84682a1034a008403f805d0166194439786db02be41346808cff1a1341341d39091088e3424811d0231a05424602e85fb213d342682684471a06198429c823d1a11057e84682a1034a0084848815f212a069403f82a100ba02cc856c64d0e7a1a5c68d90a98542428e1c282bca12b0224150807f034a017405986510e5e1a2436d8c3719ce3fac10f8223039a004c17d82ff04f20fa464a80c1212930de03f805d0166194439786db0bf60e9c61b908b018a427e283849107c1426e2888ceaa1170224326873d0c72017413c81db211632f261bc3a70112017405986510e5e1b6c2fd854107d2124428380c504f207347b3415f811201fc02e80b3054609ec3148279039a057c326873d0c8a01fc84c8c4482bf01fc02e80b30c9e1cfc312864d0e7a191461b803b1996339c61c83a702bd332e02e8b2a986f193c39f86250c9a1cf4322807f00ba332c61b83a7006e057e0af808ea1230a8403f81a500ba02cc328872f0db6340466a8cff00ba17ec1d3854107d219842488d03088e141a846c0211a8e35fc3178d0b011226441af908f034a01fc02e80b30c9a194439e872f0c721b6c7e38d74a0ff12447fe4fc7874e3f1a829c447207b14442814fc7811201742fd83e100e2124401b803b0a0e314466980c51f8d4086328872f0d12342c044899119ea0d7c847805d20da0a8c0e78279043a009401682fb05fe05246504d47889e351c7f3c2b30af5351e1ba8d851f82351a7ecc2ff1eed3f067de8d6719fe10c486a8d6a9f7b10e42198d0121aa35e26c2c293053a33626a3c44f034a01fc02e80b30ca21cbc36d86891a8e33fc6ac82af20dd356602e8ce519fe02241578fbc9a8f17ec22785070922017486683a707c120d62888d0286eb113c828426f81e6025617f8ffc8043008404a826f1ada0dd441a81631aa6066c35fcd8f0d7e0a6c220807f00ba312e0e98b2b8a823d9a0b1c83500fe06941a48162906b032c06b90c482c7363c14d8d6d08820174059864d0e7a191441a8d250b1636046878162906b363c6b684410536017405986510e5e1b6c34488350c9e1cfc3498b2b0c8e14e411e8d8c96570a6c85148359b1e0a6c6b6844100ba16b42d28ced0aa6074c2a08225106a0f9c17d82ff0922053c64d4375804202546c7826f1ada) (ReplayFast.packedGroup 6 0x354c201850321a23532684c6510e5e1b6c327873f0dca19b4133904d004201fc02e85fb02c6141c281849121a20f846848011217d058e010807f1a0a058c2018d7a9a9305b4133904d004201fc02e85fb214a3e4c059864f0e7e1b9485484031a9a022c6a450a98ca61c9438884e3004243d4308850b09ed42960b68fa7a152099a0b6c26702da3d8c7d38d369fdf410c6484c8780fe017467c829b01661944397865f2086321a0e5cfef03953e9e0b68267054a0e0418f82fb06fa0e0c0cd8f63209a008403f805d0bf642940ae8fa70d7e112c85d829b0166193432786510e7a1cfc39786770dca1b6c32f90ef092214042848403192a05540e550ef87c200441d38145192942ee1338f6321751afe35f8d049f4f00842d285af09c6128c7d385fb173d42960b682671ec6113c69f85af02da099c1528381063e169422784a308a617f42ff8519004217ec5e98bc309d62e7a6b2c5fb16362c4c2758b0898e306946a5416d82da352c133904d02da15ce01085fb214905b6133816d034a31c20b6c267209a15cc7c9802100fe0174059816d0c9e1cfc3728d651aa6112c864cd4d08070e9c2014d6584ce41342b98f9300fe0174059864f0e7e19b4326873d0c7205b40108d65069242be0b7800300e135968268d0508963426328872f0db641348108d091a0105b62b9826702da31c611c8d3082db01fc02e80b30c9e1cfc336845309c6114405f80210bf643241a48b1b215e05b40b786111aca05ec07680f1075631c420b8057079604ba864c4532192099a2b9c267209a00842fd844f1a7a15cc866cd4b214b106467f4d3d834a069c6a9457380fe017469e80b30ae6429414c8d30a14b099c826857319f134f62268267054a224e7d9826e8ae708e4133426f8ca21cbc36d864f0e7e19b4330864721e23532133c26704de10bc2b99051054e05742208d6b19fa18ba2b9c42f086643bc87d426f84ce0a9c1be838b1eae00842fd826f0ae6224c675889581d22254063489384ce0a9c1be838b1a6e15cc1378267054e0df41c58f57004217ec2d685a520a205742a985411a7a224c07480c68ae709bc13390ef0ae540462bd862a84df09bc13382a7202115ce22985ff0bfa14642b980210bf641662858bc284df066c137826702ba0a9c1be838b19ba099c153838105f601fc02e829f0a823e8a137c267054e0df41c5844904de34f27d1cfa3016509be13382a706fa0e2c1378d368dc30a5c7a7426f84ce1134153837d07163ecc69c83a70cc2008403f86e084cf09bc010826720a2402644d8d4a9fe717ec44a489b8c5643f466f426784ce09bc6a88cdf004217ec2d685a5089243346a5426f84ce0084137842f113641447f98fdf8bf610bc7ef4ff38bf610bc28184411fe5226e44d8f591b1e1104852489b885e4142137c26f04ce226c0d2807f00ba414484780b30ca21cbc36d8f91213617ec7efc5030a2235aa7c8c5fb1fe6140a44dc0210bf616b42d28447089e3eb46af8fdf19d509be13380210bf609bc8288f9119da33ac67a861101d22c6c44c889b018e0d2482c4f91834a01fc02e826f20a2423c7c880b293c705fc4f14f91804217ec2d685a50aa6429463d900884df099c137908f21ee00842fd85ad0b4a154c7c88ced19d633d484ac611179e14e41fb8cf09f23069403f805d016619443978689018a02fc01085fb212a150458b8bcf06920dbc3088d051f22089284ac1a500fe01740599009804217ec810841986922c62137c0c5034a099c03f805d089a11246bc8ceb1ad60e9c14e900884cf10641378cdf04ce008484a90510c56352c87ec5fb0b5a16947ef5095804201fc227844b1a9618ac6a68541074e1b843304d478db2316e39f86e484df09bc20cc42f086610dc8288d7484df099c20c9051211e17ec283849120a201fc0d2805d0166194439786db17e609bc6724415811610525f9c05d18b510660d2826700fe0174227844b211e02cc32686510e7a1cbc37686db0832339467383a71a8d106603f81a500ba02cc327873f0dca193439e86390b4a113c2d685530896030c01084191ace4254201441980fe069402e80b30ca21cbc36d864f0e7e19b401085fb08320d240b78b1701da0044079854107c23e2c650441980fe069402e80b317e64082133c2670832352a87dc4351ad9106620c82670042414485250f980ba02cc326873d0c7201c40028f668833099c6a582670042017420c90f7804242962fd8d6d1aea31163088bd288330694217807f089a359c672829d01661934327873d0e7e191434986e50806001c8528cff0c52024c6224267804217ec2d685a504ce41442a984191783337c63d862a8833099c828908f086601fc02e81a50166017421990510ca21cbc36d8c5b0c9e1cfc372866d0c9a1cf431c81a50b4a16b42a980210bf643d45e0808b08320e847f286469783114c2fe85ff0a3210cc010807f1782191c2038feaa1eb114c2fe85ff0a3200842fd8d8f2042424e28590929783008403f805d0bf6001c00883dd00de05ac0db8bc098b70f841f383a1074e43947f58d7e84cf00842fd85ad0b4a099c66f8c5b219b18ac7efc55318f715045e64c5b818a10cc010807f089a35341d386e118733ecc33046e18db21cfc372840289f3310c3148cfa84cf10cc03f805d034a1b8484780b30c9e1cfc3368c390922)) (q (ReplayFast.packedGroup 6 0x15cc03f862719be434c148809919f5189e03f805d00ea059c14980b30c9e1cfc336864d0e7a18e45cf80750ae615ec15786d68ae701fc02e80c5089e34f46728d4b053a02cc328872f0d123ecc672805d1ed635620b3c15f1a3502660e9862680eb057c01085fb0b5a169403a81670d2202642a9858b18f633620b3c15f00ea00840b3904d1126311403a8167209a00840af8893186e01d40b3904d1f2601fc02e80b30c9e1cfc336864d0e7a18e4010815f112615cc5cfc349173d059e0af807502ce008403f805d211e2f3c05981a521c618aa5e7d08f0bf61934328873d0e5e18e436d868917e6124428388290b16431c033849100ba33d48638071000a087417d814e905316942d685530bf6344c66c8d2d1a4a05b63088541179d01d60b390dd02ce3f9c2fd8075034a34f4283849121d501d60b3815f00fe01740b690670166193432786510e7a1cfc39786390cda1b6c3448b9f0692337c87c8f4f00e201d429b82fb000e15fc1f080c1092204fc0a78c8a84df01fc02e815f20ce02cc328872f0db6193c39f866d04ca00842fd904f105205bc076801101e60f847c58c8282db057c0b6826f1b0a0a4466f426f82ce01fc02e80b30dae4364157906f04dd1b5e03f8cd5207243e20b6c15f1a2633dc86c8cfc82cf057c0108167209a05b434888930dae31160d28c368daf00840af8167209a05b434888931f2601fc02e80b30c9a193c39e873f0c7219b436b8b9f069230de2c5862a973f008403f805d215d224e2fd904f16311b5e67b85738b16342a0b6c167018a113c0b68d3d106a3e7a0b6c44d089e059c82680c502be008402e85fb0b4a16bc0b6838105f60c4c18f84a30ae61b5c1478893173d1b5e03f805d0166194439786db0cbe43bc69f86d72161224e6928495190515ce6828d0118fe0e9c7aa84950cca41541f0416d889a03140af807f00ba224c2268167209a03140af807f00ba33ec67b82930ae5059e0af8167186e05b40d2862b0b16344c02e8cd9188a1504311416d82be059c1fa815f02ce30dc0b6826500fe017405985a50b5a154c6618cbd19da337c67a844b0692433c8484cc384ca057c61b8021197a337c58d8cf4997b01fc02e80b30c9e1cfc336864d0e7a18e4010815b21f201c42a080030c5641740b74c399a262c6c6964c37a11e431404c416d8c02057c06280bf08a6059c133827504f2076c145803100fe0174059864d0ca21cf439786390db605b461c8451186e3f1c6bf4c398bf6105c20f858b2055099e8118d0a82db33646618d2d039e332a0b3c0c502be01742278167015a069c69e8ced1a4a0df41c0838305f605b47eb8d0482db031405f8279039a3c320b3c44f02be01fc133816719da34941488d0882cf057c0b6826502ce404c14b8cd882cf05b4062826707020bec226807f00ba02cc328872f0d121b5c0b38ce68daf01fc02e80b30ca21cbc36d8c3882db0314133844d017e057c03f805d02da09e401681db1a12357c1488ce7197a00ec03886390e7a1b5c61c4d5f818a030c0af805d1a3a330c1d3803b00e218e439e86d707c2124424a814b19053426062837d0706017405986510e5e1a247af8c45818a0e0417d80bf1f6a33620b6ccf719aa0a440b64267889a031405f815f00fe0174622826704f2076c67e8cdf1a26331c148908499fb114c0af802100fe01746c28f632195311622680c502be01fc02e8893a0ce15ce44980b284cf03140af807f19ee33ec66a829302db3ecc87c415f84ce0a940af842f02da15cc2bd8f59112b3f7c6b6457382da10bc1528439087e15cc67e90c28ae717ec6c08d7921a2140a0b6c42f0bf610cc21890fb0a0643446b3415f833605b413382a5209a01a4010807f00ba17ec0af857306fa0e041c182fb063e31142bd815d1abe0a6c05986510e5e197c44a8d089abf340c63f80e902aa03cc063900f010a05fc61d4c4580fe017467f8c45053602cc328872f0cbe3fba684c05d208632622b9c15f02da099c152904d00d2008464385731aa203a47f980c6990f357c67f8c451a9635b458dc5fb0692184458d4c459aea1afe2248d6a82bf05b413382a5209a008403f85fb188a0e0417d831f1a1241440ae8fa701e6321c35f850702be124414d8ffc9a13311413382a507020c7c0b6904d004201fc02e8d0902ba3e9c64386bf088e112c6818d7905363d8a643c5a50b5e138c2518c869f4f311413382a507020c7c0b6904d004201fc02e8c9918fe33f414d8c951ec702cc2018c5b0c9d321e2fd8c869a1317ec2d285af089e11246a484a31932321e24a8b9e988b05b413382a5209a008403f805d190e15ec7c980b30c9e1cfc3728f631a1201fc02e8267209a0a940b68c870af63e4c0598069004217ec6228349163620b430880c701d23622643c16d04ce413403f805d190e35247c980b31f4e35442238d529f4f193c39f86e502da3524133904d004201fc0b184470896100c6bc4d49889e11246c04c8782da099c152904d004201fc02e8c871f2602cc327873f0dca35247b1cd5119fa43226a4c07f00ba02cc01085fb0832311601085fb188a4082643c5fb0892354420c8d0282db066c6a48267054a0e0418f82fb1ec60d7c0b6904d190e40426a4c2671a92352c2b9d04d0ae535260b68267209a008403f805d0bf635247d38f930166193c39f86e51a12) (ReplayFast.packedGroup 6 0x184458f4ad18b4a16b42a98d751b1e12ec12a8ad0912b146458b8d8888a320a43728a9f085e19147cd8451088e3efc44a8ce71ace283c6258d7e912b1b947cd8829153e11447df8447085e19145e08cdf1a96225431583a70a823f2a5e0c34917822c3e5878d6a97833efc2178b9e9747036c0594917922e05225cfc0db21192c5e2fd90929623142c589445188a2114c12a8b111a9a35ec6bf83490c223582588cb111aa60d2458f4b118b4a16b42a984bb190e4024568c5fb06922c6c58b8cf50a7a364a54fc0210b5a16946048c1718560d242a987271839245e12883288dcb058c32289171962036c3729050922f41440b188290c8a113c3728895141e245c06d8d48941f036c6bc4917869217f42ff85190bf612ec58981bf122d225606d8d5090530084605825119f119163228299052e337a322c64519f51b967df844f085e058c7cd802101661b9444a8829141e30041288ca8941f10bc7df80b30ca21cbc344844f0042283c60b8cdf1a9609547b5853d1aad283e17d80210caa3bec1288d39132312ec69f4829885e3efc05986510e5e1a2405f82a910523fd46514829885e3efc05986510e5e1a2422785b10b4a20a41948f4f19be339c67684bb0ca920a62178fbf0166194439786890c9e1cfc336844f004220a41a4899104a208746044991801e074c0b78ce7097633b244ac5fd0c020e641548253112741242bb48298042094460b46e58ca61c94388864f0e7e19b42178cfb1a0232946818d050976142c27a849121e51b5e818906107160cb235fc0811ff9008601081768d63342c2a08cd48d0b184417f8ae68c8b0a7466a441985fe4282134cf8d0c71058e224905082bf06a40d68c9b1f6e32ca03ac05d010618b4330402181a6057c01083f50042058c21790dc8043058c0af80210c0217ec2fe82690c8a09bc35881630c8a3d6403a862b0832354a322c1630c8a0acc217857a8c8b1a146a5864504d2057c01086010bf617f4358c34907361a461c28af08d0b1a441348163085e17ec21f8685207a354a342c163087e10e403a815f00420d243588685213d1ac613286010bf635ec6878287141d1a4613480751aa235ac0b1842f1fce01d421c843f1af21a146c0464582c610bc7f3815f1a2609a43228d1a8cab2b4454f464582c601d40af8439087e34743428d2484d3058c217807504d23d64322865508822252346c385153d19562fd903d1b1d19160b18f5900ea36246c0841988823f7a137cfb91a5909a60b1816719fe10fc7de8fb11a09059e21790d282c7057c0b183f502c60ad403a838102ce09a4147826f20320bec03f8ceb063e3f9c64c86bf1a9203cc0d190a084df059c134828f02c60ad41c082fb00ea01fc02e8f4f0d1a1c4c32a80b3034e35242bd426982ce01d40b182b520360e0417d837d070601746818089132209e467581cd05223c320b1c02104d2058c1378d4a82c701d40cd807f00ba059c0af8163209a425c059864f0e7e1b94326873d0c8a008420c8d510806353468790991885106620c82688c4f1244283426982c6413467c8cff0c4e058c8268cfb04d2066c0b3815f212e008430085fd0d222b441cd8a9e8d23413403f85fb05f60c5c5d18c7f0a0e03cc83f462782c6413403a8d03033601fc02e816702be425c059864f0e7e1b94010844508063402134c075033601fc02e816702be058c82690970166193c39f86930cda0acc31382691aa211242bf85371f9a352a134c02100fe09a2313c2b3209a340c224857f0a6e3f3467f4419804209be2fd841882c7058c6a5816319ca058c0cd807f00ba189c8478167004217ec1378fe51ae909be059864d0e7a1a5c7d182fb15a20af20b1c19b00fe0174313908f01661944397868902c609bc1a48cdf210218aa137c0210bf62c620b1c5a50c4e16b42a980210bf62f0401080750c4e1a442d285ad0aa6066c03f805d211e02cc328872f0db617ec0b18cf519aa09bc84d909519d909be062908a82c7189c0cd908f02c616942d68553004217ec63d802100ea1a4403f805d0166193439e863902ce3e448158d8f16220fb46c94163804201d431386910b4a16b42a9819b00fe017484780b30c9e1cfc3728167017e0314223844502c609bc13c41639a16058c2a090828d2316942d685530bf633ac63d8d888c4f066c348862702be419c010807f00ba02cc327873f0cda1a4c3588cdf04d30d240b7800f04d11ac6328872f0d12112402e903a8c4f057c833816700ea33ac6a881d3034a189a348c6910892435486b8cfb034a1b5a348c16700ea33ac6818d51053a02241578279034a09be0e6862682cf057c0b383f502ce01d40af901b1a41059e0af8d1b02be344c0d2807f00ba059c69682a10166194439786db0c9e1cfc37280751a4200842fd826f209a33dc61c905302c509be6968d211052111c84d416782be346c0af8d13034a01d469090d504de33da03ac075085e10cc84481668ae70d2417f8a8e82cf10cc21b8d75085e15d42d685a50133158c2a7407582ce026403a85728c4f01fc02e80b30ca21cbc34480211ebe087417d8ad08ae7162c6ba416782be01d468d409980ea026415a838102ce0c4c69b416782be346c86e82b507020bec03f805d089e33946b68291034e1ac4059900719fd026603a80210bf6026482690cc813301d4638807502ce)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c4ba4451804226b460543ef82be059c2fe8601073609b4317834908a20fbc34844519b0a1a142288cec84db361466c8cf7209e34b441b8b2d15ee0d9c136873f0d0e402c68d41678d62057c6c281a500fe18a46738d1d00c20e1406c81671ebd18a60af86b10c020224157827504f2076c14581cd004a36140d2807f0042059c314844f018e037c44a8c0e8c5317f4300839b1b0a069403f85ff0bf61c9c44a80df018e112428c8fbf0cda33ac3148cec8cdb01fc0d28d850cda194439786891f66087a44ac0211812036403083851ebd1c9e01085ff0bf617f46078d2501be12ec06384490a3234842858b4716260d8c5e3469199da12ec348462f8bfa18040af839b19aa0fbc31746b182be1c9c68083491a3a18042fd85fd07360e14358889487f716b42d283fa912b17ec5788afb1af613bc2748aef09522bca1fdc3fb11291c9e0af86010bfa0e6c3938cd5135a3362393c727089217ec81e83ee92eb18042ff8287032a26445068974935b0d248564975869230fc0bf8974932333dc61d817f070a26fa329c65301650fbe03085fd0c02057c1cd8991135a26ec1a490ad07dd1a462fe860107361a421f7c59f0bf616b469284bb0caa0fbc1258533162926ee04685fd0c020e6c2298d85034a01fc67b8d0521820364346843b01660bec328872f0d1232fa4d6c6010bfe0a1c0ca89bb069228344d646918bf61a424d6c5fb187e34940bf84bb135926ee2fd8cf7187634140bf8385097626ea4c8c0210bf6302c6078efb06921a42393c72719aa0d240af8cd90c0217ec2fe839b070a2bc425d86b119d9245e2188ffa912b153c2ba46558c0216c42d285fd06520e5c32a472782be361430085fb0bfa0e6c34286b1889e439a342c061034a01fc317834903a63c04336c65f1a42360406c90628cbf10c45d1464f8096191606f80850bfe197c052462f8bfa17fc28c85fb19ee34146818629870a12ec2858b468ae72de46c944f9804218042ff8c2b1df6309458d8c0b0c5206544f18bf888a312ec58d889482db17f42ff8519004217ec77d8c251622308a0b2c9910ca9057e65b816504ca05b427c827b198e010466f806102be40cc6a6807f211e02241518279039a352c1d38451191603cc0d180150c4a1cfc3278fba88a3008460b816501120a8c322827882db069403f815f02ca02241518279004a16c42d685a50aa619b41988451105205b46738c951afe3fac17f8ae282db17fc3148429011209ec1518279004a01fc0d2816d0b4a16b42a98fbf039a09942b98aaf0c5e094466e462f8bfe10a417f8c33192242e42a0836f170515ce03f8ca11b1231448368d7501e61ac2228c5b10b4a01fc0d2866d0662057c2d6855308a2339c64a8d7f1fd61a146bd445182ca02241518279004a09ec314827502be01fc0d2816d0b4a095433685b1066215cc22887268ae716942d685530bf615cc67a8ce519da33c425d8539159915ce2d785a5094617ec2b98acd157635c48638d748ae712ec6c78d7115c505b63178fbf0ae620a40b6466d8b4a057c3178fbf02ca02241518279005a0094314827b0b6219b441489170ae520a607486e5888e031a336c15f02ca022415182790c8a05b62d285ad0aa600842fd8c091856307477d816d1849057e0b28089054609e431480210bfe16c42d285af02c610a4336844f02be32cc6568cab1802328c322833118ea128c17f84951555057e0b2866d089e17fc3148163085202241518279004217ec2d285af02be305c6a68d531a96191425d8c8b094612545b7466d854615ea0afc07f02be058c0b28089054609e4314827b04ca3efc1ba8fc10ae619143368ce7192a359c6bc8c471af60a7417f80f3092a03447fe466d86ea16942d883311f7e01fc314816301120a8c13c81cd04ea09ec33680f30dca12ec393c2c50ca91b966c08d6d199e3134358c3a7008203440498015216a1922336c5ff085217ec85b8aff16ea0dbc5564645805a00942d885a5122d15ce0108c09184630145fc829d0082034420ccfd5012505962d685a50832057c0bb81a519be18ac2a98d4b201215040b28b2882bf15cc655837502bd15ce1ba8d3c88a312ec85b82ff19d9106601084190cda305a20cc5a5083216b42a986b102ee16c42288331069215cc6738c951afe3fac17f8a948ae71ac420c81770b62169422883310c8a3e6c2b990e9088e0d243178fbf152e1b945cf8cea8dcb0bfc6488ca10a8241f22b9cad10ae51ac620c85b10b4a11441988cfb19aa31fc17f85ad0b4a33fc2a986b115c510660bb84510dca16c42d283310c8a3e6c1ba8573083219b61288d3088330dd482881630692106232fc3f3084910662d785a5094610bc7df85ff0bfa146433690b70cbe03cc6738d671af6283c20c466d8bf62a3c6b28ced05fe326a32fc42f097642dc6768d4901e60bfc06d8a910166193c328873f0e5e19b432f8169036e05022b9c5b10b4a0cc401085fb18122ffc60b8efb0ae51b962d885a5066233ec6808cd518fe0bfc63f85fb0b4a16bc1ba8cff0946341424a84bb1575114641486e502ee11443934a9f9aa617fc2fd85fd0a3241646a848959b1e17fc2fe889491370b0c0634727953e17ec3938d4d1a96226c25d8b171aa51c9e2d285ad0aa60d2458f8ce71ace1c9c6bf4b1f8bf62b4458bc49f0a0d2b461a48ad1165a) (ReplayFast.packedGroup 6 0x85239fc0711ee6197a39ed00100e114ae29582608e6f17042dd83468e5f0e8c1f147298dda115a393c02d01fe0bcc10a4725879a3c7c29646558cb6195238fd00120ed1a560cd817d007201b21d7c69500e10eb61d783ad0b711c760d386b08e2b01bc7ba86548e270ad41bf47118d561a82380c6910a191b8e06780410dc50cbe197814a8df7055432a432f8bc60ca2193c3270b560cba379c2230dd73f141f146e380fa3eba20cc07d08311b860308f668db701847d146d781063d8203ac43900e9188e03186228dab035c22b46d189c641aa201c08308051b36031900a8d9710ec68b411b81e2046a0b2c19d02c91b0e0ce90b28d83067483846478866191a35ec0211df501c602e807080e70174039406f80ba01ba10ec0610439024e03e809284d70204135416b80fe05aa0b7c07f02dd0f9603183e487c7018c1f14405810610121f0c06307c10fa603183e887cf018c1f3422180c20882112c0610449088e0308222828b017c0a2414380be050a0a0c05f0281024603e8090880f020c20346bb8e6e1c02357c7370d5d1a0e39786828d631cf484e46218e7a1882354c73d0dc51a7636686ca8d331b3435d46938d9a1aa2334c6cd0cd11a4638f871c8d1b1c7c37d46758e3e19d22cdc7450b351a2636187148d0b1b0c37946818d861b5233ec7250e2119b6392867c802b1cfc00a466b8e7e1b42312c73f0d01166e394859a802b189400a46218c420052036c0d300ba01b232fc0610dc11956079805f1ef505a60cd81688ca3022478e464f81123c42208c08b0821029604280a48a5f16f429742f58b820bd217bc5c105ed104e0458412882f022c20b422f80d208ba13cc08904f109ce044827284eb022413a4277811209da264c5fb0991132e2fd84ca899b17ec26644c78bf6131a0a7c067029d028e04280a281430214050414d80ce05320a5c067029514d62de85348a6316f429845338b7a14ca247c5bf091d0bce2e082f285f3170417c42f18b820bc22fcc5bb0bf105d6043817482e7021c0b944cf8bf6133a0aec40102b919360348ee28c8b0084612463d8042307a317c021183918ae0108c0e8c53008460445ff80422ffa2b9c021180113e60108c2888a30ad480a406da09601b21fdc0671efd05a603f80f102fa05a21f7c61f0c1d0e7631e872f0d360af20c8cf99148d05260338148831f0644306818e872b0d64141437585260364851426f8d321a4a136c5030a0a11d426641cd8e261b020bbc29d00c2069483d8f4f0d121cbc35e416d873a181c1ca415d816616c42d2815d1f6e1b5a0aec0b3054e0df40ae82c51ec905760e680b30b4a05b430085ff0b5a09b40ca817704de0dd42a9815d0bf60fbc8708161161627e2137c177054e17ec2d685a504aa224c2a5815d04de12ec1f7cbd30ada2f32137cced1a0a363414b853b1fc109b607280b31eae0a9c04280c704da3df4059426d8096021405284590c9d099e36186ea839b057c0b6c0b3054e0e2c1be41678e7a19aa047c07d019e0104047416581de05440a04163810e20a20afc021182502ce059815b02ed02ce01080b302be300411f8ca882bf057c0598021182e08fc698415f8bfa18040af839b016641340b18d1d135a34020b1c0b302be17f4300839b02c60fe40b280b302be17f4300839b02c641341338349048608fc11a86010b3e0a0c2fe85a50bf2059c2d685490c8a16b42cf852f0bfe10a4870857282cf01340258f9d186a26ca0b2c0b30566057c2fe86010736058c7f3844f0aee08b411f816482c741340108451181d057e059802102c6057c059823b004230ac010904d18160d2430085fd21c208e411683990399057e05982a5202e02cc010815f02c708ec60b415f816600840af823b183d057e059815f047613e20afc0b3209a058c11d802118160d240b640b382ee059c0af8d4d016609b4698802104ae305a136c62b1a2616246ab40b399be008460b80b304de09b215bc2af0afd09be22783fa84db344c0cd8cdf0522018403f8d510cbe194439786db0862113c2fd85750a6e141c6a584911a5102ce0cd807f1aa610ec13690d50892344c06c8061052202cc328872f0d1233ec1488061207509b66a984bb153d07361a48ae882cf17f4300815f0736059c6c281a500fe17ec0e68ce71a3a01841c280d904da35ec873842f07dd09b60108c1f1afe069403f85fb1eb218440598b4f15f619340b0873d0cee072428583f91af107360af816704da07341378d850bf60adc8738cf5088e3f0a15bc0d9070a069403f82b7087a0fbe0308f5e856f0e140d2807f0bf6439c030869d1f5909be2fe860102be0e6c0b385fb04de0e141f78cf51fe233b425d884b056d0fbe2fe860107360fbc030843d0bfa18041cd82b7070a16b42d285531ada15045b043ef81b201846c281a500fe363c7ac84bb01661954346865105f61cbc344824b043a073c669426f804217ec6158efb184a0e143088b4e839b17f4300839b1b0a069403f85fb19b209bc6968061056e34940e690e6843f018410f41cd80c20224062844704f2348468d81cd01b62caa15bcd85034a01fc2fd84bb0c222d3c4ac81c1037a13dc0598ca70e2109b62fe860102be0e6c0b38d85034a01fc15b826d07de11440328629010a037c06384471f7e18bc1a48b0f20ea245a317cfcf1a1518a62fe860102be)) (q (ReplayFast.packedGroup 6 0x3c1440787c3110d17d606184ad0a0a156c25980650c8a16ec05b80670046005c2fa8e9f1b6239b423081571c2604bc6a881329d3f12b42ad84b302aa030c28280650046005c0a88da3068604ca74ec06900ce01946e081551ca11e0e06180c100d214dc2be87831d3e3a7429c8ea08f071e0c76c853b1db51e0e29e85411db91c5e2fb83f71d99156e2ad87830f1e173428687171dda1d2e2b686128ab71d2c3c4855b0f0d3c1606180c100d217642bd85508e97030c3c1878f19223c043b38f051a5a176c2828f0b06be1d2a785ceb506de1daa782c7670f061e3c3b883670e973cc4380c7010e953c06060806900ce0c9c2ee8d2d06f932463c785f119213bee1b38f311c2b0e1c34e874c992301a403283431a7a0cf43b187710ece0b441b385d10c2e1d1c3a686a30d3a0b9470a838690170d7464847fd901607043fe4ee38d460b9a70ac1ed05720972440c8811bf307044234d5186b6117a6a6cd4d1aa121c626b860e90871dd443881c1108537de24c8f2508fd364e03380651cbe05546e54d8f841e31141784d8d80d2019c16b832c9b1301a428f854e9b0b11946c08f251e41360608a8f409aff18fc36e90bd07c135ee14886e08c47188c10f4d79839e35d614f821e8e7b115c39e86f0906b0ac441a4d71817602e42bf4411883e0eac2084d6d852a033c7e84d6b897605ba6b3c1a301e605126b2c3b30b71358614b82249abf015c24683da9ab3061409b4893834603cc0be81511125355e00f84129aa7354c6ab88d9022a27326abc10f022e24ea6a9c8fb131a04445324d518eb21dd408b87629a9b35343cc81150f4d3536088810f0fc1352e2e385e89a93178c2dc4cff8c3a3c2a2cbc5950b2e33fa6a3c4db0a3134f61a28d2c99f3147c67c4d3985b6048c17b428786ba027c1434d3787860f4c0194d318bb234b630d85f89a4b34943e94d29810a022410782889a4b021404482c504020a12690c20105f12bfe57f80709a3b1bd4689c6ff0931343e0888f4099f3157429647d786a60bc23e1c13f1cc51efe30d85690bf11ef67768614885313842144761868a1f5c3e18cf90ec21efa3cbc11510651d8619f8d0f067e1ef43b082d51a261e5a419d02505cd1f0e04280890f860b144198d1b840a0a1268bc2d1021e0b9a689c10f20520b9a687c35715ed342e1b78ef299f71ccc351903499ef33dc0bf8cf7010a02240be8dde8fcb119c24047a98116021c2698cfa8f3b1e743d48765022e1dda3d4c111021e1f923cec75b0f3a04543d44d099c0a05fc6eb4d038bae3ca267fc48119fb0b9c34986fc95ef02140148019010e2bdc0c74cfb88de13323ebc7d7010a022467d87d706aa02140448245050d33ee162828499e30d646784cf986aa02140448cf499ef021404480871bee060470a4bf388722fca67ac2c5050d33c6100828899b302140438cd519b118d62e5863499db3c9c3a44635861217b431a873a985717046154ceb89021a34673c7391dd13396388830899070d546414cdf8c1a0e7a66cce19030237e266ac17d02fe3792669cf750281333e02980a483cf079c0f485b8880f10e41d383e91a8e101a665c061039e188221ec43d074e15041f44cc7810610ec3584cc3853a06b47e841ef839e07ba65fc5cd0c291d0e3a18730973f2e7c1f047038e0612fa186c433179a0f9a182c3050b2e0c3265ec055026532de30c860e996712b41a34cb180be3e92655c059006532a62f085b884df0a3c15e826f205d09ae14781d104d5329e220853907c5328607e814c99370b5c1ad82f299330ab41bc4c9581c20292648c4e1013e0662645c6f51dda184a643c465206e120437c874899070b141cf4c7b84020bc263ac61b0c1d31c623a84c8826f03dc0b94131826e006c0984c51879a14b2626c44f0af9312e04f828a988b16d42994c4388ca0cac23f4c3f88de123a1a7c363069d30e61ea848e986f178c2514c3586a6082417c4c3385a20d9c1844c2b86a6183a17ac2d705e930a61ea8532984b1adc35281789847138c2644c1f8e32143260ec07f010630142338f330e11305e093848e9827148c2908032898f11bc2634c0f82520bda605c11703050d461698350872f0b141cb4c098d8a17b2602c46709813006156838097ff018436f8fc91ed23f44005821e97f3014c0514bf3874e2f3e1f18bcd84d201c2365c05f092a1b2c7848144978f00f41b9c0d500e1073614983850d6607341b94419808610625e0c4db03312e8e01e83e3173f09a40374b798096028a5bac0fd02912dbe07e8172969f0e140cf806c965706a417f8140963f11d426884fb098d2c6e01d8070962f137c3074b13854e0b32588d05507c1196604082990cb12c3e0978b0b86b60bc257fcf73043d2bde09984df03292bce2d385f893c7278c1104af185ae0bc2577c4350d610e461c8860e95d300dc0378ae3a08a0242568c38b06f12b361628c549577019c0634aab819600dc0374a9f89ba183a54bc0e105020b3254ac2a710512a3e097813701f20bc2523c3a307c111460338450941f071c0488fe90cf128362278974863b0c8c18e85b893f30ad478249e39f8a0f9a4ddd003038d0d2e169834a93670b9435186c7070d26b624a814493231ac47c24975856a15f248bc02d0429225608f81f70065224e0a18f8702d5212e24f814e906f0bec7fe474583ba) (ReplayFast.packedGroup 6 0x18541b38e149ea313ac7a8507b879e33e2698c5611a61105e1d58416a0eb1aec3844c1789d2305a838c23b0a9941b627784e9175141ae168883285d71a8c175506798aa10b2831c4ef174907e629181f90a5d2e0e2e285c717054186269846f00b20154247505d9e2e1c1a4d9c3671365404e80985e8a0b30454240472b85a21cac79f5053822a165a828c1111205413e2ce85a10a91412e67e8486a09313ac309504585a217542cd50438bc20cb2820c51f207b178465c501ba0363ba2813c2d1204d40ee67e8d809acb0cf42fc42e585a20b921d8c3b11ac940e622680c6a067045c2cb503185720a0a65cc22d0a9d165e2cb8cb8a057169c2965029888a104a811c5df0a9140861028282a0370b4482050178d464042809c7330dee3b82808c17905ce0b445494fd786aa3f5a807c5510bd940360908032a017160c2865009a1b6111421648dd8376237260bc4eb17390f5e26e83d7182d30262e28c08a00f0ce4193500386aa31d27fdc0f702593fe6016802f04f2031486d4c1f8dee307a1a8c15b06a13fd6017801f02653fce0168f2c85d30b441744ff1879a18a265bc5bb196d18562e883670c293fbe084815b032d0d2e1d990da83cb07941a54f4382f23d0c3834d4b8aae352a7f5c3cd19f13f9e07e8174997317b439986a3065632e26bfc2c51afd1d2e2e6874a96c315b45b04fe5822e045447045518aa21cca7f0c477028e30da7efc117022a233a7edceed0bfd3f662ce860e9e9711947a54c758b7631d27ebc2c505153f562af852e9e9717247a541d783ae3ba27e2c56d197d235e08a811711ad3ec629e8f509f370d8c7fc4f57840a14d279cc2050a5d35fe102828a9adb158c2a64d6b83822322661c5670a6932e679c84808e7b035c39e4895840e225232cc1a50cb11c9e07a8726941f03345074caf81ae35fa656c07d1ad932960308cc2861b035c18646cb83561b2a03ac0d700e9328e2e48fb081270104049401580c2005261ac1a71ad520de01d81ee8ffb034404846d181a22ba234ac1570d291b3609c86d0880710e4201463d85361b3208dc157023518be01f8f568c5313843fe45ff86ce3cc22d7c33f1869059602f81648ae701fc0418caf195a0204652904d1946436465c85ad0b4a3f120aec025018209e40118f4d1f36019c03285ff0ae603cc31780270bf6030c86d863d087205740348629052216bc32285070922068c05980d9106e0e02694c3591a513f3e2a086229f9701fc04083509f8f113c15780c69f8b15042a988b09f8717243198d8085d704241754fc18ad234f27dfd0ed000200345cf4bcf979e08827dec5b50a9d3eee2db832c9f730e8c1f24fb5889a0ada311cbcf0c4535860e98d609643155c5904fb38aae2f9a7d8c46509352fd62e985c90b9e2fd27d7c1cf053a08725bcc0df16f13eb623784c89f4f149c0194f518b8a3d44309465183c219427d2c04907753e8e22584c50a053e7e07e900c9b1f0d646c7457783b208ba2bac575018a15da7cece271b3a091c70f4d758a8235d27c9c4e103313e4626e848e9f17119c23f4f87a03a1daa31bc6370c25283e01f8a0e9f0b1a1c10f4f7f8a2212e427f4f7d898a05d27bdc19d01b232c267fc5bd19fd3dae0d5849502853d9e0e782910dc602441c186490d0640140f7821d05c60bec1a34f61835605027acc157007206740364f2786c618aa28bc19d01a63c9a28ac5150a2d3d5e0c08f56802b02040e980149eaf03340484a0f8302283a7aac52d1e9f16cc2474d7b8a7a0a4406c8bff07d200340098d7a8d7b15f46e945178a2e183a2d7c4e30186019c0328027004616bc2d285fb0bfe43947a684a3092a1af443e4f3380ca008c00b85c10b7e04cc5fd4f2985fe1b02793c155137601ba344c63900dd0e4e27a86890cc90e461c983909e4b073c10e4f1d80ce16cc2d384a29e2315b41b38cbe9e1b1bf434982ea9e17030430e837e9e0b074c3704743852e3f6a315c7430e0d0576032815d0c553c062e58fed1e553b7601180170b8216fc099415d818601a4032802721ca057431e4edba04a05e276cc9bb20e5075e39986a31e5507560eb81d50b351b7636e8fc91e0e3f4400481429d3f147c2974dfb98b61a1a6fbc29d1fb1154635182ea8a9b15442d3854c9a3b055472e4c91801a0fa261cc18102fa37ea440c65b028111b623684dd1871210e2e286128ffb027c21645d9839e35ea2adc569095a37dc64881551bee1764648855b08a601943fe815709660ffc42183b71102175c2328d1d09052f3e0098005179d37de061806700ca37dc2828db09bef176464887fd027e22023fec5d91922008c00b87fd09660cdc0998d2d867a368a648cc911e021764060837f018612b43b885050f1e1d9c1b38eb48bb30d14696861b0ad217e42ec8e9f0f123b0c0348df71d2d3a861dd866b0c75368e03380651b453a7631c8f8d07c134b62b4861b0ab6114c032833b095a12cc1ff83b7068a17e42e185d91d3e3b0c74e8d2d1bef14f47694d2d901e21d44438465027e37da19dc5dd067634b219bc5dd066e36324d9c2d113652e8e1d18ba29d3f030c2ed85049cdb19ac1dc4da38f06367403380651aa305446d547c38046005c097835b02651e0e0aa81571c191c5e1128f79028917d603380651b6205446d1455b8ab6030c25685050e2e019c3c185f51e02))) (q (q (ReplayFast.packedGroup 6 0x179c3ee8d6d0bc945864178e2300d2019c803835f1e91457e168912ca2bb44b43d54e6f85a60d32417c493113a388c3ee85c30b5221f4737888d105e0b4c8a7912d10661eac084811509ae21ac431c48f0796218a6a5c7391a9539be44e84eb1c461f7443e84930b4e16a477587330d460cac41f903502f207b40848e6f0f6a135c434887b1e260edc29988aea2b73bac399832b0d46360443d84d322b3455c0848869891e0f2c434515782f220fa737c10f229d344e2b387ee892722743ee87e70186019c28287f509d6124c7358763027e3b0c19c87d8892722743ee87e70fea13ac06185051c46124c44e87e70fea13ac03480670186141472880651b8205543b144938b8601a47d887f10bc21f6468984931cde15542a6856b0c6d39be03385631cdd3ec62a08fb09a273d2417f8d131dd5455603382ff1cc5388e3ee889d1c461fcc3f391538ab613ac3fa4e239c46228e45187dd096d45460ad901c91471f7444e8023002e156c2f8c5f10266368c8a7487d913a228c27584e910f9453e3c784eb0ef1388e2598e22a29b0f741ef8f529c471f747118339102a1e34168888b102a04fc44e85c300d2231468585e50ac615342b586130e921abc1848e3786de20ea711c7dd1116227406180c100ce14144628d0b1cc61e3409f88150bc222d42be856d1da9342e46284eb111532fe40284eb10311f7625285df0bc6176c3ee88b510431fcc43c8023002e1e340998115102a2314060806910760e040bc836f0d42388c71b8eed0a8232fa3eec5df0bc6170c41087f10bda1cc477687f50fb21f741b78fc49043178c410880320a61d9a410c5c30bbe20842f687330d4621d4860878890430b442ab914d10f615b46858820a29b170c2f687330d460b9c08a878a9b1b178c19a8d8ca29701a474884951d2d45260348067228f16d42d3832ca28b159c1048e48a2870fc42475141887e13da89fc065092a05546d0513d892a000a89dc0a305153e2e03480670bc23e2c2da8330a27317846c65137855e079c13c4d7f86aa35fa657c433195d0b260a882c8a1cf027c87350c78ac6431a856c35b2159447630e8d468127033c04944d189a2447286cc4d721b13e8607a814a9ecf032c7b34ed980be3e820e6c19f03992e7e0698ed88dbb017c36e46eb8a821bac6ba42c9833a4442001c155195e3c1c361801100062e7a160c2c90582031a67ecd8105a633f289ac10f02f131ee1ac8c7aa26714b40fc8d36a2630d643074f3f8b923cfa897c2d3225b043c419512b810e02140ca5129810a022c2155127810e022c26651258b5216ac083512381be02921e4c521079214b2890c15702a236a22a3c5470b7143ce1ab8bc0920b0d8c48243d987b243ca88fc46f08e63cb2883c52303fa14ba836c199032a03dc65e4bc580ae04ca5d0d06d17422f125fad10716cd2ee65fa8bb8a23b13ec6384d518f0635446ce511b87aa10b288cc3c908e2123a7f9cff304e5444e0459112940b0d9c1b18a04a22f0d8c1a65115888e141286cc17121b109d615182748ffb010c3fe427783b609da889c3ab006544460778142a21f0ab413c510d82960cb2885d08d099944262e88c32a20f2cbc1b08aeaa1d70b5c1974d4985ae3522197c32f064d2a9e8758aa6a20b0a942a55103807201ba880c32d21ff04042dc50fd81720df287dc52f0b6a148429182f7023f047c01950f785b20b6c01950f386b60f2487950f585ba43d2870c06901824382188c3110b7143d616f80329de3171477846378b8a18da879c12921e13aae74b8dcf1d561b047314aa795f20dbc5534ba189d62e82878cd3905ee0b6401948a391462264272888ca1df34dc2f1847705be16e2214c09f085124761b0891ca17742ec4a884ef128d25664ac90ed89ca253a7dfc0631f7d43ae1b38363153143a63578748996f177487440fb89b632da07cc0f901f616e2874c2df0651439e270842a905f20bc27588248e0f33ec38350e386c63f12870c06706fa0c9a86cc47909912ee62e38bb8a1af081414450d18052434286ac61d1855434e1b38386a1a300640999084a19f173c2b8861286830d041cc50cd89c6351a381c5cf09de11ac3818612a19702ec2834fa78a4a3e9a848c52721210f161e2848e8ae315c424c4c09a06e30243a44d139a261cc2864c1f7040e00ca863c5e1045a4316292854e9fc73f8c22b472b8b961caa83ac46b20ea12fa861c5cf08d613bc3818616a1830b4485fc11505cd245e02a89169a630d1469850bd8bfe3cbc17250bb89d213ac4a25075a0ea126267ec11519f942e60c98195216f013c0994ef19de217b285ac567215d42ce83a8ee0a163112c20a50af841214c2856c12504260bda854c3f304bd4296275874aa14711ac2728f20a143138c251509f9a6e14b284ec2330a9d426e2b28d3ca077045481d50998896104a84bc15b0325425608a87e4a127177c2a750918452153a7c5c5e10a9d18ce2e586331f153c5e78b85ec995316f428f8ca8a11f082c29a4c518ace3142846c44b0a092b9e2758d8494f317142e585c715cd29ce2358f2094db29b453c84e514e529b627584e914d9422e03280b7018611841ff5089817613fa842c087010a065a804d0090855420e1518272876b0ed401950818ace14b283fc3ab082541f62ca84c0983f139460f8ee0908713ac38088429c2b) (ReplayFast.packedGroup 6 0x21404485550fa635fc79c820504a2169c14486070bf202f41bc802b045e205c42e883d116e0d847354c399872365a68dc8ab1a361f4a2bfc0bd017e15fc015822f1baa14f46e1516b827e13bc7345169847e153a68dc0850112346a7dec5ab1f79370e05e80bf0afa02f4015822f1b8614e4459450782fe071a281c0bf0a0612ac2834cf5810a02243e9835519e90e5e1aa8396a2cb08b42a785b506511d8619c87609bab375429d8dbca2c715a46b2515b806200bc1704f4f89ba0f547a78c2883fb148c0fe8c28921323bc4848117119532e62d0859d197145562ab8a7ea2a7131427f514f81ae035468f51239aba152a110c1cf04413fb62e58fed05c944861348072a177107c1ed442388462fe284cc1a92221421e06b906493a7274c08a8992a0630524016822ea04f0a0c5124959a17625644b04fd586c23b941c3826520612c5e2df835d162d35962ee8d649f9f0d1c12d4fad806e1e22371c38505261b8a78cc39d20e5185e2e484e51e3115c62e785710c2d3e1623285cf206e13ac2b8404b8096448a790c44f21b93b8e26f848e9d430cd45784e738c1618240c94e6b9d6214f47464e37852214f44694e13810201fc7394e0b88823f3a702c03d074a3a846fcc0cb00e136c615782789b370ce4116825a9b2f37a40bf8e1a9a5b00b40964d0b81e6050a676c0f302d532fe1ab819496b3079c1394af3833a05540364a738836111483f49b985aa0d322fac5f52242366a4d6ce0502aa365a137c1d104dd217e14b885e839706740e581408d0305446f1464b8d02192a491c0fd02952386026813291a72ffc1f18899801a004c370487d90fa07040dd88d290fb248c0db89b890d321a45ac892b036e2702434c86913d606d44b04869838206ec47043b387661334264853107564262431c51f1fa9217e00a8f8490b703d40a64853822a3b8a02cc0590429211e1a18209108e0bc43038af30a5d211e2da852e876716cc26484cd07664262410c4dd08591f761a987dc8fe334c41a285650676193412d46c986661b223eec33315e11efe06e84351ebd1ed62e88ced1e611e2602e90868dcb039c03286e48ee310e41d383e08e9703f47be45f7835626b22fac15702aa382a2edc4d31f59166e1ab85bf162d154e2e59165204d146e2e48eda892714cc3c34371826a227403480670a36166c77587311dda124c3fa84eb206e18dc1af856b06e21f6419885b50aa61d2c3f843718926227428d859b0fea1d8c2758eeb0e621bfc1b885991e41124e28d859b026a124c2ed85f5113a3bac3988eed214a20643c783390ee117d644e85f7067217d43ee47718382217a2fac4eb0c6e15ac2fa885303821e222fbccbf1032203c31b856b0be9176e16885db06e3146c44e859b09d618dc2b58eeb0e623bb4061850500ce01941b885f50e961e222fac0691ad90dc677587311dda40dc1b884eb0c6e1aac2e4813f061636c47358fb1088206fc31145db8a36166c3c78eeb0e621bfc2e485e7027e12dc2ed915b10fa29cc44c45db88c611bc43e84988927227477587311dda179c061850500ce176c24984b70f1e04fc731887d08de456a2edc89d0b92179c061850500d2019c2ed8819096e0cb441f85b7059e1e3c76d912d02121ed426f88688bb73bac3988eed00d2019c27590370c6e3b0c74b835f0ad63ec41938d6d101d124e03484eb092640da2cdc51b0fce166c084888d0b8a3b6c412459b8a36030c282859b0bea1de22cdc5e710fa12dc23784d310c5146e28d87790a36222c09a889d1bf21efc44e851b11160d146fc451b913a146c8a987f28a3720842ed8135113a01a403388470bae0b4409f87710ab613ac259887b08ca04546c08e0d1c22381c37a85f70b36146c29f854f11711dc62ed8847113a1dc446248479042176c0618505113a211c68585f580ce17d40ab81551c25211e44e855b1a5a32fa410c89d0046005c09988210966342a410c5db021204d444e806900ce156c46287f30b9e1dc440a883b02f21a8477690370c260d7c2b583310b6a154c3a588b48ee31fcc168813f1c6e17c62e78ced206d176e44e878d229e156a249d1551d2d04d624981350bb6156c3b8889d03821e322edc135108e20842ed889d0046005c25985f09043222c2f185df116a12944104847892604d43b8889d092220be0e0914e8ee3227442d855b0bb6217c2758846826b124c01180170bce04d43b8882f108e178c25283471f0f04cc6d1482f892604d4417889d09d6217a09ac82f113a04d42e1877d09d21e3a2e1c1c1113904d62f38493113a008c00b85c309a6135c09a88a31b460d1c2f184b6914706ec3ac45c38b8622748b185ed0e661ad441784e30b5213240ad81c11f0e228a8b3c3611cdd3e1e7c3878e914722742e185ed0e661ad445184eb0f1d228e3b385e3114639bc41248a38bc6228c1b18824a2cb07b412e5163913a07043b151618ace20328acc84706ce20128abce6302aa373a417c82f0926388e44e81c110ad20be41784930ee23d241b391590ecd228e2f1888c8dd711040e786ea905f124c44e87dd90be07043c744938b861f747118493105e228c8b0888d11321e3c2358eeb0e661cc435186ff093205448ab51598bc21e242b6863691471f742498e230b52228c2699161111a3bac39986a322b145867119161105e18dc2b580691c46)) (q (ReplayFast.packedGroup 6 0x3f4a6b3c1ad10820c546f241f3853e12542a081f29acb0a646ef4d1d8352017c06d863900121ac414e82931872377268dc03b1a1308c46ed4cf78a7a095c6f84cf585524052678c68f1f2e415431c83e3000e01ca672c25520e11b7636e83e099c73da46b04cd984ae1a0266ac81b1b29331e1fb8df0995712541f34ca182aa1c5c6ca4c3998563782619c8451be121366ca8de5070a0a4c069884d1e32376a615c2391bc529ce06b878885370a6c6f9828f1bc207445394577816202a4146806900320e9c61585370c9a08bc2bb8ddf005a376c147803b1bc201c431c8f8d07c212440a68dd7092a29cc4fc8dee985702a45f9803b13f92f3e29e8bce97eb08ec2c58de08e2f08fc6f1422584a6378a007c1a900be0bfc38b8fd11ffa401400782248e2f0024005871696eb0a3415282a71bba37940e982ff03e708947bc8d6683a3150c6f880bb017202d40e88d9501ce273c6f685931bc107460e880c9007601c431d862503e52bfe07f90fe95233dcc0384a7381d237b45398de901ca36540aa819d010201740748ded0192000c24a90731bde18e480086b112e60a6c6f28a0d1be529ce2198de8942b37cc389c38b0e25282e0aa81491bad241e2488495120d28165688de293fb378c1198dda90bb21746ed49cf80ca039406349ad82f605ca4c7c19f05261ac24b9c08105323f424a1c4490a2214121d6c3ad195524ae24f8922904f073c14880dd089e11346f78deb010610cc031892b0dbe3f247b48fd1043a06ac0d382fb104e375a495c3a707fa0f8c29e8df08f3b018c6f080dd007601c431c8f8d1f2e1e746ee8291039e22cc10e8df305f6113c2268def1bd6331c3b881ab034e12446eb8ca11bb11e766f080dd007601c431c8f8d085e24ac29b88491be6113c2268def1bd6020c3b88491092a375c8188923063e37646f281a50f3924ae3308deb089a24762c58df2922300ec4824907829a375a372c43f0dca37ba482c0d700e123966f082511bc5238e29e821e91b70c5c6f148c7874e100c3738fc9194d230e1898de2917f020478248b79932377a430c86111670374455c29f1c15223e5398de68dcb10e42198deb1bda022c37248619b2a21761258de290ab00040058afe909b08cc6f148499bc221242c38df090930a5406e8e0b1bba21161208de29083052407e814f1bb2069c416c49f1bdd209e5ba8dd8903b35d46f4481b84ae378a404c541074611041f44807984a39ba3ffc35d0c9d1fee1ae809703311fde5708b5f06c22c9a3f6c7ed15460dbc57a47ed86ce0d8c54947e9940a282c1b08a148fbf1da448e892a8ed31da448847db954e2fd23e9cee915c11ede0698ffe8ecb1d944a147a38f461edc4bc811512e51ede087811113f91e8e47288c7022e238a3d0cd1d1b911e7614987888f230e8c65347859b2235bc2a08cee8f07014c2de85bf075642ea3c0c7810a7614f46b9478199e614e4671477799621b743b9c01107c11dbe46d89cf022a263a3b4c905120d1d967f2905113291d6e1b1836715211c4655c8b0706c22d022bfcc2b06ae04c2265c1290995006645580190fa5140e11682608033081443180190aae22ca265c35b09be4212184c20910c509b6042808919e102fe26e83d5225102f62d585b50a91006600c8085011233c43e940198afe006445f402182aa396a00cc26d005200840a4876519ea02f400c808706f20c2409684cb0a0602fc71e8cd902a61d6a281c791036a1eda265c08b010a01ec04388b71bb2387470c8e1b019600dc14c819f08721e22184c0bd19ea00841bc826d005205243b280850032021c0c7810902661ea428184a70e22210440d888f0f220d8409f8e3c84db00a401081490eca33d403580850032021c136818f02120c24099426d8ee61f7c0148019010e04b43d1810f135902fe1b183670ff500863b2855519ea008405f80bd0116021c2ee8d65067a21748b286050c3215ec13684cb0ed222cc461808b010a01ec04480870ada39d473d8e7d1bfa39fc14c836b0872032c7d64769810e218442a8851109a15b42748e808ecb155467a80bd010a00a400c80870eee2bdc0c78607021204cc6b283790f52140c25383090e22206c3fb8791111e210416a836102f2175c09f8ce48e231c4401481490ede1fec413882d06ce45aa388c02902921c443b287810ed21dec0bc84ef1fb61a82388c3630e22202440384ef02aa39a2388c3630e221fb48b587e88e2317440bc86a102aa1aac61943098fbe1dcc3ff881d10c20b4c0bc87110ba20dbc18484a7027e21223bbc77709661e723bbc019005204b404280870aaa1e8461c87830eca12b425984b50ef61ddc3c28f410dfa1a4c3ed833b03761dca3edcf2b0ed11e0e0428029010e2114256814b0fd21e0c684833d027e1f6a422c55519ee02140148087036a12b4259814b109221143c18d09092a361419e87fe8f430064014812d0aaa1d6c67b8cd50f4133de014833b068a05243c14cd5817a00a467b814906f2335267bc089067a217471283491c51335645b834919a922de0448cf7116e382266ac08519aa383c45bc1550eb5217605e837c8aff346c2bf855510ba0cec45f485d915615fc2aa88bf017a02d404280891aca181c86b82cc907b1554820457f915615542bf851f1e721f4a40bc0bd016a0b322bfc8ab1a36205c2bf88b2902f) (ReplayFast.packedGroup 6 0x7320b7c0bd1bba01846eb81a31bd207442a08441064a05bc6f080d908ee0bfc3458de482df0c940628de9017a37742a080611bae068c07682a3054e377c6f281d316ea0d2417f81f3092218f423b8def0d0e036c7ca8ded1efe05ba192cde9017a37742a080611bae0c942a180d9028637842a4c2ff140a37922a1cde9088202f46ee854100c2375c0d1807f00be074435986571ed2415423b85431bc217646ba8d95002600141f4813f1edd150e0308dd7017a37746f18de90882068c0e8807f00be1acc7b48541048a35e46ed44779bd211040308dd70346074403f80bd1bba150436d43259bd2110405e8ddd0a8201846eb81a300fe074417d86db028737a40308dd701da008c01480c901b6031c6f68447088a37bc3658dea817b37a40308dd701da008c014802d017a050c06480db01b237b46f082a51aba33d4414822f088a37cc6f782fb047a37ac6f885390d95050e0ad80bd028601846eb81a300fe37a40e883251be6378c120823f1be2365429c8fcc864b01fc0308dd70346074402f815b017a050c3298f0701da00b4159822f05f60c7a0a1cde900c2008c014802d085e110421f8df31bde0acc11780c705be041c23c8477219502f60ad80610286211405e4143864a37b40ad854905621fa40308dd7034637a4076802300521124063829901ce18e46ca865b02aa050a192cc2b1bc2056c2a482b10fd201846eb81a300fe37a40e883251be6150c40ec5931be11fa603080d90c22378411e80bc8a93152461941cd80c2375c03f805f069207322a4c15b1bd201846eb80230052155405e82b30a9210bc21980c71bda03a40738de10e2f36540aa884c8a9301840ad8555017a0acc308853700c2375c0d1807f1bd207446f1823f1f9a365205ed125017a15242d981068dd3215487c468b854e0ab46f08ddf01b222fa2a3c0611bae008c0148a9501d237946ae82ff1bb9133e31f9076850b07443268ddf01021e220dcc1b900e109be1b981b9800a08720d9cf791ac106966158ddc81ff19bc80281d305fe0872030cde901fe06cc6f982b31bba01841578ddf03a607441548de1043e14f46f882b51bca197c6f182fb01fa37641a480d9049a376c14287e904dd018607f81b31be60acc6ee806101fa376415a8de5055e377c1a482a91bc203640d280c500fe0744076802f0d0e40147ca89fd1fa106ce267868701fe06e46f082a51bba0a8c0d944cf81fa376407f81b91bc20a9c6f282a31bbe0d241528ddd03a607447ee902e837306e46ee80fd1bb203fc1588de50556377c1a4838501b209bc2c48546837303640dc8def0886133a2ecc0d90a82176442e44cf834a018407e8dd900fe07447e88fc90d663da46f485411aea1b6c00982fb07d212440a741b98e2e03640d280fd1bb201fc0e88de90a82133a0d9cddf03a620720d2c0fd0336376207fcde9034a37ac0dc8df30052008c0d980c7019203fc6ee80fd1bb204040e8802f0a8211040cd86e90d1506966f481b91be603fc6ee8541034906e60d9857a834b00a401181b3018e03240d28de501fe377407e8dd903a210e40dc8def03361ba603f84cf8db60bec42541b980fe069c85586da836737a407f8ddd0366365c6ef842f00c203f46ec807f03a206e46f9844f089a37bc6f581a709763d8a0dcc1d3085e03f46ec81d11aea150434788bf20aa069c0dc8def074e112c6f541b381fe03f408080db0c2237b42238445099e06cc33ec0d31b2906ce6ec80db1bda11146f584471bde12ec6f9818f01b237840d982550a9906ce6ee8de90a82277c0d98954837310bc1f141a581fa3764076802d037219f433881a5089e11343748dee834b19f433881b90c2203f46ec80ff1bba00b446385371bd232840d281d101da00bc1a488bf13fb05bc21c84b921b637aa463c57903711ba66f58c3506923282345d0db08261354264467d837203f46ec81a500fe074407f8ddd00c21844329842f0d1600b42bc85370e863282308c0230052032406d80c7089237b20dcc0fd1bb206940768023005237cc46380c901b6031c6f68447088a37a46f78deb0c2212ec0dc86e9080506e606d8ded088e37bc2228deb097602ac338867d02d606e427b48c79be603f46ec81a501fe377403081d1005a09e46ef81d3069240bc03f81d11fba3e2438bc4411bd103fe46d80fe864b11045fa8d95109208f47e685391be103fe6f48c2d185e040407f802d045e15146f980fd1bb207444fe87171b2a0c9406d80d51bda37842228447047a37ac6f78df10976231a650c2791bbd0c9638b83251b2927f66168c2f020203fc016822f0a8a37cc0118029018e27f46ca8bf501ce37b24fec0290046031c064810101fe00b411780fd1bb2074419245479be208dc6ed4325985a30bc2a28df3088214dc03f88411f99050e7b581431bde12442828511185603aa18fcca102810a666f680e71b2a055483b41d19b8607446f98295187107466e1828d01da00b40e8844f089a37a46f78deb053208bc17d831f1bae12542fb8f090ee10c7e0168dc3051a0a641178c2f185a0404192831f1bca44dc6b2429983a214dc2268deb089e37bc6f48dc3051a03b401682791bbe0a646f28381106a0bec3658dd683a3370c1468023005200b406382791bbe15e40e889fc8a8b15142a34dc39bba0a5c6ef828d1b2f00b413c4d85851a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29e6fb8ddc812b025405382a9105102560458deb087237a2030c06100d202546ee40a79b2a37840538ddd0e2e36540538ddd00c2230c1c040a780c202563608f2905f60e046f2406185660ad46ee8f291bc9003e0178de9017a3764007842f087e10e41118dee801f02f46ec80611bae074407680230052050c6f7813d001e02546f98349089e031c0538ded02c6039c6f08d9502aa3dea053c00f028637bc1a4816f027a040c6ee8de900c2375c0e880ed033a000c07f8cb11b2a33dc3404095801e050c6f78de9020637742a0816f027a01846eb81d1033a03fa007c13d020637746f480611bae074404a80a7020a37cc2a0800f1bca0a9c1568de11bbe162c3a18ded0d1e415421e88091bd63be46f340a7818a04f40818ddd028637bc6f480611bae03b405380db01b237b46f0854705520a8c0a28df31bbe198c2a08ce2820b04f40818ddd00c2375c0e880ed056a0abc6f28ddf03520bfc35f4095827a040c6ee81431bde02f46ec80611bae074407684c51bd6020c08281b31be60ad46f281a9012906ce05e8dd9028637bc2628deb097204f40818ddd1bd215042034105818a04f40a18def00c2375c07680a701b603646f68de10a8e051432e8c5b020904f60818ddd028637bc6f48491027a036c06c816f1bda378406285110a8e0aa415184ff1be6377c2a08d611bf6041209ec0611bae06740d980611bae040c6ee813d027e0bec1588de51bd2017c0e88fd12002099c0818ddd00c2375c02f81d1117e1b846ef81cf1932376c13d83831ebe3782133c53d20ee33546f8413d828637bc09e82671be60d24227906f05550ac66f480611bae040c6ee805f03a20bfc09e83491fa2400480282ab0a7a37c47d781b9050a376a155c1d102061b6c6ee4285849e3652133c1031bba37a40e885410db606ce0a18def017a376401780831bd6112c0d9413d828637bc05e8dd9005e031409e8083044737ac0d9c4c521b504f60818ddd00c2375c02f81d11fa2401409e8df3055e197c6ef413d9bd207442a082228207050c6f781030556377c04081d1054a378406c80611bae017c1588de50352195c13381051fa23ea406280ed0c4e32c43618681047e3652082c0bd1bb237a425c84c5080637aa081c1431bde02f46ec8105020601846eb81d101da00b46178c2d02de04f40d98df30a8a0d2411782fb033a3ff20d9c1b317ea36546f48c2b109107360aa8d94827b01846eb81cd027a04fc0a18def02de017c0e880ed0692194c783831e839b06cc0a18def02de02f46ec8105020601846eb81d101da00b46178c2d039a36540ce8bf51be615141a4822f05f63b620e6cde900c2375c24881b3028637bc0b781d101da00b4142819d03990a662259152850b050c6f780bd1bb2020c0008deb00de112c262864309fe1a142848456839b017c76c865720d20bec82a8007045e14dc32341b3828637bc0b780bd1bb201846eb805f03a2008c0148ded088e031c0ce80e71b2a05540d984910a2213fc2628deb01061ac431c8298836737a40e88fbe82df008c01480c901b6031c2238dec828705bc6ee814301b230e20a1c1b302860bec016816f1bba0ac41178c011bbe020429b80611bae06ac6f4805f03a2195c82a8caa828705bc6ee81b3056201846eb81ab1bd212540e880ed02863ff4040904d1bbd050e6f480d90c22050c6f082851be506ce0b78ddd1bd2008c01481b3039a032406d80d91bda378467a82a51be6050c142c539047a37c20e6cde51bd203b40308dd7036617dc7d4816f1bba06ac24a805f03a23ff44b98ddf05560d220d9c16f1bba01846eb81ab1bd212540e882fb185637846f180d9047e08cc6ca8ddb007601c432182850f12415429b8c9082df05bc6f08de9039a37cc2a081b300c2375c23b814305f615220d9cde900c2375c07682a3054e377c6f282ff036617da23bcde9039a37cc2a080611bae06ac24a81d101fd07360b78de1055207341a4c02d010232820e6c16f1bc20aa430880611bae06ac6f4849503a203b465881550d0209446ca416f80c2375c0d58de9092a074407680d902de36546bd8df1069237cc0e68cd91961073601681cc869303640308dd7035637a424a81d1064b150407f416f81b201846eb81ab1bd212540e8802d01fe15046f9816f039b02046d88dde82df01846eb81d1035637a424a80ed02aa32c207fcbff11320fa205ec1cd1bca05bc6f080ff017a37740308de91bae0c943728d9521561b02192c1cd1bca05bc6f080ff215601fc05e8ddd00c2375c0d1816f1bc20364192853703a21b6a0e6c16f1bc202f46ee80611bae0bfc0e6416f82de37cc05e8ddd00c2375c0d1807f1bd20744076802300520aa43088349018e273c0748d951bda05542198de31db20bec17f87131bc90d260b78df300c2375c0d1807f1bd2017c0e8842f089a113c32b8deb1bde415423b432582de37cc0308dd7034601fc6f4805f03a2378406c83490cae4154192844d089e37ac6f78477874e12541f0432582de37cc6f080ff0052008c19243499bc203fc0b78df3004600a421783259ae2031a0f9ca0d1bdd073607f80d9017a377401681f3039a32820f9cde900c2375c0118029085e10cc0638ded01ce3ca46ca40ff81b205bc6f980bd1bba01846eb81a31bd20744076802f018a0ad41578de51bbe0bfc1a480ff13fa) (ReplayFast.packedGroup 6 0xd66f18009053a379414f8df3052237843898009052237841298df1015e375c0e88d9502aa001c06480351bb641cc31c8f9701620bec5e78de8806b002414882451bc100260048de9015e375c0e88433088210fc6f680611be500260578dd703a236540aa8009014e377401a8007001e0204041807f1bbe37ac6ec81e102e6193c79684c30ff5029e0e88d95015e375c0aa80070192029c6f0810307060e7405e4103801243f400340bd800e03240e890771b29029e00480af1bae001c06481d11b2a06747bb8de305f60e2c01a8081116d00d60578dd7000e067406481d11b2a01747ad4009815e375c00380c903a236546f281a902aa029c61c8007019207446ca805d015e375c6f281a9017a3f4480286b10c7200246ee82ff04dd002600480af1bae37940d481d11b2a017400380c9017a1ac431c813d1bce040c01a803b1bb6076400380b9016e07446ca800f045e14dc8898deb0dae37a2081c0af1bae37940d481d11b2a017400380c9017a1ac431c8102827b07446ca803d000e03240e88d95001e282c03740bd9bca07446ca807f1bb200040578dd7001e05544d68b4e8013379405e80091bb9040e0e88d9502c6001a004c1030012000417d80af1bae06a400380c903a236540aa8cd300dd040e17d80af1bae06a400380c903a2365402e86b11fa218e433b8fa9027a040c0438de6827b02bc6eb81a9000e07446ca800f1bda03a46f086fb070a37644d687b6820702bc6eb81a903a2365400380c9016e02d40078c2f185a378c187831901fe376c01d878881ff07641d640bd815e375c6f281a9000e03240e88d951bee02bc6eb81d1039902be00380ff0596040c6ee80af1f2e02f417d865f1bbe001c07f827b1bb63ebc87e8de4817b003c0a440af81fe069431c800701fe03a46f680af0922127c6f48def0866068405e829d1bc636146f240ff9bd237840818ddd052202bc24880ff0c723e347cb813d02de087c00983e4827b02bc24880ff0c723e346f081031bba0a447cb800f1bda10cc1f080130286087207fcde1020637740578491105a0a4421f81a1017b001c06481d11b2a017407f816f017a37b2081c00f11b6052205ec74100022412003c0071bd102be007814a810f00f44824007801e021c0578006810f021c6f681d11b2a040c06c81451bba0a440b78622800f04f405e813d00ce06e421c80071bd506e60438ded020605146ee829101b203fc0b7c53d198d001e0438ded1f56021c6f68103028a377414881d11b2a03647058df3198e0abc29e8ddf0e861a3c7cb90550c720f940038372827b021c6f68103028a377414881d11b2a03646eb813d0a6e05bc6f98623087e01860308dee82df07446ca8103028a377414880d91c1504f66eb8103028a377414881d11b2a036402e813d1be61504220832511621b8436d86b1000a04fc344413d810e37b408181451bba0a440e88d95198e14f436b8deb1f6a377c3a18f970c722f1c1f58de6810f040c0a28ddd052207446ca80d9116605bc2198df30c4614dc0438ddf01120abc06380671bae06e409e805d0d623f443c487410c7240140029077027e08720dcc1a903e63792043c1451bba07446ca8103052210cc06c86230a6e22cc6f9816f001e08846f282b5044a07cc6eb8abb010e37640d381b883e706ac0f94225828a37740e98081086607446ca81030522036402e800f0d623f443a08639200a124483b821d027e0892110c1451bba074c040843303a23654081829101b2017400782211fa21d048028491043a0bfc112c14b1bad088621981d11b2a040c0a28ddd0522003c0d48dd7044208743478f970c720dcc003814b09222c42110c1a91bae0bec4204145828a0acc6f98103108a08920a2c069044237b47d58deb1bd208846f68069028a37bc22380c70032331a0a2c2211bda01a4663810303a2365400c80c7089237cc29c82950dae05146f14221908a37c42c98102828b359c0d58dd68207378408181a5028a14f46f4414583a23654133806700d2375c0698ddd1bd20a14110880f05fe37946f182451bb600ec0388639028a2852110c26703a236540348ddd01a60bec1108ddb048a378a142c1d11b2a099c0348ddd00ce034c2aa8fbd050a0bec2f0832d048a376c110c22100762a42142cde304ce0a140608ad0850b07446ca80691bba019c0698dd70aaa003c6f28f8b0352282c6fb4267834a099c6f981d11b2a0a7c33e8de90882188a133c01903a2365404a82a91bda031c06d844d1bd237ac33086df1ed22fcc01d8ddb046237743a1827b1bbd088e14a8fd083a323940e88ded01ce206c6f8801900ca37a411182671be6112406382b3055e0ad46ee8ddf1bca1d0c802869b06e9099e40d82258b1237c2111c0e7103637c400c80650a7a14e46ee8df3056640520e8c81b103906e682f8dee836710cc397416f9bd237740d98ddb02de24720d9c29100c6036c217800f10c237cc226844f1bd637bc04183a70342234c35986b11fa214f47b486391f9237c41f0890705f606e4142416f85720314413879d1b29058e0648070828b3e5c7c68d750026329a0a1c2fb029104f67da80831bd504160a58149093a12841884103844a37c205ec491029502560748cf480c336540aa80ab015e02c404a806900c237746f08de3017a379438982fb1eed02f605580af00d2)) (q (ReplayFast.packedGroup 6 0x2bb448f913514951ade3008cf91952362416f8d368d5f151c0dd8b008a8f151c420851887271a94252835d06b20e4a352c35d094a0d6432a882c8c2326a44db8987138e271416985c5108220cc57e81171351151e520884114bd14664e3903316d913465258a4114be3c9c52e43939aa62df45b4859714b10c7e180847506ba18346388b6f186d0c06252835d06b20d5418086110eb60e4c1b08363134a1c4408b8597095a0c7a1c9c35506b20d7425283010eb618441bd860d0fee181c1c9850909a22c7c27d84ab0a32056c1a381311cde213472d8e290d6e1d940ce8a0f0d8a380479b86a5083a2ac21c9c35506ba21a43ad861106aa0d641ae84a5060211d425c84910c1a0e4c0dd81c10d5e39bc0ad84c909c6151c46546af86ba184446586a58d6a1b1c34c874d0c2a16141c3439385a612e424888290a8e138c0d08c7102b6459c35b86990d4a1abc3a682e7221218540a88443072520a64ce81b512151d6e308835506b20d74252830106f620a451e898106c61d6c0dd8a388eb7260451b84ab02620d1c3ad88ee905318441aa835906ba1294180882910ba265442fc1b5120520a6308835506b20d74252830106c20dec098885f095624044c9882914d5217e1ac835d0c22217c47c81b51315217e1ac835d0c2206ec6b5461186aa0d641ae8611130a217c52984ab11e606dc527485f86b20d543088a3514aa0d74252830110bb17441b7860d1e9217b4271873318e21ad48a84829868e1d6e0888e288c230d541ac835d094a0c0423a860d0c2218341ac835d094a04c41aa87f7095a1d6a40ec117119d1d6e1bd834712522d9c553884c8c2318444cb9033153918462e585ed1db61ccc39886110d6a3bb41b7901d10523cc2180c60d0fee0c0457d8a890ba228fc4d382d1122644b42568af886030c043ad89830376290a3adc13110ba32cc1bd8e2910d202bc0e0875a86030dec2558347060228cc5458a9910ba165a180c301130606d4478430182620b4442e8e0d1c520c041b3881d165d217642e89ab022a233242ec117021e24522a3c36105aa151c2ff485596462d7480f8bee909b38a40a88e5a909717148964849938a2ce40dd8b768d931b245f048478d922d544f381b512b921160f68f9a90830d8c7a447f7893e2dbc63847ed8fda1fda416c9ef0cc62fb48198b929053056c611482786c639ba0f3c5b50b5616c42db81e7209a36c42a5481d9066292240dc36f206d20262e585c5158d1fee5d08bd48a0f066c28342ab84120aaa3f4c43f19551f7e2e790488f6f158c65c479d833a1eda3c8c4cb15ed1dbe2198a46878b13741e24769806e37e2397c5df21891b8e2f386e2898f134c26347278aca211a38bc5a50b5a1c562a785748847038c211471386b643ea37dc2df22011bce00d87268dcb17046a446e38b8a2ee21c9c39322211b8602a8f348a0f033428346db8346342a1c7c389071e183a311c29f0c451b5e2d48fba8d970f3421246c98d9206dc0e089be8d93237449346c386c21a2a1ebc3d5079214b42d985231dc60f5c80645838b06417235fc3570a5117c609f85f08d67076c6d845f186de0b542f8468b85aa340a157c567055d1a2608490968d0315b477946638cc6296a33ec5671ead198e5408a030cab0814329c5670879193e11690068c971a346a5464786aa0b14810463d8ada2fc2010c0211b8d18b673381551ba5188e22085410de518465a08117138117de2fd8870842f085c15c825a8be7159419d45d99c9605546dd41d383a6217a2bbc5f30c1d152602183b90c9602422a3c7b50e8e1a8c35a81791126445a2a2ccfb1e6d0c3e031830e8a87050c2a5452985960e7a1dac127091a0ed2001c433000513fe0ce81c6898716d416f82dd213d11de11185291e46007409643418c360d4c1a0443d879a14d2208c01d005a04ba203c2ef19790fa63b783e90222045c47e43e9927a043c533439d887e12541f44385920a10cc74e4349832a013c0c943258a5a1484804431f954e2baa18cc44d08210c465d08be4861f1e44220862c8563304c29842afa26607e46098d37211d0ab61728f2f0c290aae6228f0e85371814216428586ba064a137c22d1ad9099e2e28bd2844b0d641008ea0844700bc00f812c8443044408a898a843f087c4e4810f14c1087e0888115131107ce0458069056640e20f0c08b0896031a0ecc45d1e05074630e8357073103fe03480fe839b0a5c45f41b98b8244c20d2c35b181d05be16888531e7d051607180a0828716d42d38328827b08144314103856a031a075c1311aa102f620f84168163036411140af8ed21f7c1b3836f122502b60c086e2814f0d5c1cd406181b62bba01ac3530d91003e02991128013034c89e4007801200d46ee80071bca0a4c61c4007806a3774615800f05f600d46ee80af1bae07446ca8155001202c400380c91bc203ac14a828f1be6377c6f48cc70c9a15dc29b8deb1746223a007c0351bba02bc6eb81d11b2a055400480070192003c0538de1051e0a4c6ef8de503c241dc03086390caa3762053c0351bba00240578dd7000e029c6ef829b1a11029e0538de5006a37740578dd703a236540aa80070192003c0f080611bb2346c38a40a7800e03a46f680351bba02bc6eb81d11b2a055400480b1015a032468d806f0c723474440406182e6193c79684d70ff5) (ReplayFast.packedGroup 6 0xc7c3b541198ff222744518856821b1fe42ad878d0ff2215c0348067021a04641af83270ece0d9c3c74119913a01a40338065004612a43bc8eeb0e661cec35a832b0d3a04643ac876b02e60e1c7a0817d1b6a0c7c73886c11c75046644e84a90ef23bac3988eed0e9e01a4033805b02f604643c78f471de20ea427984f101a6264414f883e8233138c7a4878e822f019c034832706be452436b815d0ec61b943bc8c090f1d043608b914900ce01a436b8509021a11f43fc855b02ba1d8c37284b6822f045c42b87f9038606c43b385cb1dd21ccc398832b1dda1aac249876b09ce0462249c7f90ece215c0608065090216643c7837f0bfe185427683671e2a371c14f8fbf1d61045e248850908fa156c25b410d8ff2156c42b8827021a045a1b2c27d0599045e17181350f1a0dc408b84e3023217143c741198bda1cc4776882f0f1d045e033885d09463c743b3847520361df40f68633076e124a086c10d0232045c28484a90f1a1de423283650752034c395483fa296392a395c06f0c7e19b40d081c68753019c0328dab092a372a1b2ceeb0e761a7439886ff0b921d3c284806900ca125c24c8365070e067406c81c70cf619dc8008fa900de05946dd901b0e560ea466543658e9e1424034806700ca016c1af81a9107e0c9c6dd914b0ece14441b28e9501a610cc4c8482f80d2019c7a485ff06be20ba41fc06900ce0d7c17f882f864e1d9a413c7f90ab6165c3c647f98ff2019c0328023002e209c0998d50904f1fe440cc4a5095e0dc23fcc857018201a40338065109a17646c9884f0ff221ec40c880306fe209a40cc06900ce0c9c89c835f105e21d23fcc06500ce20fc8ab884f1b2601a42ec885701821fe40108f4906fe44e445c8541141a18b23fcc06900ce0d7c193881910820d9c3fc483f90ae008c42680171b4604bc03380650ab6138c42884b710be351c8708f0b0042218440cc81906c220fa430c84f00ce01944288023109a005c6d1812f0ab612dc271885f21c21fdc2f68733065604246a38f0b00423d048ac485f909a156c42884b71b461f0c2e0815d0a29217603480670dae30da428c8570952170a427c55b109e0824456484f909a368c3e1855b10ae0304033806515e220541bc883b06c20082426c857109312bc2e1482f8a823bc2414c12906b63b8c2db82f28f43019c03287a0904f0d9c0104809895a20222adc857096a12b444e882f0ab520762568343101312d41b847f78b92172c40247bf87aa13747aa402f805e008c0c888951d4100267698ec5087e3b147678e65001237423bbd04d0505147e536851f14e9063e26b8f2d031d1b763bb800d0db91d960b090c28eb711041f3465d8cba19ac1dd471d8b922022388cee7091d1c160db89b48dfb066c0ce8e388d6f06ac3df46af86b23482352c44d0825041e23c81068d2702247e3463d80fe1c7231ac1cf11c5152e1fe8e328a8f00ec39e451f94fa13bc5374485a0c62f72233c5bf153d10667748eef0c290e1678486da86db00e4069815700dd0c06040828f1fa1099e31e8bf6835b291c01e912083230cd464d418388963d3401790e4819b16ac2da854a811b0234256835d13ee12a404684ad019a060c0da895e830706ec066c08d09520d5406684ad16ad03361808355011a03342568b4c819b0d540468b63019a0d542538b3e819b0d541ae8385019a1bf43498fdf02f218d2066d095103a1f92046c4a5019a02340dd8191070a0d742cb89d0819b0d541c28191094a165c59f408d870a151c169819109520c041ae83550d4a02345a389bd109e12940b08b3b08ce099c55081790d421a9c3828ff70cea1a3460284bf069a060c242843b035a0db4066841884cf0d54254854710a222741c281910a3e2d4c2e382d30aae3d12046c3850a8e0b4c0c88301011a1abc0b082668d5f0e140c8854702f21a9c34686a509520c041ae89db094a272c23384850a330edc33e408d870a06442a381790d423fdc254835d104e146404689ea8a330e140c8854705a60c04133c267106502361c281910a8e05e435386750d4a060c04683850322151c0bc86a11fee0b4c413870506020d7425285190c1a0f34192842b0aaa100483e8f448d4b0e142a3819109520c041ae835516a227945df816102f21a847fb882717b9151e2548b1d06ba0d542a38635934e06dc489454786ba12a40dd8546870b0d64331422187460e120c8c4a50c6a0c041ae835904420644308c21f131108861ac835d095218d4252822106aa29340e088f483230d641ae84a90c6a1294110819106aa1a9447988c90c22217a352c63506b20d7425484a5044206441aa8111130a18444ca422194c6088447c4635894a0d747cc451f8aba182c300910719f2147c877461189d221020c8c4a506b20d740c84547935e070446644e786c20b5477486350e661cec0a881a101de0b2435a869d1f523b944dc83870cf60204147817d112603647bd84e7038d13ee0f68e9e89a307d41018032843f087c49b811711ed0e4e1c989d30222043c53543939282237c08b8900863f0d844dc4301895a0c7c27d84e306ba12941ac83550d4a0c0442484d107262cc40dd89c289a32ccc2a38b008727155426890330c210c06352831f09f6138c1ae83010bc6129423a860d224e0d641aa8393220e1adc3088849170617b439986a30d5e))) (q (q (ReplayFast.packedGroup 6 0x138c78e84a30a5a118c10a880b1a9a33ac09d421d843a143218fc7e12036200a10ec7190e360cac36285ed0b2a172c3ec876720b2200a10cc3f7021907c608683f7043104360f88219021a07c42b38b7b0016057426c90d4821b07c408683f10433002c0348065067e0982086c219001607c41a980b7002e0cfc08682ab105202841cf8605085a219210cc4b703e2363400580c107020cfc0b641f19176002c0328023002e07c410c83390fb2172c2f687330e621ce41958eed0dfe1a4440c87630fc204cc10e889d026a12dc18f83b71a260ffa18fc5cb00ce019423f846309461fd427186130a1a162c2fa421d801618742e5881909521f843f384651a1e04fc3cc90cd0931086603480651a2609820f8c8bb03e2002c034806700ca086419c900704c20d7c2aa85670ac622bc34088a484330864034806522c20974102880c8433002c10c8339102108660348065002e009413082590ace08520f8c8bb03e2206443985cb0bda1ccc35182d1217e1e1a0f8c8bb00d201942b3855283df0d7c0534117a292045a0e1c61d06ae0e7a0d7c1151db5069618f82f682e704a40d285b71dc504ee3cf81b70ecd045e005815d00d2019c19986d70dc9044e2578d4c821b002c0348065058a045a085c4d3187d002e3c58e230952070c1b28887022604340b984af0216215c0f787330d46002c0a8832b10d61f9410e8335100a086417e82ff02760b8c0aa81af0d6a05ec0608065004620941bc834d1b3e05ac203866f1b721a0c0f8421d843a1f9a1b2c00b02aa054471184af0226042c0e1810d00ca008c00b813f06ca21d440183350266368489f8fb110f50d9608581c31c4612a40f787330656002c182c1511e8108760bc882484373e5c31c837283df17b477585c7110d075621983e08227215c2e1800b022612bc25485090216070c42b806900ca05440d781551b7a07bc24a888710d6192c0ea41ef80ca01a40058155095e05446cc87c31e6605cc26d815d1b82144c30741d58fca13d43878fc9148e0f842348482822701a4032811303aa10cc0aa8dbc83ab01a403281551b7d044e288815500d201946e0843f1b79002e42b806900ce002c72681c1113a044c21f84331ca21444727411380d2019c032800b1b4a043442b81bd0046070444e84af02ae381c2038e41007601c432186850216044c0ea84571c9d0756034806707ee155c7294113838601a40338065001636947268857021604340118017038206f40d78157113a381c25484af080e04cc44388751c820cd477585c908ca00ec40787310e6a01c435586ff0c720c1424c870d06ce4502005c8570216070c00581130382227425484af110e21d477585c908ca1cc437f8ca3087e1262089c1130016215c08581c3038206f40d7889d0dd212a414e8291110e18c477541138016215c08581c300ce01946d781c1113a12a4257888710ea3bac2e484650e761cc433486ff02b21264084843f00ce01946d7800b02e6215c06080b7004a07040de81af113a234c0e6829d0522369c6d68da90ffe0d945e0400b8386030c060806700ca002c6d785410afa36ca005c8570382227425781af037a0434033802302ae002c089803b03aa38442038e4483ab12a4033853d08660f7c0ea87cd040a2212089c89d095e12a408580710c761894089843f07be3ec44464113821a019c01180171c22101c0998e4505c607ba005c89d095e043408588570b8e17b439d869d0bce05cc0bd8023002e002c08980710c763fa4312821b043a0ea4003813305c620da1d4c07d1ece1e2414e8386843b05cc0bd8067012237d210dc10d095e044c038863b1fd205cc0bd8023080e02440034113821a019c011803b006e001c2038df480172274257810b10ae171c2f6873b0d3a1ccc19581130a7a002c0008005007600f410d810b0bce0434033805b1fa21d04802821d05f60d1c8a2887308ca120a005c89d095e044c2a084a90216215c2e385ed0e621bfc03886391f2e1c341d4878900161d4c3aa8c1d043a119420c84f709310ea608588570b8e17b439d869d04370a74148838683ab391c1fb8e48822705cc08680c1016e019c0118e11080e06147228e3f007601fc3c48291052e39641b28e568217215c2ad878d109204340e183a90ab61e3442b81d510f20454089810b0fe60cd440a875700d2019c032805b02ae05440e081bd035e36bc6d2889d0432086c254914d11150ea640e88b483ab043440e887910ae1e340e0889d03aa1bd477688c521c620ea0eac4a91e82222a0b9c85702e612a444e81bb02e612a444e849310ad05ce086817303aa20743d941d582e61eac0e187af07523bac39881d502e61eac775873306560ea47a087a683ab1d6442b81af037a1e9c23285d30ea20434034806700ca016c089810b1a9a055c0a883351b5e36943cf83df07ba075410d8f5282e70ea4086885709ce227425a84ed0f1a1de43ba8eeb0e661ad41958f411a9a0cd43b3817d02e513b60da885689cf04342848371068612da1d4c857095e22741d4849383821d621d4c857095e06ec44e431f8b6e123a0e1c0690ac6153406180c10af506c6168903a82330d74625411784020962086c7f9021a1dd425787f9021a1dd4252889d0ff204343ba855b0f1a215c3bc83711dd60b8c39981170d6a1d9c08c84df02520d6c0c9815b02e7) (ReplayFast.packedGroup 6 0x3cdc39c86670e621bfc399832b0b8a20c45228b0d022a214c2328371037a403c24182cf06be0da41b58049066204e424c815909e21e22165c36306e10ad68298a848323041c00c819103bf0ce40e881c3054e0b2c04e911d016e09ba0c8c92512d20dc41b18918820f077c5ec40c182e2041a017c5e106b60b5c00c8555032200bc19a8ea1045a0304196872f0295077e15a81df06b6155c00c8191044a3a8406090c71445077e2ab81df164229fc5f589630b8a06bc5c884a5069a2eb20efc36f06720de42aa822d0e5e178400c87b7207a09bc2d685b50a4e050c79090dd08923f840ef807704be07c41ff437986de0ad411683390aaa0e444a48bb314e22c342e28edb0a8a0de40d7810903da2e745c4825f08de0fcc771439187220d345424391845a178419c855507222c9c27586371e9215ac1af854287231724863822d0bc2006419c85550bda1ccc351903503da366c12f82c500ee0434194835f181228a21c5c5bf0bf641843a2436f8aae0dbc5ad83878382258a1c0c12100150dbe15a8bef0b8a0de41b78af514a224945a481af1db62cf4084846f1dc60f2c59a436f86de0d8c0e0891886fb17842aa916486f3171427486370b0e3c5a1b7c1c106dd0dc679b873b0d3a3bc42c4838686df25a4778856b04dd0ad64f78fb3056a25940da8b5c856b0ce411685e10032431c01a8b2315022594169884b17dd031e1be82b504dd00d616b8035018e03d419643658df644321a6c58d0b02210a063c0c70fb90d062c785811c290cde04f84e103290b5609f82d506de340c35687b50d6a138c4dc815b0bb50cce26c81b8841b00ec28b41fb86b2123c0d2847308e208340fd8032863f3cb40cb43159e5a32fa012c35d00490bfe4918192831f0b2c0c7400b80161c42174c00b0d250b0600586e08563002c26842af80160f5a155c00b07690a2600582b0843b002c26141e18016078210cc00b1f4d003e005800e83e3002c1d6409580160252081c00b020506660058c12831f002c44d416f80160b020aec00b055d04d60058712823f002c87b411780160f62089c00b21e1043600590f4818f002c86440c3801634da060c00b112902de00589f88157002c063409d8016116a019c00b006501a60058ee680cf3c346c04065813a0a2202dc315029d009e1628118804b027c14440238016049408f401795fe052a005c0171012002c00b80c1066e0e041a04017802e04d4005802300b604cc19f8113004a074403340258226009400b8135004e01941ed84e100b63b74086800b02ba0e3a033c00b002e04d4011805b02660cfc0328873115a042401283b7096e121c08b868d19ce2032032c00b002e04d4011805b02660cfc03480650412159c12f405b8016044c1ab810d058a02dc011801700b602940c7819880b707c402d800b022604340ae84e10721016e2de88a6804b04d4005811306ae05ec086838302ba01a40328023002e009419f825307160ce4122813307fe02ac84584e10a6a3e4c406841d0722016c03382ff180e32ec01d8af280cf002c08680250716005c09a8023067e04cc032825307fe02ac845811306ae3e4c20e84e102ba0e4402d817b0706318c7ac8c1480b701a4033806500b6324c6298c8f17fa3224041843901a600e40ab819f1ede0a7463c40ab80ca0434012825307fe005c09a802300160cfc0998113058a02dc22e80a521e50096086800b058a0304034806700ca009410e816f05d209240618e5f1c9636ac7328e5d074614f401e82731caa1d0c3478f9720aa18e41f180ab00e1030e032810d043208740b782e90492002c15580c3018201a418f8dd11b92372c6dd853d07460ccc406862322721af2199c06500d236ec6e5810d00160b140608025027e0f9436f8f690e8609cc6e2431f82aa05ba174c06700ca390c0aa8db6843b01a4032816f00ce1e8410e85d90276364a10ec06900ca07b412f8563043a019c316421d821a030c77e4219821a002c162875d002e04d40118f86826b044c09a82191052206210cc00b067e206209ac3cb1032043400582c5002e02dc052811309be0d5c09481988227002c08682c50eba002c09a833f0226008c00b8da3094a04ba09ac113021a002c16287d50f721d743c9810f094a165c3e441138046005c09a812d022607c66d1816f821a002c162875c822707c409a837100160ce43fb816f0ece1d8c1688113106505be0f8800b06721fdc09a8371102205bc3d5915f0fcd05be10c879902de12bc3d342199dd61ccc195915f1a1e20643f041f1821a002c16287d4826b002c19f81350b5e368c3c341ef87460ee209ac00b021a0b1409a875c82770e8c37541358046005c09784af0046005c097800b113a123415581b70f59043610c806900ca098400583390276205410c806500d209740f6878d03e21fcc086845300ce206443c811505d21a9c34686910fca225c0f7889d026a0dc423a90a10a1907be2548d81111504ee005833904320194034825d03e2043440c813b0c3a12a43fb85ed0e621aac10e87e110d61dd440182d122be340c0f787a6843b12a43fb81f1103208742f68733065635342408f410b321de48ae87e6843b043422e800b03e207b40ae83570a2a16f4400901b0fdd04ee1f5881903da002c19c8453018602dc44e813506e2118418f8017004604cc0338025043a)) (q (ReplayFast.packedGroup 6 0x1cc4776822f176a2d147888bba845f044c0ff801f004e04942f487311dda081c1178733065605660ac867c845f2cfc5cb8f111731081e5d7896503fe007c01381250bd22d7439886ab0d862c8a0ffc1130cc607fc331822f004e172c2f487330d460b940f682070ace0cd2117c663022607fc0138207027a04942f487330d46198c2f3834702263cac0f38f98840f044c56e8663004e172c2f487330d462e4c860896483ff2adc829890e83f7159c104843c83cf159c09e820506ba19f488390a9040e04d6152822e822f08242b38d290269044e08984af121e2a940e08ad48227079c0898567079e045c33e81ff1405044e51281e703f6049401385e90e661a8c1ae8791022609c63318f2b02120daa089c35d0225045e1048116806b30a405f80351e9d030e2b380c282e71804138400381a6000a08bc117099605ca167c521059d0b6e23883c48557122415542af81b2263a030c1a100c109c6303857e843302fc15741fb83f641ec56e41fb803e198c0fd82db0abe13ec80d41fb803e079c2f383470262009c2b188ff1c65079e2578846834b043c4b2412b80ae2a3a08bc4cb022d007e2b1801e805f009408c82bf04f1007e18482e302560c24100813d004e07ec00f81a5005e177c848854d1b620e5415c85ef0e761a7442a401f84da08041ac85c1003d00be18482250e3a08041ac81fb034a3ef417b812b027a009c2f384b70bd2117439d869d005e0e5415c8854805f00bc13881b8805f09e4208802f0851019602b83da803f1abc63d81e700ca009400f8a8e837336c42a6406586b217040f38065023d0696100904d04720e52095c30905c60c2401385e703f612bc30f8359040234e413683cb09ba06940958219037216942d884f918f60fe41a041fb83f60c261848a2484eb09d412d434992fe06d447643418ac645a41ff42d9840a0b1413141df89b643cc07b8cbe804f15542ab8349004e005c56e402786de009c0ef8b7b144a0b64540402786de0d6c0138b5d06822fba1adc37d06de15544f78965036a0d6c5ae437d9f660dbe2ab855506930d247f58e9f040a286a1a4c34917010b6e5128b7b05b3172c83581091015084e1008a2483ff075c80d810903da3b8c2d9853082e704a40b98ee3042607fa013cb7b144a080401340c38b6a0b6416d80c3215d0a061408c9486b72894171c33f06a6170410082c518f6079c14141df8cc60b8c25781de85c70dbc2ab82e307160df41ad8b8087170df483d836e86fb0dbc2528bd90b1a16041be436f8cc6077e2ab838b06de3fac0ef436f8aae0dbc5c0438b972e40cc4fa436f96f604f450d435b879e155426e842d07fe195462a42f39fd62892171c35b06de3fac17982e286df0bcc50d435b944a0bce1ad838b05e50d6e1ad82f306de0e2e33e84231afd0dbe1b784a508a616045ec837d97de210c5d7436f86de29ec4c681b711f50dbe00b837d1aa6075a179c2f3095e0dbc32a837197b22d740dd89ee86df0dc4179c2f306dd0df655a8a3b2066267a1bcc5c90b962afa179c65505e50dc65bd83cf0cf90dbe5bd83eb0cf90d6e22e8b7a85e7179c41641fb827a2dea089c4df025207ec1e883c10402044a165cc170595081e7e7864d050507de00e81f52275077e0ef8b92824b171c1b74023824a081c0fb8022824b0d6c58582f9024a047a011c35b0046047c1794135826a14bc2da90ac86df17242e58ac0820f0f5408341ff83fe01a21b5c80b16f50da62e582d10f2d0c4e131831304b9041e26f85550f7e14d40908106866b10f450d4017866a155c5c08557002e0d2632a8a2a866b20f400b4329858a070a171c557145500d629085230069041e2aa83c90b7a006429685b30b5a169c08342cf878e14b207ccf2301f1029600d80a4859712145df41bd9f420c9a0d7c349014a32fa0c8c3eb091d0586621874682b30edc78941439abe0ffa01ac12b0069048e73081551b99041e160848e819b11bc1c540c7889e0aa40554017802e12a40834035824600ca017d0df0a99005e2ab801717d6155c00b802f13da041c2ab8bad12c63cdc399832b1a1e064200bc5e1020e00640638017176608b419c90c70b8a2c3401a894914e206bc2578b88802f031c0178107067208b42f080190aaa431c01a8017019a050c0ac8a77148a05841654159837a0d7c167815916290b3e2e482d3225a1d944a941bd867208b42e485e10c9e0ca409c82cf225a254c48c84ef02c241d20a1c5c9150a25a48978b26819b17844f989dd09de0ad431b856b0199005e00c83390bc208b486380350b9212bc6a981bd05c6005c1af814311f6299468786f50b021ef20a1c5970a362c1200bc5fb067208b42f0864f0652050c2d1801685c727344c688d9035e26c20deca85172a25a40d78b26818f06f4083802f018e12bc53881df17110b2e2c08702856b13bc2358329065a0d7c09c857083bf11f41718d530b2d06f60178107018e06f42578b3d127606d44e641bd88fa354c7a540c7866a031c1be4191895e2e42017c02f020e155c5f5819106ae187419c839f058a288a0c8c55716b60b2c590402f820e00640ef802e82b313bc7a4402f820e00bc0ac84af16790566083802f02b212bc1658b0482b3041c0178b9516fe0f2c22e8629145100be08380190322077c017815914a23f0c5a14159805e08b42f082b50596) (ReplayFast.packedGroup 6 0x28920b6c33901ff1374060824707ad02662df80770132089c0c8839481330fcc0054009867200242f0822d0692158c1b582c504be085400d809922190026823833b096e0cec19c800904c2155412c81ed02da16fc0c881a702123e840f3835701fe0bd46ac8f8f144903fe17d850101fe3aac37185eb0aa2147a0f3cfa105f604dc17a8501073e3aaa0d3c0c1228506462d4836480130cec25b816d106a0c8418d822706760ce41c185bf001206440bd8357024e0484019848d0762079c13183ff00aa44547c784c7030a0da40d3801704120ee20f3d04d046e409a0c8c00902da0c8418d81fe81ff1404188915712cd03063028cde801305b419c85bf106a0c8418d833b1aa2079c1ab84df0326447c8a181911dc6098c07f80c112ce140400b800883cf0ce46a883830792079c49743c99f020f221b4c5750a020c441b441ff8b7e07fa0b6c33902d90f5e17c8b7c87a709640a5802d003608521e8ce91087e3a5a1dccdcf1d76455c1dc41ff88ee07fa1e4c5011aa225646e78e790d2a38c21e3c5831ea10f162fd84d5200507de30e8355058a191c1cb827103ee443a1e1cbdb13e206dc4b343c1867628b21dcc03d00d90ed652881c111f50eb67ae8fa103250ea62b68bee873f0b2c4f98bdd036e25a2061c5e101850e2e1e5862921ce114c1c5431d893a0c721bec22d00420df465e88e104bd088e11182da872b0fcc2474391858a289a1c0c1c305860e040c74145824e05121b2c5b30b6e0d921bec2df01ea0df20b0c1610fbd0e2e2008c1e85eb134c17a43498ac6140a17ac46f06910b5e16b8b0f05e90e0627e809d22390df6116904280ab015410a40c38186410a1b7c3550506443c0b641f5844e07d412d436b805a0b74113910c86b7429c83b433f8d461ad419f43598c3e3bda101c1f504060e0415841a7834e0d6c71d41a78346069c731434b8b4a3f621a1c0f521710cfe0bc86891cdd06be82b8f9f0325029605281ae862b0c5453d4201802e080218ac95b13ca345c56942f984da2dea033c11500cd05ce306817285e3017c35b42ab82420aaa10fc17b043d0b964b2905317250b8e8ad83b085030d5c2fb426d84da0084140408d8b66023477142a5815606bc04e911d09fa0292140cb6b0cc6414c49940a59e5a02940ef41af89b60d5c0d741df89b6077c18a4225858a0fd20fec09703290146028828083f707ec56285d315c907ee2ea85d7176d044e08981fc818703d488640218186008411282e4818707ec0618bec842719cc68741fb83f6084a136c3cf1985084e5bd80c30e4e2e120a2c3d10215030e0618145044a007a0a2c2a514490286804804f028a028421280bb0695082619f89588403155c56d41b987962082010c0c3003e00841a181b90412159c21e8b848373030c0108343003e2fb209ad04d037104ae1f9811680430084393812a8043030c010835906dd04ae0108359144900be1bd836a804703141bf4021804200bc011912b09c204d2017c12b004200c401781fb144900be100802e825704ac061801f170904d613687c682571c9c5bd411784c604d412f4021842612d417c82f104021abc08b812b05c6013c0ec892f042612d417886af05f208041718077018612a442d837b0042084c25a82f10186045c3f642f181860dba109c21305e20be409580c30b6a42d41b842f9818612cc17c820106df007c51642f98b820bc42d882f9091612cc25780c307dd0dae3ed82671d6d0da61338ed486c340fc5e5435b835639e204cc5b50b56026219dc56906750d4e1f983f104c10d2688584c8868325b44a58c8712790cfe6e881551cc9030e06182138412084a061c341067e0d4c06183490eee096a188cba106221fec2728bbc86930ff41a440c3867e1f5c69280c314490d2619f87d70fba349406183530682098c12c85630c9a409a1a0c33f0fae34940619046853f0a7c14b8ea6866b3dd4888430989ba10aa17bc2f70a7614f476342f79d2214e474d42e58e4e2892171ca8f05f109c630e8528845f2f940db89fa842325345d4820f836e2762103c467143507fe24485b8825704ac17c41fd9e9e02fc1ea84dd22324024028800b03fa028405d80e321b63c6a0f3c3cb0215066630a858521a505667a783d503fa0844005411f88d6411208bc20f1a520d646c782f107860f4c08f411387aa042a046c1270242066201ac15f07fa350a00fc01f154a243c01a81b5134100d600f803515ba045c5044035803e28242f3834703ce2b7400fc03502b20d2401a80270b9617a439d869d0e623bb439986b5022602340ff801f04023f5411741ff8226056401385cb0bd21ccc35186631e5612947cc4159806a009c2e585e90e623bb40ff8159003e28441b08a2b1f8a28ba0acc1ff004e172c2f487330d46044c33184a502b107fe0ff8117040d08be5948f111659081e0ff801f006a009c2e585e90e623bb45f38f1117dd07fe2f3834703ce009c2e585e90e661a8c1384035942e249c01385cb0bd21ccc35181ff137e345c331832b16ba00d459f81110a32121a01ac201006a2cda0ffca1703fe045c5ae41ff8226249c01385cb0bd21ccc351866316ba3cac1b48b37021211b459f415991da430450e4113822607fc5618eeb0e660cac1038a0902b22ada103cadd03ff08bc0ff8207054b07ec50d422f83fe009c00f81250bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x37fc03e80c90c72051c358819b1ce1023e0478e8f01d23a2c0738dbb00ba038c6ff8443034232b48008bc682e736ec55585d902ae38847d0849102e63a420a3c63b1fd218e40748e8b052a039c6dd805d01c637fc01b807d0192051c358819d1c9603f44d68090828f1104748408f9d2211040748e8b052a039c6dd805d01c637fc01b807d0192023c0a38cad200241a41b685d903b73e8471041478342066c0ce8e971ce224ac725408f811e06840ce8e97093e392a047ce91088203a4745829501ce36ec02e80e31bfe00dc03e80c9016a336c66e8cad1f121ac48008fe90d2e41a41b685d903a6023c710849d0942051c741848d03ba07c41768bc483a736ec2ec815707f638820e8c939037623420e7cc6d18d6183a0e6c5751dad065e0cb826506a1057e19f8746817b16b42fd8601027a081479c85750a66073405980bd05160954129815e839b08947b641cb9fe2072c20d867c83970f34873411986c6027c08c86c70d461ad40bc8fef1cdd046680f82b9066e04640ad88448387034c4c841bd89d60d341e341a789d61c043ef41918042198a00ec48d1789004e00e8d2c800b11042a08cf11aea004c002912107c503ce33c8f950cf63ea407986db02d612440bbc4b90a0105ce52383e71d7e15047474069824e01a20b6c1ed042d04de0f28178821b174418390e91e6103fe351832b05ce166482c40eb81de3d8206cc063010610e47e840cf85223c92047c0d9011e06d415e40c385ae2f1202ac05505962eca060c1db00420852052c4650b9a13ac3ef8161219e1d1c3a4832b0d763d0424b804702ca0f7432e409d89d611943ef90cf0e8e0cac1824099819e0c0203cc4310da901de32d8f8d092a10fc3b98f6a80ab0b2c1b0405190fa251a022c61906650026224857c800f0ce400380090ace011430e84af00aa0f0400b805100ee091c0e18131021901de329826c80a30ce474c85bd05f6098412f8dd104f63a8c32f8f970c721da47018a691dea014202ac339065219540fb4045808a159c19c82fb08fa0f3c83d867d0aea01dc03c801700aa3a6475e8ed71d46197c343866b0132091c756858b07f23b3a04ccdd1007a0ef203bc27704e900260038339044e08b4004823b048608d403b865304da026402281c303ee0f0204cc65304da17cc19c84af079e01a4060800b05120da407b83b28013001c2f985bd067200242b382d9013204c40b984b70c3a0e04138845f0149026619c856705b211f41e78079002e01546e88ebd046200f475680d500e218ec33583bc80f317cc516405584da0f5429a40098456001c2f983390ace0b6400483c1002e38cc25b861d0f461c9435f82a4808b17cc25b4009800e0ce42b382d9044e0f3c02280090416002c302860d040d01161e784af021608b42f9833906d100267a7826c800f0ce4004861d01320154003813102e60e0426d83ad03be42dc16f834b0659001e19c805501320024284833b07060bec061807901d60ddc04e80ab01fe0b1412382550712001c1c084db223a0eb40c983f3016e112c7968ff304de03b40228267002e152c7678e6501b605440e540459d3638d476b8e871d963afc75282f7008a0e940e9400781d6002419c809900aa030c1bb809d01fe0b1419d8acd000e005c086c7a30a95001e12a82b900f202ac217809d00d60bec1c98c5f1c423e747178e33000e06440e780d1021a14dc2f08b5919ca38b471280b713c6073451884f31c6104367108e2d0a7a2fa207fc3390676070c07f80171aa6152a07fc33907060bec1c98e211c4e38bc14880dd057a1a6c8028f250b26387c1278e3281d7030c19c80550132002430e838303a20e5c07587a3064e248c09b9083005a052a075c0770c3a0ce41cb8327029600b410a83fd04b5030e19c80550132002419d80c306be0ddc04e80ff071203ac1c084db223a0eb42718d5112ce005c315896881d7002404c8055018603fc0c7842f07120b141bb809d0672142419d80eb002e1e8c6ce8e2f1c6609242a38e1e81d710bc1c98c5f1c4236747178191021a03ac4b3410d98be248c191814b0de6385c5ac8e1f00fe066c712803b052e29ca07fc009013201540618377013a0ce428481c31aa6367471783531c5638b401e80fe81870ce430e838303a20c9c1cb8923018604343d1813785f638847148e1702ee3892086c61d06720e5c841802d05ba0cba061c61d06720e5c1e9832680ab026400485090672089c11680c302623fd40b9817b06520e040e184db03a2015423d823b075a0c6c19081df216e3c8c2dc8cc51822083464240c384560ce4061823b0486070c04e8d531c4e38bc2c98e32818708ac061809d067220d4284833b07060bec09b8017021a08f47198dd11cca3b3c6a880ef01ae072a086c5090386354c7198d9d021a38ba09bc8351aa2259a086c2371c3e38b401d80ff88661cf2061c61d06720e5c5124099895e002619d84b7001201dc19d8339026e431c116810d018603fc04c41378b7e002419d833902da026409b823b1f420e3c19341378672002419d807902da026409b8121034e0ff412d81bd1f42451c1bb80ab070628940fa82b107f2443c2ba82ab0896103c7968369002e3a647698ead1cca384c767829f05e104de19c8009067605b41fe8099026e0bd428083c3002e0e7c76941a786720024113823506de) (ReplayFast.packedGroup 6 0x19ea02bc41f00ae115a036c17b013236ec03680c11d2901b60368e71030e032e00180c999b6337428a406d813236ec001850900c201b4283409982fe026406880cb03b63a5204cc17b000614240648e4b01ce0fe474a8e9108660262073c17b0a1201846dd806d09fd0326001817b0a12018407a905f1d2e010c6dd81a101cd01b633d90011555010e257804c8007018400180c91d1e041c036817b025e10746ff804302c706340ed412f80060794083c0c91d1e041c749816301ea01346dd8173025e013c7028dfe82e70324747810702c601346dd803d00c205ec0b98dff031b2aac0658ae282e7058c07a8107004242da0b1ce4b1d260324747800300c20fe46dd8e91087206b40018e910922125488a8e9681e71ac4071c28d015503261f580028183036c0308ae880eb036c030835a809b03d402680c080bb36ec030871e80073a5408380610002036c0018e8f00ba36ec02683fd1d223a6401083a3003204c447080e302f603d473886fd1c9601d474b80f3038a0e0c0b18491096e032405b8e8d196e02ba0b1c3850edd003606d806109fe003433f407581b6142c03b867709fd0176036806100063a3c843863f0cda01ac06d810702f61b446ff818b030a0634738807f0336071c2858e9700ea017425b400380da000c0b18e4a80073a441f98dbb01b601840018491092a3a5c2678501097206740bd810700c219c43368ced0f3a39c41c180f71e7a2f1487580af1d1901b608380c280bb036c0308cdb19ba36ec02e803d210e01b431c863f070619b40e384550d620a3415d8e8b152e15dc12f410783be3a5423e8061091a122c74784b303ce07746dd83fd1d223a64083817303d206ca0b9c3a30db219ac7d28e83048e05ca0f4c55712cd041e083867d20cd0776030803d03ba421a0f3c48d1d1e077c74a847d00c23a441d181e91b7600f40f3908683d30184259893507fa009c74c41e79cda18ea0f2c001088a11820efc47d07f212346dd8e8f01a600f4030806f03bb3a4431d866b03dd076e1fc8dba83a73a443b883e71d260c6417b417f87e63a3a0b1c021026703d400e406180c236ec1fc8e9507fa163474c40e381ee04b4099817b030a11f42a48dfe8193161c74d402981923a4403183f91d2a10cc06d83fd1d3200840808029005a0fcc7478e711c4203c40be8cdd1d2e142c04c8dff01c63a340a78323000e058c0b9c5931d15058e000802107e63884123816316f23e443298d5282c70ff47718b13050a181426d85f9096d038e2c986591d163a2415180df84fa09ca064c3f31d1e417c74b83f91d2a3a441e8814b0a16036c2488eff0edd030e010813080c301ac03083d11d22055c71085d901ea034c0a5849100420074747803d179a291a060c021026502ee02e81a1086a0c0405ad00120f102667f187fc811f0fcc6dd4075816a3a4202bc4311d2500060478e950002039474583fd0b263a62000c0751d2200046ff8dbb006e023c74a84330192015c05a86490dce1bc422b8509211212e4064862f0122100c04c40b58922127c0018e4a80eb000406f806100ea3a3c0708e8b011e3a542c983f11d3101d60708e8b01be36ec0478e951d2210cc06480bb01722e8c29b858b0af23a6a030c1dd1b750006000808f1d2a142c74b40019d2e3a440008dff00fa018c0478e95086a032403a80610e5101d603a808f1d2a10d405a8dbb01ca3a2c1478e8901821bbc7f480930d663a0a060c08f1d2a032422b40b5811e3a5421a80c902c6015e035808f1d2a02d466d8cdd1f92400455585d902ae074c71080f51f4212442f1849d0ede075474783a100ae123416080c280eb3a6c03a8e8b01ca018c06080751d1603946dd808f1d2a10d4064856f01c6058e378845681c73f24800875b0fd22aac2488e4b02ae076a060c1a11d3601f40478e95086a03240308fd10b0e18e47e48e9907e205ca03ac08f0b163a52000ce911d2e023c74a80e11d16000403a858b1d3501d606f8dbb011e3a5474b80c100ea3a3a060c435007a1cf203ace930342038474580df1b76023c74a80bb01720304744828f20de01d2060c0531d26038406f8dbb011e3a54071816304fe14ac06041639b76244474140e3811e3a5405d80b90c723e3483786608003023c74a843501920004321800d8d0a115a000c08f1d2a10d4064845701be36ec031808f1d2a10d406486f10dda3f240718061000218f400685d91ce20f84248892281c7038474580bb052a0a3c74d8e8901c6104c0188db081c7037c6dd808f1d2a107c07140e793762aaa071c0871d1d000602e86f10dda4004030800100dd026671081631d25023e07180e71bfe36ec04c808f1555058e0bd817f1ce203dc7be408f81c637fc0b1808f1c41058e31d8fe90c5d051e0d0819d1d2e392c24f8942811f3a4431c865b0132023c74d814708720f4474985111286124424f8e4b0db63e8c73841478c723e340a3849112863a5c03b8fa11c95051e1f08a470ee20e847478e9308361a9204cc0e71b7601740718dff006e01f40748e8b016a336c66e85d902ae074c7108fa101ea124424f8e9107a23a5c0d081630c7240047c682af0132291c1f08e8d1d123a3c1d0831d03d2015c019408f81ce36ec0718dff006e03240478e97028e01bc0eec5d902ae127c0ed41479d2211040748e8b052a039c6dd805d01c6)) (q (ReplayFast.packedGroup 6 0x1f43ca875f01321f3a06bcf830ae502661098c0a80f7026403d88bd0042036407180e701e212cc25680d681e31c2c34c8fcb0966208a073c4b30fc5038e331808300fe301438586990e121be484a8fcb0ed9036606c84ad10fd036e6128fca81b31dfc3f580d9096621ba06cccfd1055035e03f8083180a3b84436409980f6228444884ad110611ac03f808300421304331870b0d323f2c58e407b917a008403d87c1078a207a03dc61b0b7601ec140866300fe01f47e586b90cea302c06b407b80f6227c04c88771f961a643a684a71182204c40d88888133186c2dd809880f717ec03d80d910ed026614080990f350366253800681af1e941e2879481a3008451f40cf98d231742c58c6e817f02fc33140cb82de416c14540c9943a414c47640c798be318430740c1836e06c45c740479212011c4cc8115130102962b680a4817f05e458e40b5804e042405580210036043c05a89f08173155c100813f175902d6513880b16f902ae0f489628153074449040a3a06a2c7204cc1b7009d023e010834681170d740fe4089834633b202ec0bf00b901e609281fa80eb00ec10d80ce80df005c2f7406d840a19541364061858a191c10287f080bb13740ac40578ace0862029d0b32145013e4b289330caa23b2025c46f0992042c8308ffa808f04440878a368087172401386172026114c2008f1a807f013c07b8185025900a61728190804b13841ae809f032e009200dd1551505003e06a826b00760eba006c0b90552448a000ce91001a0004747400d801e3a4c1d3801b00863a5428580db0876018400684571b761bc40148fc903a90006021803f1bfe006c74a850b01b60684030800107e6017433d86f10096071a021c01b0342003c74980031c4201841f58e8f008e010c1fc8dbb1d22034c037900101b1010e02981da8053124400d84e30006010c24a802880a702a40018e2107d63a3c023800f1d26006c21d806100de18e47488ba300ee392c1fb80531d323a2c00c809505ed014e0008293051e0a547468e891d360224228404b82f6015c5fc401b80363a5a01fc00300a6388200dc01b001e3a4c74883a70872018c0018e2100c200041f583f307e23a546dd8e9901b600e4037801900ba18e47c683e305ee02dc746819f12e60ba4744401b801e3a4c748843900c6020c03080011d1e006c22383f907ee36ec74c80d31746419400c82f70c72051c079401b9d1e003c7498e91074e10e40308e9500360ff46dd90870c721aa4202401b9d2a3a6400c80010b26161c74580c71d35003e00d8dff000638840c0803f001e3a3c023806102c5006e74880031c4201b4738819b00fe012c00d841d1d2a003c747808b0002038c21983a300c6036c02386b10d9e0eea036c06d0096006c20e8e950866036c210808b00c2000466d8cdd01560a3403a81890c1e144c14c8491093e392c0ce86dc80eb012c000808b00da02ac14684c50036107474a843301b601843a58e4b033a189c36e406d8036107474a800f1d1e10cc06d80031c42018474b80790342142c0e3845702fa1bc47388fc900861dba025c01b083a3a5421980db00063884030844b08163a5c03c81a10a16071c22b817b02fa1bb473880771fce392a00dc00f1d1e000c7108061000201b474a80db009610bc225844d1d223a5c03c8e9b0342142c0e3817b02fa2de40518e711b76006c8438ba302ea18e425c870d0ada13da025c06d1d2a003c74780031c4201d40258491093e3a447258433148e3c24164404b9d2201d4001808f1b762de402580990a1e0a1426290b08133023c6dd804b16f201d40018299050a135c20a408f80da3a54219800f1d1e0e8c031807509c6036c0018e21008e10040309087174618e47c681670ede174c0478509053239c403f80f1033605f408d816b02d2188476f846b05a61474396408f80c201b474a843300c601d404580031c420004055828d011e39c42628414811f01fc0cd817d038501d60368e9501b6018474b84350342142c03c81c702f62de46dd807508ad01e6748867700f201840078e8f0cf640048438dbb1f923a5c001876f008601dc014c0291c9501e6248800f1d1e3e343b78e90801f000c710800f1bfe0fac029c181007d003e1d580031c4201840008079083e014c051817b07e636ec01c83eb1d2a035c037863b1ee2003c1ed847d023a03bc0788e4b124639c2007c3f10002107c6679107001e023c0298001083e028c22590d9082d023e20f907e807f023c6dd80031c4200fc030818c811f0fcc74a8e8f0006388401f8e910ffa192436983a3077501e67488053083e00045fc8ccf075612440018e2100c20fcc1f583f1094a36ec74a8e9907b600e406b8433220e01bc007863901da3e3403c81d31c96127c86c407980c232bc783808b0006388400090991ed63a3474b81e1016e0a9c74d858b1d1501b60ed84450006388400080d300da18fc336807902f606046ff8d57014501e6222800108c201842848511038e068474b406d80060db47104043892212544918e4a801b421c85380788007000c25780c300061424030817b00da37fc0c28e710336023c74780991d2a036c0e3867b2002421c6dd80431d22392c219800c813301b46ff818b0195023e0368dff0316000c064808f00da37fc0c28e710336000c284806102f63a5406d81c7016a) (ReplayFast.packedGroup 6 0x16fc2e08139007a306c5fd82330262153c0358c06810315542de85bb010202d201ec1390aaa16f42d0859d0b7600f404c8c65213a02d204ccd5b0aaa07b42d0859d0b7616fc2e082330262153c670806b802a01dc29e8bf0807b15540f685bd0b76170401e8737010208cc05a801b00ee01aa045cc670a7a316203bc5c10b7a16ec00d80b514f2403a035c383000616ec5f8805b1a3214f466b405b8b7a16ec06a8bc70c821a7c15e8293051e04dc592403d8b76005c0aa896e802b005c00c85550c1216f42d0859d0b4616ec2df8233080e020c2a7833101ee022c5f887810892040a002c02d00061824305860300b601ac6938d631ade00f41d18077039e001464e8233002a18ec1b940158006349c06a8d6f0b4216742a78cef1156364404c8d070e7e005417d80ed0291026622482b680ef000c69380d50b7a16fc2e08233010604c4677840702f60dcc076863b002a3fa4683809104fe313a002cd6f010200141198cee800b054c0018d2701aa440c31c80771b16196c0778005165636445068d54810316842ce909c80d70934016405b805a0934613402d800600b41fb8260805b08dc0018d0d0b1e3502006c03d00763322004c02912dd000e006800304a6095460840038b76000c4b785bf0b7a00a2001c06b001a000c1298008801b000c2de85bf0b82020411c824504a20384006802d0262354c62b8c5917f600ec069815500e205cc31c805b1f2e318c14e863518cd00b6040825101c2003411c8003005a026449180de813302041288239005a038400680031ce6026406fcbfd180e16f42d0859d0b76306c2a7853d01722fc2016c08101c2000c304860b02aa055c01681931246314a016c08101c20554069817b048a08e400185bb0b7e17047fa809918ee12dc01d8b1b0a1218ec31f8fe90cda00b407b8185003a30c40ec8c8d0ffa381464b9029192500b663c80d302f618242ce85a30c1616ec2df85c121720654639802d033607241c1808f05f60cc439f82a701be31f204cc6090c1616fc2e089230685003600186090c16180c2df85c1184e00340ab8c9d039e248c04c40e184a2170400186090b7a182c30185bf01ca05ac61380e102f604c46a981ce81c30384284803b0a2e2e7c64e819b124632d2072c5bb12de16f400b8737058a23aa04cc0f5013102062dd8d410006020407480090476000407f80e517e103fe0018d41010203a42de8017029e0562074c5bd0b7602aa040c5bb1a82000c0748009010103a62d0859d0476153a004c6090c16180c608800902ae3e8406340e58a7a34d2070c5bb0b7e12da04ac6090c16180c2e08c2702ae05540e781331939010682a80fe80130024642400d82aa09446134003812a003411c823d00060b0c0208c110462331401d85370922168469a9023061a406469d40958006168409640418006168411d825521250036001856302de205c00185370922168404a800d059a03940709093047208c469d8c111882331469a8041061900362d0859d018a003204ac8170b4216740748095220a0b320b7c16f02ea0afc1bf417582ea05bc39b417582de34bc2dd801f0fb505ce2de85bf0b82354c629416f8f6e000a0a1c5750285000e001825504a609242488cc5182200ec1fb83f11a6a34ec1108d32800716f42dd816f072205bc00185bb0aea05ca0a1c2671a89000e2dd84a902de05d40bc80030d9100260aa8c10800716f42dd85c10b7e182c05a86030c12031c7fa82bf058e05bc5f88d350a7a14e40018d4503e608ec0048429028505e62dd816f17e208e42ba878082eb16f42dd816f144d05ce1338d9082df009c2ba8d910b7a2f9c2de83a882d733441228d4082d3135c04f840d077e10aa0b3c2ad0b0a26ca0afc36302be438a08cc35d0231058e819866282b302e46424147804227fa08fc6ff0d560b4408f813f061614fc24d40c98192198a097c3790bda1ccc80b8a00825b158c849412586f2198c8129010814f0d5c05383990ec2063a08ecb231cde28ec3458a708147028c33140bd89b202f467f4045808a0c3a058c0450161046e0229068822301143c44107808a332a082c045194903fe022865681fb157482040fb80461412023c0470c2103ce4f09033171903c601385eb0e661a8c81a8b1881cf281c4bd85cb05a244b402740d983622b22023c21f008e03044ea81b111a9030649b8ab3139203045c340d7822a03fa050c6030c160e6c39b4099a17204c2041c40705de245a040c02712dd01fe07e8d19020901f60138bec80f7186c641404b87aa14d42968219059e012c050404580f601142f78027008901ee01086630e661ad47e58838808b01ec03e80450f8901f6022807d00421eea03ec07d008a01fc0dd87d080ff011445e8083096212ac04c87ca80fb020c3d840459182020c02287b1037601ec42c404580f622f404180d700fe01f404087b11072216444f834f0d7219d443380450cc6302c2588876810722f403d808301b1038e08a8b8e81b3038c06c87c481c703643e880d903821d7a06dc4ad0a09036643381cb1151020e06d835d01f6020c03e80810bf615cc0718c3b01b2311a071c573205a17ec04f80e3221e09e405980c50829038e2b98fb70106020463f8d010d9a060c68240db804212c43e587bb0ebe045406d87c080f701ec25a88bc81b33fe47a6409980fe))) (q (q (ReplayFast.packedGroup 6 0xf2c894802d002e001c03787330d6a1a8c02084dd2252008433180bf01462c7408481ed0216123c16d80250b5216cc2db90090136002c11381eb1eca006c198400780420ce401a8006808312bc2598041000a17ec30f8b17144901062528a250716013c0e08b42807b158c81e403b862234fa01bcb17013e0054322402d879600b433e84b317d900b62598a2c80373e840a58473091d00561fc81b8801f0084064400d9e6e1f4a004c5dd0bf100165e48a1f000a072c5b9400592ae27840da8b4b143e00340108005017a295c0048bd1001a02f417c81ed17a617140784005800a00245e88bd3002e008453b8b1513ba06947a1400d978600245e88191000a005c5e9801b0e0e07b417c8f43021200540078f4f0019006e00a800917a22f4c0de8b08802b0644252800f801203cc5e84009867600160028bd100120084007898902c62982007c0f30013003c0048027002a017408481911e022b3a00ac2f903da008452b8fed1559003e073814680130024565400d837a2e72004c027004229dc4ee8f01021e254a002c021096612d42568bd3008e06440608009000a1194240832b0e321bd477684eb20161f7a004c4b5095a2e6c4ea81b7128900164f38951036e0362001c00d001e0014004824b000500260048005209e18242de860b0c0616ec2df8d41016a01340634003800a0fcc0048003002a3642001c009000a413c1fc80030b7a16ec2df80b5009a033a00ac0051ade358c668823f027633ba007c009000a16f42dd800d209e0fe400784a9002a02ac00d802d000616f42dd8c811a3202e429c8bf0805b162400d40158012000c6c88d270b16360a007c00d000a0fe41f985bb0b7e12dc248800f002a006e0048005000634ac6c38c9f1a8a35cc06e8433033a08fc71b8cf2802b001400185891a1a08fc125802c801f00240018d91193a349c6c18d6f1ac60a5421b805f01ba1dbc0ce804080130014004823f04ae16842ce8714801b0ff40024009800a00241fe8d408013000c68680090b2634ea004c3f9000b00542de85bb0b7e00140ab8008800b006c0018005002a453c007800d0b7616fc2e08037049a00ec6748c69197a03d464b86c105fa0c0c0aa896f1066198a01dc6090b7a182c30185bf0b82164c2c581cf19de36440988cbd0106434483680f504fe025c64e8d071e52055405d8d55016e362a01bc01b000a0054007800d0b22000c304860b0b7616fc2e08ce918d23334098803b00ea05ec17d808f01420e0c0d78af3192d006e002800f0b2234ea00ac00f000a1644610400f800a000c68f8c0d229e003c31d8fe90c72003466b80150036042401b817b007a330412e803b000616fc2e083f11a2a34643fe83a3187a041c07690b6807b16ec4b785c10cc6000c68685bd0b4207b41268d270156005c096871d201d00de00d85bf0b8204c200dc003000a347c606800d19ae453c0018c5d002a16f42df85c11aa6000c62e800f0c7e19b431c865b2002006c64082c902f616fc2dd8491096e142427f401b8006343400d8e72802b003c31d8fe9000600540ab8c5c8037000c2d0859f1f3e01fc4958d11086604146914015800616fc2e0813102f6005461e8037012100562df85c1000642dc07a8076801f000c2de85bf0b82021c68a8b1b0ed201c46608c3d0072317468680831fea04c404f8064801b000c002800d229e003c00d803d1b06016400a8b1b0c821a7c1198d1f0c16016c141864d06260dd46a74059800a006c69d403d848234ea00dc03d0482006c001800d001e16f42dd80590c9a0c4c18b806b0156164c001807782aa3202035c003000a453c6938cd11aaa327401d82930352162c6c88fb51afa10c40884059807a0904001800f0c16006c141805900b716f42dd8027144d01660018d270b1615d46c8403d80061644686401b801e08cc11b8d41004e16ec0a1400d807a309c001800d1819003e00d805b0ac6000c002800f00d6006c29b860b1b0635bc1ff8d41046601da007c00500fa08a4035801b0b7a17042b183ff00b23344328800f1a0d01f600d805a80ef0a2c668878300760dcc6be82690cc101ae00d80030ac6349a00dc003003600142c68d1e803714dc0068593000a15546b483ff0006453c00a803b16362fcc31d8d771fd21e0c0498c48802b33341198d3a801b00142c98c20800b00142dd85bd00f90016002800300360fac1fb800d1ac6309c6938d6f06e618e47c6801509223ee45238537087e11046c58a0d1b2100561fb8c27000a0fac00680031a4e0dcc31c8f8d003616ec2df80150a2212da00ac3f71ade0fac6b183a31b1610fc1f183e10a6e125464e8015089225d200ac8350029016e613803d84823042016c0031a2a3464660813b19ad006e00183f71a4e309c00280d50036003403886410d3e000c69383751aa900360068c190092300a00dc3ed000a33446aa8d6f184e00ec0018d27052618242de860b0c0616fc0cf801b087235f43c183ab0836313c03280ad039d006e61380031a4e035404a811a800b0fac00240158f021e12002c0050aaa00b42d0859d213a00b400280810b7616fc2e082330036005c5f8808b080e04c407a8014803700b42dd80050b7a08cc2e0801b007a02040f680030b7e1cdc03b838317e2022c20380f517fa320402d8c8c807b00b400280810aaa07b42d0859d0b76) (ReplayFast.packedGroup 6 0x125429b8c4d1d99007e0078001003d0056006800f002212d425680030002008400a801f804600aa00ac00d0966458c47080c30c0a005400f8007003b112c0124011801a004425a84ad000612cc7668013000e00a417d8dcd0002052c730801d1c5e00e40758f7500e500760068569004200741ff4011801a00cc2b484b5095a3cec01482fb09663734767800101a641dc31c8f8d0cb6010c1be8fa1189a39847688ec1033a05040088ca6808700348b186070c0a0bec2568e2f05fe05947304033801a003c25a84ad0ad212cc01080010cc63b3c0988e2f00a202a443488d70b02069a014c00d001e12d42568001005203ec015c0af1d6500a6006856907fe3b0425a84ad000612cc6e6800100423b340098007003a05347178e61007206ac24a833500e5004e006800f0042000433184b5095a04c47178051015221a427588d680070004019802a800300342b48021000237341ff8157024604cc7174001801a00840218e61005238bc0188569096a0fcc2598ecf01863ae44708ec102f60e8c07680f71cee01140098235000214f40014013801a39dc1d1817b0ad23b3c25a825b000614dc29c8ed1056615f4626844d0026001a001c0030e461c847ca8f8d01120e740154045801a0e8c2b48ecf048e08ec7428001009214f408387210005010e00684ad001a003c01080431c5e04e44918e77033600d42b484b507e63b3c0208eb91d8207040df8b3f168a045452a8f85034e0a840224043801a03d425988e0807f12d4006403b8956003201bc33d0019003e0068345001a00fc0078fc10b4e011c021803b18a200da021c047001e010c474404780f60032021c00d095a010c4a4800d095a0184473404392e200347e085a7095a011c01f8021006a186c02183e9068224c41af8c51072e23aa021c00d00863f042d38035007e00842b690a502c21d1c1db832b2102354c7a04043806a014c49680431275014e0068035007e01ec4bc8035001e06dc5c740278ada009a026c569001900fe0068569007d012e2b2800c807f003401f835700f631d42708a1a80870f3402140479a620032021c00d21361594815404181c6198a01fc00d0b4a34f201dca21036e25f201bca19036e25da01ac4b3001900ce01790ed12c100be277802e806312b4006402f89d2251a016c561001900ae0bb8ecc804f173c6458f408027009c764400f896a004c25a800e8053054473040279d9a12ec73b400589920012012c4cd0009007e23c80048037135c002401789c2046200ac1710009000e0018558801f000c00780bd17d9004e0018a2c801b000c0068a2d0caa2e12007c003170900360018bec800f43640024003800e0034001806d1435001e003800d801e01b4014400b8bb60012003cb7b000712cc00384a50016001400184af001a00840098feb004e01e42f487330d46044c08480bf0086198c0eb8edb1519004e00384a5095e00341bc80030016008400283cb09ba01542f687330d461bdc00d400d804200347f58bf1094a001c03c800b000a000c257896f0cc6004c4f48ad71752345c235811f0d41004e00684a500160014001896f0cc6001c26e820f09ca004c20086cb08a60fdc00b850d0f7e07b417587188027014c0db89a2801b12bc4b78013000712bc02b84dd0796000c247847308c6001c252800b000a140402a801506ae0c7c04f8a27001a1ccc37b9097097d000e0058007094a140402b8055002a000c09481090796001c252801f025e0f2c0018a27003f00c401584dd013e080c7eb401586f600b2001c3cb0016005426e912903720fdc1928129024e048418483f90066129451280550006002c2528501000e191401b82e30c3e17941628135050d00560938121010a00cc0948069000e0b8408483cb0016129400f802506f602342928f1f071a00541b4401f8006002c252809f0316021400383cb003e17f401785b9011a2892017c129013e042400384a50bca3fac00a8feb144d00b604787ed1d69007e23380b30a021024053808f003e00ea012c129010a048404f8069000e0b8400584a50a020dec012859b005a015c02a402d8c8a34fc1fe823f04a21c5c1fa40258006001c25285fd0b720bcc2f2401b862a3c5c2298425080212f476f859914e2275c896894880272f6c0db89f08017001c0098feb07961294005810b02120084092400b894a12bc005804f000e0844117802500360b5456b40258e0a2c7200dc1b70be2268a005c003095e17ec1e5800b05e6004a00ac0270bde1ccc35190110cc5004e1e5810b095e1294010801b0026015c25280070bca013c01080790796042c08484af002a0334012802d05ea0a6c213815b0816029c1af802f14262ec456f82d5100e2a1a017c5ed0e661cc435a86ab023900b600183cb021604840a284af08de1ea42fd84a508b20fe41fb9115031e131c12e840d03c600ca012c575003e023c01740158006004c25785fb0796002e314800b06b1004e00184a5000e179401084af0796042c3d485fb0446004c012802d0cfa03e40dc801505620fdc7eb808f022d00b651284a5079612bc0128021021613742b3911b222a012a012c0210216006e01f82f4802f0f2c1fb85348017027c1aa84dd079644a422c810b02d2051409080cb0065001e257800b094a13741e59129005a005c00388468017015c25784a509ba)) (q (ReplayFast.packedGroup 5 0xc0008035156d001600180070076001400081c115b1001e01a8003000e000455c40078006001c0008cfd1535001e0018001158d001600180010021000e01a8003003e0b4482583b7008a19f401440039e561a8c36386a11dda066401a8003000a2e2c01d81c1171d001601a8f2b0d421aac09f86c322122c1a001cf2b0d4e1a3435186c70d423bb46c08031007e07040cc8baa800300dc01f80010006001c0188035005a0024302860706fa08b401e82ff228d000e000800701fa010a000c031006a00040068003000a070400f8033013900160038035127e0bec052896a800725c400081c1000900065f1800d0016001c02580090c0a15d402481cd0032087400085350a5a000c118858f1d5d000e2d9800700560cb415a8923000500061f5858d000100360058ba717762ed401180070042012c00486050c0e0034331803902be246a006c1c10045002e5d78013006a003c271800d12d22f740e0800a801b001c17d8021002a42943a3832b008e0034052893a801b3604006401380262fbc2758bd8802b2e3c4ad8041004d004e026800f1d863b4c29c85751da9003e5eb83870029001e0078013040a23b40078035000e004c102802103da198c0338a1c8027003c431804b03f204ac29a400780a6004c007800710c607b40108feb0cc6059c5574013800e003c09e8a2e800f001c0188bb4800f00fc0038031175607044a74007806200fc01a8191000e2e3c4a38abd01ae1d1c78840078322003c01f8ac3009601440e084e3005e1dec01c800702b9003e018803f006a015400d801300ae008c00f801d0be22b9c00740578026008401f80350382198c5c781b11749004e01f801303822b4a00dc03f00aa243402680210cc6252400d895b09d6014202ac0210cc625a40188bb315c200d40d88b9280a700c4011405185a20d9c85e8efb02da0432024c56d17bd00360e0801e80130024006400f801e0342023c00f076901160078a168087003c1b84039801e21f2019c00f16c100ae2ee800c8053003c5ae4025801e2a92011c00f1689007e0078b3e803b003c5a8401b801e249200ac00f16b5004e0078aa28023003c554400b801e2d7a002c00f16c9000e002908d0049000600684b5095a15a400180011d9e00640088ecd001612cc0098ec1000e05744a48923092a3982005c00d00223b3425a84ad0ad2000c010800b0026001c00d90b9000a181c2d485f88023003400884b501b5004600684b5095a000c00f91630c0a0044730814b0202248c00e80048023004400f8ec100c60fcc75c83a305f60054717842f018a06740778165008a19947d48ea920aa02c41f083e31da2) (ReplayFast.packedGroup 2 0x13c01080350cc6000408a801f007e0704020400183220014001800100490016002800300022822002c0050012001c00b81cb1645001e003800b19fa2c0a005c03116e100260188003001200040da899a8013001c001800119fa2abc32a8a92800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30506 : (runProg 6 (evenMask 217) (s30506,get4 s30506 0) p30506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h79 h84 h93 h99 h100 h108 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s30506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4326 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R (R Z5202 u22 22) u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u126 Z3199 126),(R Z6992 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4594,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1114,Z1114⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6190,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3489,Z7396,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z428 65),(R Z4797 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,(R (R Z5535 u38 38) u93 93),Z1360,Z1360⟩,⟨(R (R Z2450 u79 79) u127 127),Z6472,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3719⟩,⟨⟨(R u16 Z663 16),Z4937,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6680,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4382 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R (R Z5292 u22 22) u50 50),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1959,Z6010,Z1959,Z1959⟩,⟨Z3317,(R Z7097 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z294,Z4667,Z294,Z294⟩,⟨(R u7 Z1149 7),Z5436,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2225 108),Z6232,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3563,Z7631,Z3563,Z3563⟩⟩,⟨⟨Z473,(R Z4828 u76 76),Z473,Z473⟩,⟨Z1385,(R (R Z5572 u50 50) u93 93),Z1385,Z1385⟩,⟨(R u121 Z2541 121),Z6516,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3793⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4962 u53 53) u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1659,Z5794,Z1659,Z1659⟩,⟨(R u121 Z2951 121),(R Z6741 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4420 u93 93) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1005 84),(R (R Z5329 u38 38) u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1996 7),(R Z6062 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z7202,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5476,Z1210,Z1210⟩,⟨(R (R Z2320 u46 46) u61 61),Z6358,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,(R (R Z7749 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨Z514,(R Z4866 u76 76),Z514,Z514⟩,⟨Z1433,(R Z5616 u127 127),Z1433,Z1433⟩,⟨Z2632,(R Z6562 u28 28),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u16 Z777 16),(R Z4990 u127 127),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u100 Z1740 100),Z5818,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6815,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4199 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4468 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1021 84),Z5374,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2080 u120 120),(R Z6132 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3427,(R Z7252 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4750 u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u93 93),(R (R Z5498 u50 50) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2394 126),Z6418,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3651⟩,⟨⟨Z609,(R (R Z4888 u76 76) u127 127),Z609,Z609⟩,⟨Z1554,(R (R Z5643 u53 53) u117 117),Z1554,Z1554⟩,⟨(R u84 Z2701 84),Z6620,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5032 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),(R (R Z5848 u53 53) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z3059 121),Z6890,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4340,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1898,Z5980,Z1898,Z1898⟩,⟨(R u126 Z3205 126),Z7041,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4607 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5418 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2166 108),Z6198,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z440,(R Z4803 u76 76),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5551 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z6488,Z2454,Z2454⟩,Z3737⟩,⟨⟨Z686,Z4944,Z686,Z686⟩,⟨Z1634,(R Z5755 u50 50),Z1634,Z1634⟩,⟨(R u56 Z2885 56),Z6688,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4390 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1974 u118 118),Z6024,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3322,(R Z7128 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z5442 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6256 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3570,(R Z7692 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z485,(R Z4836 u76 76),Z485,Z485⟩,⟨Z1389,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1389,Z1389⟩,⟨(R Z2556 u117 117),Z6528,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3833⟩,⟨⟨(R u7 Z722 7),(R (R Z4968 u38 38) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z5800,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2956 121),Z6753,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1009 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2013 71),Z6082,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,Z7213,Z3375,Z3375⟩⟩,⟨⟨Z334,(R Z4735 u76 76),Z334,Z334⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨Z3616,(R Z7754 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4870 u50 50) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1461,(R Z5626 u50 50),Z1461,Z1461⟩,⟨(R Z2660 u99 99),Z6572,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3883⟩,⟨⟨(R u16 Z782 16),Z5013,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1746,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1746,Z1746⟩,⟨(R u57 Z3021 57),(R Z6840 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4550 u38 38) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u22 22),(R (R Z5378 u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2091 57),Z6150,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3439,Z7262,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4777 u22 22) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5505 u53 53) u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z6430,Z2404,Z2404⟩,Z3666⟩,⟨⟨Z620,(R (R (R Z4893 u50 50) u76 76) u127 127),Z620,Z620⟩,⟨Z1562,(R (R Z5711 u38 38) u50 50),Z1562,Z1562⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6634 u99 99),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5855 u50 50),Z1791,Z1791⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6894 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4354 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),Z909,Z909⟩,⟨Z1919,(R Z5990 u28 28),Z1919,Z1919⟩,⟨Z3231,(R Z7046 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R Z269 u38 38),Z4623,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),(R Z5424 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,(R Z6208 u99 99),Z2189,Z2189⟩,⟨Z3517,(R (R Z7590 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z453,(R (R Z4812 u76 76) u127 127),Z453,Z453⟩,⟨Z1370,(R (R Z5558 u93 93) u127 127),Z1370,Z1370⟩,⟨(R u108 Z2485 108),Z6498,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3754⟩,⟨⟨(R Z700 u80 80),(R (R Z4948 u53 53) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1643,(R Z5774 u50 50),Z1643,Z1643⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6710,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4399 u50 50) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R Z5312 u22 22) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z6034,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3333,(R Z7134 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4695 u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5462 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2280 108),Z6276,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3579,(R (R Z7734 u28 28) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4854 u38 38) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1393,(R Z5598 u38 38),Z1393,Z1393⟩,⟨Z2610,(R Z6536 u28 28),Z2610,Z2610⟩,Z3858⟩,⟨⟨(R u16 Z768 16),(R (R Z4973 u50 50) u93 93),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u65 Z1703 65),(R Z5805 u50 50),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2960 121),Z6761,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4444,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R Z5346 u50 50),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2024 u99 99),Z6100,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3385,Z7224,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R Z4741 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5487 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6394,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3633,(R Z7762 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u16 Z547 16),(R Z4876 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5632 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2664 u99 99),Z6584,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3899⟩,⟨⟨(R u1 Z817 1),(R (R Z5017 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),(R (R Z5833 u53 53) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z3031 57),(R Z6846 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4562,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1050,(R Z5384 u50 50),Z1050,Z1050⟩,⟨(R u121 Z2117 121),Z6168,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4785 u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5513 u93 93),Z1336,Z1336⟩,⟨Z2418,Z6444,Z2418,Z2418⟩,Z3691⟩,⟨⟨Z632,(R (R (R (R Z4900 u53 53) u76 76) u117 117) u127 127),Z632,Z632⟩,⟨Z1571,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1571,Z1571⟩,⟨Z2842,(R Z6648 u99 99),Z2842,Z2842⟩,(R Z3998 u76 76)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z5045 u50 50),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5864 u53 53) u117 117),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u108 Z3107 108),Z6899,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4366 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R (R Z5261 u22 22) u38 38),Z932,Z932⟩,⟨(R Z1923 u117 117),Z5998,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3302 126),Z7059,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z289,(R Z4646 u127 127),Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z5429 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),Z6216,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3546,(R Z7595 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z460,(R (R (R Z4820 u50 50) u76 76) u93 93),Z460,Z460⟩,⟨Z1376,(R (R (R Z5562 u53 53) u93 93) u117 117),Z1376,Z1376⟩,⟨(R Z2504 u80 80),(R Z6506 u99 99),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3759⟩,⟨⟨(R Z704 u80 80),Z4956,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5785 u53 53) u117 117) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2947 57),Z6735,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4407 u53 53) u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z5320,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7175,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z321 71),(R Z4706 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5472 u127 127),Z1182,Z1182⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3595,(R Z7743 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z493,(R Z4861 u76 76),Z493,Z493⟩,⟨(R u84 Z1425 84),(R Z5606 u38 38),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2619,(R Z6548 u28 28),Z2619,Z2619⟩,Z3863⟩,⟨⟨(R u16 Z773 16),Z4982,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5810 u127 127),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2964 121),Z6797,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4190 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4455 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R (R Z5367 u38 38) u50 50),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2057 100),Z6118,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3413,(R Z7241 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4745 u50 50) u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1270 121),(R Z5493 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2388 126),Z6408,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3644,(R Z7830 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4882 u76 76) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1544 126),(R Z5637 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),Z6600,(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5027,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1758,Z1758⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4254⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4582,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5396 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),Z6182,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3470,(R Z7359 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),(R Z4792 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z5519 u93 93),Z1340,Z1340⟩,⟨Z2427,(R Z6456 u28 28),Z2427,Z2427⟩,Z3710⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4927 u22 22),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5738 u38 38) u50 50),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6656,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5053 u53 53) u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5956,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z3119,Z6923,Z3119,Z3119⟩,(R Z4314 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4330,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1893 u38 38),Z5974,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z3200 126),(R Z6999 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4595,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5406 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6192,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3491,(R Z7491 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4798 u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z1361,Z1361⟩,⟨(R (R Z2451 u79 79) u127 127),Z6476,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3722⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4938 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5746 u38 38) u127 127),Z1606,Z1606⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6682,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4383 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z5298 u22 22) u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨Z3318,Z7098,Z3318,Z3318⟩⟩,⟨⟨Z295,(R Z4670 u127 127),Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5437 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2241 u99 99),Z6244,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3564,(R Z7650 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z476,(R Z4829 u76 76),Z476,Z476⟩,⟨Z1386,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z1386,Z1386⟩,⟨(R u121 Z2542 121),Z6522,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3794⟩,⟨⟨(R u7 Z716 7),Z4964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5795 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2953 121),Z6745,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4430,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1006 84),(R Z5333 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1997 7),Z6068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3359,(R Z7205 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R (R Z5477 u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2330,Z6360,Z2330,Z2330⟩,⟨Z3613,(R (R Z7751 u28 28) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z515,(R (R Z4867 u76 76) u127 127),Z515,Z515⟩,⟨(R u84 Z1435 84),(R Z5619 u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2646,(R Z6564 u28 28),Z2646,Z2646⟩,Z3880⟩,⟨⟨(R u16 Z778 16),(R Z5002 u38 38),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u100 Z1741 100),(R (R Z5819 u53 53) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z3018,Z6817,Z3018,Z3018⟩,(R (R Z4200 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4518 u38 38),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1022 84),Z5375,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z3428,(R Z7254 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4768 u22 22) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R (R Z5499 u53 53) u117 117),Z1288,Z1288⟩,⟨Z2401,(R Z6422 u99 99),Z2401,Z2401⟩,Z3661⟩,⟨⟨Z612,(R (R Z4889 u50 50) u76 76),Z612,Z612⟩,⟨Z1557,(R (R Z5648 u53 53) u117 117),Z1557,Z1557⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6622,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5035 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u36 36),(R (R (R Z5849 u53 53) u117 117) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z3060 121),(R Z6891 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4342,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5221 u22 22) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,Z5984,Z1899,Z1899⟩,⟨(R u126 Z3206 126),Z7042,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4614,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5421 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2175 108),Z6200,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z444,(R Z4806 u76 76),Z444,Z444⟩,⟨(R Z1365 u28 28),(R Z5552 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u16 Z2463 16),Z6492,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3741⟩,⟨⟨Z695,Z4945,Z695,Z695⟩,⟨Z1637,(R Z5760 u127 127),Z1637,Z1637⟩,⟨(R u56 Z2888 56),Z6702,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R (R Z4034 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4391 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1975 u118 118),Z6028,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3324,(R Z7129 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5455 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2274 108),Z6260,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3572,(R Z7694 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z486,(R (R Z4837 u76 76) u127 127),Z486,Z486⟩,⟨Z1390,(R (R Z5580 u93 93) u127 127),Z1390,Z1390⟩,⟨Z2602,Z6530,Z2602,Z2602⟩,Z3835⟩,⟨⟨(R u7 Z723 7),(R Z4969 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5801 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2957 121),(R Z6754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z5341 u38 38),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2018 71),Z6084,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R Z4736 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),(R Z5482 u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2345,Z6380,Z2345,Z2345⟩,⟨Z3619,(R Z7758 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4871 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5628 u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2661,(R Z6576 u99 99),Z2661,Z2661⟩,Z3885⟩,⟨⟨(R u16 Z783 16),Z5014,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u100 Z1749 100),(R (R Z5827 u50 50) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z3022 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨Z141,Z4554,Z141,Z141⟩,⟨(R (R Z1046 u22 22) u53 53),Z5380,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2095 57),Z6162,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3441,(R Z7275 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4778 u22 22) u50 50) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5508 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6432,Z2407,Z2407⟩,Z3670⟩,⟨⟨Z621,(R (R (R Z4894 u53 53) u76 76) u117 117),Z621,Z621⟩,⟨Z1563,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1563,Z1563⟩,⟨Z2825,(R Z6636 u99 99),Z2825,Z2825⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z859,(R Z5041 u127 127),Z859,Z859⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5856 u50 50) u127 127),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6895,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4355 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R (R Z5233 u22 22) u93 93),Z910,Z910⟩,⟨(R Z1920 u117 117),(R Z5992 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7050,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4632,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5425 u50 50) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z455,(R (R Z4813 u76 76) u93 93),Z455,Z455⟩,⟨Z1372,(R Z5559 u93 93),Z1372,Z1372⟩,⟨(R u108 Z2486 108),Z6500,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3756⟩,⟨⟨(R Z701 u80 80),Z4950,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1650,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1650,Z1650⟩,⟨(R u56 Z2897 56),Z6712,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4054 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4400 u50 50) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R Z5313 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),Z6036,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3337,(R Z7135 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4696 u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5465,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6284,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3589,(R Z7736 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1421,(R Z5601 u38 38),Z1421,Z1421⟩,⟨(R Z2611 u118 118),(R Z6538 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩,⟨⟨(R u16 Z769 16),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R u65 Z1704 65),(R (R Z5806 u50 50) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),Z6763,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4450,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1014 84),Z5350,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨Z3386,Z7225,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4742 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1242 57),(R Z5488 u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z6400,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3635,(R Z7766 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z548,(R (R Z4877 u50 50) u76 76),Z548,Z548⟩,⟨(R u126 Z1539 126),Z5633,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2665 u99 99),Z6592,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3935⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z3032 57),(R Z6847 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4566 u50 50),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1072 u117 117),(R Z5389 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z6170,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3454,Z7341,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z398 1),(R Z4786 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R Z5514 u93 93),Z1337,Z1337⟩,⟨Z2420,Z6446,Z2420,Z2420⟩,Z3696⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4921 u22 22),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1574,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1574,Z1574⟩,⟨(R Z2851 u53 53),(R Z6650 u99 99),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4000 u76 76)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5046 u50 50) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5865 u53 53) u117 117) u127 127),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u108 Z3114 108),Z6900,(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4368 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z935,Z935⟩,⟨Z1951,(R Z6002 u99 99),Z1951,Z1951⟩,⟨(R u126 Z3303 126),(R Z7061 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z291,(R Z4648 u127 127),Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2213 u44 44),Z6224,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z461,(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),Z461,Z461⟩,⟨Z1378,(R (R Z5565 u93 93) u127 127),Z1378,Z1378⟩,⟨Z2507,(R Z6508 u99 99),Z2507,Z2507⟩,Z3760⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4957,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1656 u80 80),Z5789,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6737,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z5321 u50 50),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1992 7),Z6056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,(R Z7178 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4714 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1191 56),Z5473,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,⟨Z3596,(R Z7745 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z496,(R (R Z4862 u50 50) u76 76),Z496,Z496⟩,⟨Z1427,Z5610,Z1427,Z1427⟩,⟨Z2620,(R Z6550 u28 28),Z2620,Z2620⟩,Z3864⟩,⟨⟨(R u16 Z774 16),Z4983,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z5813 u53 53) u117 117) u127 127),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨Z88,Z4462,Z88,Z88⟩,⟨(R u84 Z1018 84),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z2061 100),Z6124,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3422,(R Z7248 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4746 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1271 121),(R Z5494 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2390 126),(R Z6410 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,(R Z7831 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z599,(R (R Z4883 u50 50) u76 76),Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5638 u50 50),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2694,(R Z6602 u99 99),Z2694,Z2694⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5029,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5841 u50 50),Z1763,Z1763⟩,⟨(R u121 Z3047 121),Z6887,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4256⟩⟩,⟨⟨⟨Z194,(R Z4586 u127 127),Z194,Z194⟩,⟨Z1103,(R Z5397 u50 50),Z1103,Z1103⟩,⟨Z2131,Z6184,Z2131,Z2131⟩,⟨Z3471,Z7369,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4793 u50 50) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5520 u93 93) u127 127),Z1341,Z1341⟩,⟨Z2428,Z6460,Z2428,Z2428⟩,Z3713⟩,⟨⟨Z652,(R Z4929 u22 22),Z652,Z652⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6664,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4016 u76 76)⟩,⟨⟨Z895,(R Z5056 u127 127),Z895,Z895⟩,⟨(R u100 Z1863 100),Z5958,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6925 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4334,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R Z5208 u22 22) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5976,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u126 Z3202 126),Z7037,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4598 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5407 u50 50) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6194 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3498,(R Z7526 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4799 u76 76) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R (R Z5545 u50 50) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6484,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3733⟩,⟨⟨Z683,Z4939,Z683,Z683⟩,⟨(R u16 Z1614 16),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6684,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4386 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z943,Z943⟩,⟨(R Z1971 u118 118),Z6020,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3319,(R Z7108 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z296,(R Z4674 u50 50),Z296,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5439 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6248,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3566,(R Z7651 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z483,(R (R Z4832 u50 50) u76 76),Z483,Z483⟩,⟨Z1387,(R (R Z5575 u50 50) u93 93),Z1387,Z1387⟩,⟨(R u121 Z2547 121),Z6524,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u7 Z719 7),(R Z4965 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5796 u50 50),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2954 121),Z6751,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),(R (R Z5334 u50 50) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),(R Z6076 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,(R Z7208 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),(R Z4730 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z5479,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2336,(R Z6362 u28 28),Z2336,Z2336⟩,⟨Z3614,(R (R Z7752 u28 28) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z519,(R Z4868 u76 76),Z519,Z519⟩,⟨(R u84 Z1438 84),(R (R Z5621 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2652,(R Z6566 u28 28),Z2652,Z2652⟩,Z3881⟩,⟨⟨(R u16 Z779 16),(R Z5010 u38 38),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1743,Z5821,Z1743,Z1743⟩,⟨(R u57 Z3019 57),(R Z6819 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4530 u38 38) u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5376 u50 50),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3430,(R Z7255 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4774 u22 22) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5501,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z6424 u99 99),Z2402,Z2402⟩,Z3663⟩,⟨⟨Z615,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z615,Z615⟩,⟨Z1558,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1558,Z1558⟩,⟨(R u84 Z2707 84),Z6628,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z3988 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5036 u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u36 36),(R Z5852 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z3069 u127 127),Z6892,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4346 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,(R (R Z5222 u22 22) u93 93),Z907,Z907⟩,⟨Z1902,Z5986,Z1902,Z1902⟩,⟨(R u126 Z3209 126),(R Z7043 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z247,(R Z4618 u127 127),Z247,Z247⟩,⟨Z1129,(R Z5422 u93 93),Z1129,Z1129⟩,⟨(R u108 Z2177 108),Z6202,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z450,(R (R Z4807 u50 50) u76 76),Z450,Z450⟩,⟨(R Z1366 u28 28),(R (R Z5553 u50 50) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6494 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3750⟩,⟨⟨Z696,(R Z4946 u50 50),Z696,Z696⟩,⟨Z1639,(R (R Z5764 u53 53) u117 117),Z1639,Z1639⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6704,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4392 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1976 u118 118),Z6030,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3326,(R (R Z7130 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),(R Z4686 u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5456 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6268 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3574,(R Z7695 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4849 u38 38) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1391,(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),Z1391,Z1391⟩,⟨(R Z2607 u118 118),Z6532,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3837⟩,⟨⟨(R u7 Z725 7),(R Z4971 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5802 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2958 121),Z6755,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4098 u50 50)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4440,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1011 84),Z5342,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2019 71),Z6092,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z7220 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4737 u76 76) u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1232 u120 120),Z5483,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2346,Z6382,Z2346,Z2346⟩,⟨Z3620,(R Z7760 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z543 u76 76),(R Z4874 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5630,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2662 u99 99),Z6580,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3886⟩,⟨⟨Z811,(R Z5015 u50 50),Z811,Z811⟩,⟨(R u100 Z1750 100),(R (R Z5828 u53 53) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z3029 57),(R Z6843 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4555,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5382,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 Z2112 121),Z6164,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3443,Z7284,Z3443,Z3443⟩⟩,⟨⟨Z387,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),Z387,Z387⟩,⟨Z1322,(R (R Z5510 u38 38) u93 93),Z1322,Z1322⟩,⟨Z2409,Z6440,Z2409,Z2409⟩,Z3689⟩,⟨⟨Z623,(R (R Z4897 u76 76) u127 127),Z623,Z623⟩,⟨Z1564,(R (R Z5716 u38 38) u127 127),Z1564,Z1564⟩,⟨(R u56 Z2830 56),(R Z6644 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z864,(R Z5042 u50 50),Z864,Z864⟩,⟨(R u100 Z1856 100),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6896,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R (R Z5234 u22 22) u93 93) u127 127),Z915,Z915⟩,⟨(R Z1921 u117 117),Z5994,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7056,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4636 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1139 7),(R Z5426 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6212,Z2207,Z2207⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z456,(R (R Z4816 u76 76) u93 93),Z456,Z456⟩,⟨Z1373,(R (R Z5560 u50 50) u93 93),Z1373,Z1373⟩,⟨(R u108 Z2491 108),Z6502,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3757⟩,⟨⟨(R Z702 u80 80),(R Z4951 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z5778 u50 50) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2940 57),Z6713,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨Z35,(R Z4402 u93 93),Z35,Z35⟩,⟨(R u84 Z999 84),Z5314,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3339,(R Z7136 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),Z4702,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5467 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6286,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3591,(R Z7738 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z491,(R (R Z4857 u38 38) u76 76),Z491,Z491⟩,⟨(R u84 Z1422 84),(R (R Z5602 u38 38) u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2612 u118 118),(R (R Z6542 u28 28) u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3860⟩,⟨⟨(R u16 Z770 16),(R Z4977 u93 93),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R Z1706 u99 99),(R (R Z5807 u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2962 121),(R Z6769 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1015 84),(R Z5351 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u56 Z2038 56),Z6108,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3388,(R Z7228 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R Z4743 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5490 u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),Z6404,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3641,(R Z7767 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u16 Z551 16),(R Z4878 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u126 Z1541 126),(R (R Z5634 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2666,Z6594,Z2666,Z2666⟩,Z3939⟩,⟨⟨(R u1 Z825 1),Z5021,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z5837 u127 127),Z1755,Z1755⟩,⟨(R u57 Z3033 57),(R Z6868 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4570,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5390,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),Z6172,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3456,Z7342,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z415 65),(R Z4789 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z5515 u50 50) u93 93),Z1338,Z1338⟩,⟨Z2423,Z6448,Z2423,Z2423⟩,Z3707⟩,⟨⟨(R Z647 u79 79),(R (R Z4923 u22 22) u93 93),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1579,(R (R Z5731 u38 38) u127 127),Z1579,Z1579⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6652 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u84 Z891 84),(R (R Z5047 u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1860 100),(R Z5868 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u108 Z3116 108),Z6903,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4372 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5273 u22 22) u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,(R Z6004 u99 99),Z1954,Z1954⟩,⟨(R u126 Z3306 126),Z7062,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z292,(R (R Z4658 u53 53) u117 117),Z292,Z292⟩,⟨(R u7 Z1146 7),Z5433,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2219 108),Z6226,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3548,(R Z7615 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z462,(R (R (R Z4825 u76 76) u93 93) u127 127),Z462,Z462⟩,⟨Z1379,(R (R (R Z5568 u53 53) u93 93) u117 117),Z1379,Z1379⟩,⟨(R u57 Z2522 57),Z6512,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3762⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4959,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1657 u80 80),(R Z5790 u50 50),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2949 121),(R Z6738 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4416 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1003 84),(R Z5326 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,Z7179,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4715 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5474,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6352,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,(R Z7746 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z500,(R Z4863 u76 76),Z500,Z500⟩,⟨(R u84 Z1429 84),(R Z5611 u50 50),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2623,(R Z6552 u28 28),Z2623,Z2623⟩,Z3866⟩,⟨⟨(R u16 Z775 16),Z4984,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),(R Z5816 u127 127),(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6811 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4464,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5371 u38 38),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z2067 100),Z6126,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3424,(R Z7249 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z6412 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,Z7852,Z3647,Z3647⟩⟩,⟨⟨Z605,(R (R (R Z4885 u53 53) u76 76) u117 117),Z605,Z605⟩,⟨(R u126 Z1546 126),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u100 Z2695 100),(R Z6604 u99 99),(R u100 Z2695 100),(R u100 Z2695 100)⟩,(R (R Z3982 u22 22) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5030 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R (R Z5842 u50 50) u127 127),Z1779,Z1779⟩,⟨(R u121 Z3048 121),Z6888,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4258 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4590,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5402 u127 127),Z1105,Z1105⟩,⟨Z2136,Z6186,Z2136,Z2136⟩,⟨Z3472,(R Z7382 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),(R Z4794 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R (R Z5532 u38 38) u93 93),Z1355,Z1355⟩,⟨Z2429,Z6464,Z2429,Z2429⟩,Z3715⟩,⟨⟨(R u16 Z653 16),(R (R Z4931 u22 22) u50 50),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5741 u38 38) u50 50),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6666,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4018 u76 76)⟩,⟨⟨Z897,(R Z5198 u22 22),Z897,Z897⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5962,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u126 Z3195 126),Z6931,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4336,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5214 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1897 u53 53),Z5978,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z3203 126),Z7040,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4602,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5417 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6196 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3500,(R Z7530 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z436,(R Z4800 u76 76),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R Z5550 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6486,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3735⟩,⟨⟨Z684,(R Z4941 u38 38),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5753,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2884 56),Z6686,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4026 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4388 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R (R Z5301 u22 22) u50 50),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1973 u118 118),Z6022,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4678 u50 50) u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5441,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2271 108),Z6252,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3569,Z7687,Z3569,Z3569⟩⟩,⟨⟨Z484,(R (R (R Z4834 u53 53) u76 76) u117 117),Z484,Z484⟩,⟨Z1388,(R (R (R Z5576 u50 50) u93 93) u127 127),Z1388,Z1388⟩,⟨(R u121 Z2548 121),Z6526,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u7 Z720 7),(R Z4966 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5798 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2955 121),Z6752,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),Z6080,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,Z7210,Z3373,Z3373⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4734 u22 22) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1220 84),(R Z5480 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2342,Z6368,Z2342,Z2342⟩,⟨Z3615,(R (R Z7753 u28 28) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z535,(R Z4869 u76 76),Z535,Z535⟩,⟨(R Z1443 u76 76),Z5625,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2657,(R Z6568 u28 28),Z2657,Z2657⟩,Z3882⟩,⟨⟨(R u16 Z780 16),(R (R Z5011 u38 38) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1744,(R Z5822 u127 127),Z1744,Z1744⟩,⟨(R u57 Z3020 57),(R Z6839 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z5377,Z1034,Z1034⟩,⟨(R u57 Z2089 57),(R Z6142 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3437,(R Z7256 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4775 u22 22) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5502 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2403,Z6428,Z2403,Z2403⟩,Z3665⟩,⟨⟨Z618,(R (R Z4892 u50 50) u76 76),Z618,Z618⟩,⟨Z1560,(R Z5652 u127 127),Z1560,Z1560⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6632 u99 99),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5038 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u36 36),(R (R (R Z5853 u50 50) u53 53) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z3071,Z6893,Z3071,Z3071⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4350,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R Z5227 u22 22) u93 93),Z908,Z908⟩,⟨Z1908,Z5988,Z1908,Z1908⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7044,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4620 u127 127),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1132 7),(R Z5423 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z6206 u99 99),Z2187,Z2187⟩,⟨Z3506,(R Z7589 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z452,(R (R (R Z4809 u53 53) u76 76) u117 117),Z452,Z452⟩,⟨Z1369,(R (R (R Z5555 u53 53) u93 93) u117 117),Z1369,Z1369⟩,⟨(R u108 Z2481 108),(R Z6496 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3753⟩,⟨⟨(R Z699 u80 80),Z4947,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1641,(R (R Z5770 u53 53) u117 117),Z1641,Z1641⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6708,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4394 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z969,Z969⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨Z3328,(R Z7132 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4690 u50 50) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6272,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3575,(R Z7696 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4853 u38 38) u50 50) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1392,(R (R Z5586 u93 93) u127 127),Z1392,Z1392⟩,⟨(R Z2608 u118 118),(R Z6534 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3854⟩,⟨⟨(R u16 Z764 16),(R Z4972 u93 93),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨(R u65 Z1695 65),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2959 121),(R Z6757 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4441,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),Z5345,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2023 71),Z6094,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R Z4738 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5484 u53 53) u117 117),Z1235,Z1235⟩,⟨Z2347,Z6392,Z2347,Z2347⟩,⟨Z3632,(R Z7761 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4875 u76 76) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5631 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2663 u99 99),Z6582,(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1752 100),(R Z5831 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z3030 57),(R Z6845 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4219 u22 22)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4559,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1049 u53 53),Z5383,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2115 121),Z6166,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,Z7290,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z389 1),(R Z4784 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5512 u93 93),Z1328,Z1328⟩,⟨Z2413,Z6442,Z2413,Z2413⟩,Z3690⟩,⟨⟨Z625,(R (R (R Z4899 u53 53) u76 76) u117 117),Z625,Z625⟩,⟨Z1566,(R Z5717 u38 38),Z1566,Z1566⟩,⟨(R u56 Z2832 56),(R Z6646 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5043 u50 50) u53 53) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u100 Z1857 100),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6898,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4290 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4364,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R (R Z5243 u22 22) u53 53) u117 117),Z917,Z917⟩,⟨(R Z1922 u117 117),Z5996,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z287,Z4642,Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),Z6214,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z459,(R (R Z4818 u76 76) u93 93),Z459,Z459⟩,⟨Z1375,(R Z5561 u93 93),Z1375,Z1375⟩,⟨(R u108 Z2497 108),Z6504,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3758⟩,⟨⟨Z703,Z4953,Z703,Z703⟩,⟨Z1654,(R (R Z5779 u53 53) u117 117),Z1654,Z1654⟩,⟨(R u57 Z2941 57),Z6732,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4405 u53 53) u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),Z5317,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1987 7),Z6048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3341,(R Z7138 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),Z4704,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R (R Z5469 u53 53) u117 117),Z1177,Z1177⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6288,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3593,(R Z7740 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z492 u76 76),(R Z4860 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1424,Z1424⟩,⟨Z2613,(R (R Z6544 u28 28) u99 99),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u16 Z771 16),(R Z4980 u38 38),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4454 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1016 84),(R Z5365 u38 38),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6114,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3390,(R Z7231 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z341 7),(R Z4744 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5492,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2384 126),Z6406,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3642,(R Z7768 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u16 Z557 16),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u126 Z1542 126),Z5636,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u56 Z2671 56),Z6596,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3967⟩,⟨⟨(R u1 Z827 1),(R Z5023 u50 50),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R Z5838 u50 50),Z1756,Z1756⟩,⟨(R u57 Z3034 57),Z6884,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4575 u53 53) u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5391 u50 50),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z6178,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3469,(R Z7357 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R Z4791 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R (R (R Z5517 u53 53) u93 93) u117 117),Z1339,Z1339⟩,⟨Z2425,Z6452,Z2425,Z2425⟩,Z3708⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4926 u22 22) u38 38),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1584,(R Z5736 u38 38),Z1584,Z1584⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6654,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R Z5052 u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u108 Z3117 108),Z6920,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4379 u38 38) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5288 u22 22) u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7085 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4659 u53 53) u117 117),Z293,Z293⟩,⟨(R u7 Z1148 7),Z5435,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2222 108),Z6230,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3550,Z7630,Z3550,Z3550⟩⟩,⟨⟨Z472,(R (R Z4827 u38 38) u76 76),Z472,Z472⟩,⟨Z1384,(R (R Z5571 u93 93) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2535 121),Z6514,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4960 u50 50),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1658 u80 80),(R (R Z5792 u53 53) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2950 121),Z6739,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4418 u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R Z5327 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,(R Z7181 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4716 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),(R Z5475 u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6356,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,(R Z7747 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z503,(R (R (R Z4864 u53 53) u76 76) u117 117),Z503,Z503⟩,⟨(R u84 Z1431 84),(R (R Z5613 u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2629,(R Z6560 u28 28),Z2629,Z2629⟩,Z3868⟩,⟨⟨(R u16 Z776 16),(R (R Z4987 u53 53) u117 117),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨(R u100 Z1739 100),(R Z5817 u50 50),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1020 84),(R (R Z5372 u38 38) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z2074 100),(R Z6130 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3425,(R (R Z7250 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R Z4749 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5497 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z6416,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3649⟩,⟨⟨Z606,(R Z4887 u76 76),Z606,Z606⟩,⟨Z1553,(R (R Z5642 u50 50) u127 127),Z1553,Z1553⟩,⟨(R u84 Z2696 84),Z6612,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5031,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,(R (R Z5843 u53 53) u117 117),Z1782,Z1782⟩,⟨(R u121 Z3058 121),Z6889,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4591,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5403 u50 50),Z1108,Z1108⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6188,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3475,Z7387,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5534 u38 38) u93 93),Z1358,Z1358⟩,⟨(R Z2449 u79 79),(R Z6468 u99 99),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3716⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5742 u38 38) u50 50) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6672,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4019 u76 76)⟩,⟨⟨Z899,(R Z5200 u22 22),Z899,Z899⟩,⟨(R u100 (R Z1867 u99 99) 100),Z5964,(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30506 ok30506)
