import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s22296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98967321215016) (lf 90117) (lf 90117)) (node (lf 15369314437) (lf 7305604288900155785236) (lf 15369314437) (lf 15369314437)) (lf 112713499443340) (lf 3318163)) (node (node (lf 112710479126669) (lf 7896161326730020814902) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 7305793446681575456800) (lf 3154468903) (lf 3154468903)) (lf 12618104419007622332438) (lf 3195211)) (node (node (lf 46731190542357) (lf 139652607492186) (lf 46731190542357) (lf 46731190542357)) (lf 100617260679318) (lf 15369789637) (lf 3473789)) (node (node (lf 1279039888305635348) (lf 972881982243979272) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 15235375299) (lf 140203907735759) (lf 11543085080))) (node (node (node (lf 1597575) (lf 98967589650476) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 972881983049285652) (lf 127005875364007) (lf 127005875364007)) (lf 13893198023) (lf 3211543)) (node (node (lf 1302673) (lf 112162668904506) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8781505956480817807402) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3424599)) (node (node (lf 47830836387863) (lf 666609718516678668) (lf 47830836387863) (lf 47830836387863)) (lf 12819325099) (lf 131407143526567) (lf 1105944)) (node (node (lf 6375612447) (lf 6272559594774731063308) (lf 6375612447) (lf 6375612447)) (lf 1026932878448541828) (lf 62129856716849) (lf 14227767320))) (node (node (node (lf 1155205) (lf 139649520484396) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 7305766419586253045782) (lf 15637815465) (lf 15637815465)) (lf 1008921229322190992) (lf 3227943)) (node (node (lf 3288473609) (lf 117661435084876) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026295952) (lf 7305793463174249873470) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 69825364451415) (lf 3424613)) (node (node (lf 18143619768341) (lf 5903588682303826657288) (lf 18143619768341) (lf 18143619768341)) (lf 8523341879) (lf 131957033566376) (lf 12080734260)) (node (node (lf 53328528777233) (lf 7305604284502109274124) (lf 53328528777233) (lf 53328528777233)) (lf 4765294601) (lf 958515) (lf 16107044888))) (node (node (node (lf 79174032212100) (lf 123157382692916) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 855768597904474138) (lf 26941055131661) (lf 26941055131661)) (lf 14698569875) (lf 3440955)) (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (node (lf 3557187605) (lf 1044943978355015748) (lf 3557187605) (lf 3557187605)) (lf 7181492323) (lf 3375473)) (node (node (lf 102814874558611) (lf 7010483398720960593928) (lf 102814874558611) (lf 102814874558611)) (lf 516129) (lf 62129856929895) (lf 15301927012)) (node (node (lf 1466531) (lf 7453376395475658784780) (lf 1466531) (lf 1466531)) (lf 8634004080183119200394) (lf 7986798679) (lf 8043735265026314502172)))) (node (node (node (node (lf 155659) (lf 116559507521576) (lf 155659) (lf 155659)) (node (lf 1026919682362589316) (lf 6493974571253223391252) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 5436465223) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 9371900852629469298742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 7674737335355692335136) (lf 7449468967) (lf 7449468967)) (lf 119311441649815) (lf 3391821)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 450601) (lf 61029808136231) (lf 3383707)) (node (node (lf 88521223397525) (lf 1044942874816839688) (lf 88521223397525) (lf 88521223397525)) (lf 6778626117) (lf 131407411994799) (lf 1144013269854748696))) (node (node (node (lf 1335443) (lf 102266124582956) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 972888580119150612) (lf 1384489) (lf 1384489)) (lf 6510223437) (lf 3326231)) (node (node (lf 1433739) (lf 117660227125306) (lf 1433739) (lf 1433739)) (node (lf 7583703085) (lf 118758665076778) (lf 7583703085) (lf 7583703085)) (lf 1558295504352788506) (lf 3440987)) (node (node (lf 84023517546404981246148614) (lf 765694407877148694) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 105015911211163) (lf 1071984270166999206) (lf 1080949681804935196)) (node (node (lf 4228112407) (lf 7305577262904345001996) (lf 4228112407) (lf 4228112407)) (lf 1630279) (lf 202317723467824) (lf 1144031961552699416))) (node (node (node (lf 1613957) (lf 9371783757939645825076) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 6125039693076896153626) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3195179)) (node (node (lf 5436219409) (lf 125358016593996) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 7674737351848366751806) (lf 3959857203) (lf 3959857203)) (lf 1843297) (lf 3408231)) (node (node (lf 2214797335) (lf 5903624711100845686792) (lf 2214797335) (lf 2214797335)) (lf 140200551866551) (lf 1630363545429098538) (lf 981886982677020730)) (node (node (lf 123705863954589) (lf 6493974566855176880140) (lf 123705863954589) (lf 123705863954589)) (lf 180325276237832) (lf 679987) (lf 8264916049926136627228))) (node (node (node (lf 106507) (lf 126455917625396) (lf 106507) (lf 106507)) (node (lf 11879686315) (lf 127557845598234) (lf 11879686315) (lf 11879686315)) (lf 1531287650685304852) (lf 3350935)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (node (lf 1482901) (lf 972891882009526342) (lf 1482901) (lf 1482901)) (lf 15369789603) (lf 3482023)) (node (node (lf 120409073901723) (lf 972865489569316872) (lf 120409073901723) (lf 120409073901723)) (lf 1597507) (lf 69826438324303) (lf 15704580202)) (node (node (lf 15235080355) (lf 1071975467966119948) (lf 15235080355) (lf 15235080355)) (lf 1679437) (lf 2089087) (lf 117658213859356)))) (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 972865490374623252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6375989323) (lf 3162383)) (node (node (lf 647185) (lf 8634103147273783115830) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 127557845647392) (lf 12819243183) (lf 12819243183)) (lf 118761685827734) (lf 3375445)) (node (node (lf 117110136283269) (lf 131956697071716) (lf 117110136283269) (lf 117110136283269)) (lf 335897) (lf 13208400242012120989734) (lf 85771235328024)) (node (node (lf 10537361549) (lf 972891877848776712) (lf 10537361549) (lf 10537361549)) (lf 125907840311491) (lf 140203773452463) (lf 1144014369366392856))) (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 5903651740395191353366) (lf 3288670217) (lf 3288670217)) (lf 123709085573325) (lf 3375389)) (node (node (lf 1695879) (lf 9371972912422530613306) (lf 1695879) (lf 1695879)) (node (lf 132503030849705) (lf 1044939578966261808) (lf 132503030849705) (lf 132503030849705)) (lf 120410617757850) (lf 3342687)) (node (node (lf 118208171532435) (lf 127554087198752) (lf 118208171532435) (lf 118208171532435)) (lf 1532061) (lf 132506789404901) (lf 1035920282600914984)) (node (node (lf 10805829783) (lf 666609716973174796) (lf 10805829783) (lf 10805829783)) (lf 127008023044291) (lf 132507124957392) (lf 1026943867054456856))) (node (node (node (lf 581639) (lf 8043735278220454035508) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 7231844337501482516506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14430150867) (lf 3457325)) (node (node (lf 14026940557) (lf 139651667968076) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1044946176975650878) (lf 12148170899) (lf 12148170899)) (lf 123709622460577) (lf 3391851)) (node (node (lf 1677893641) (lf 1044916486537379848) (lf 1677893641) (lf 1677893641)) (lf 140200551833759) (lf 131407411765419) (lf 12483387450)) (node (node (lf 123156108132508) (lf 972865489837752332) (lf 123156108132508) (lf 123156108132508)) (lf 99740291233317385788735498) (lf 1728691) (lf 8412526031313100505116))) (node (node (node (lf 1155211) (lf 7822257256844736544822) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 7453277327278972731424) (lf 11879686285) (lf 11879686285)) (lf 119311307415701) (lf 3547567)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (node (lf 3691307031) (lf 1071975471858434118) (lf 3691307031) (lf 3691307031)) (lf 15772442819) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 1044928581165465608) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 13356277955) (lf 110621361574202983892762670) (lf 756690501989793816)) (node (node (lf 12148088995) (lf 7305586274501646270484) (lf 12148088995) (lf 12148088995)) (lf 1495239061920055308) (lf 1720444884563509310) (lf 8634085118581622439964)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 972874286467776532) (lf 100617059377319) (lf 100617059377319)) (lf 7449862223) (lf 3293455)) (node (node (lf 647215) (lf 9371981917422762115126) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1044946175365038118) (lf 16040452267) (lf 16040452267)) (lf 123159866687700) (lf 3490133)) (node (node (lf 954862087049461892) (lf 139653412798566) (lf 954862087049461892) (lf 954862087049461892)) (lf 1414164371814629402) (lf 131407277777095) (lf 116557561364504)) (node (node (lf 720662262378037388) (lf 5534689831825006821388) (lf 720662262378037388) (lf 720662262378037388)) (lf 125907840311429) (lf 9372026984762365821102) (lf 13690830872))) (node (node (node (lf 10000343173) (lf 125355869110316) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 972865490508840982) (lf 97318121824393) (lf 97318121824393)) (lf 123709085556881) (lf 3490077)) (node (node (lf 7600842271574581133446) (lf 131953878499386) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 797232803100295312) (lf 7674737344151785357360) (lf 797232803100295312) (lf 797232803100295312)) (lf 69825498701915) (lf 3490145)) (node (node (lf 963857191810515078) (lf 104461457145918) (lf 963857191810515078) (lf 963857191810515078)) (lf 102266662387868) (lf 131957033582820) (lf 1026919680415924276)) (node (node (lf 12819095703) (lf 6125012663782550487052) (lf 12819095703) (lf 12819095703)) (lf 1035945575395639430) (lf 132506722107568) (lf 15301640216))) (node (node (node (lf 1630343) (lf 117659824472116) (lf 1630343) (lf 1630343)) (node (lf 8633913991695816810634) (lf 972874286870429722) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14698602707) (lf 3473717)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 118760007254078) (lf 12550824099) (lf 12550824099)) (lf 123709555343520) (lf 3260783)) (node (node (lf 50031738740763) (lf 972859992011096072) (lf 50031738740763) (lf 50031738740763)) (lf 1144019321196232862) (lf 130857655943338) (lf 14228217940)) (node (node (lf 1335331) (lf 7231979437793722482700) (lf 1335331) (lf 1335331)) (lf 129207314784459) (lf 958517) (lf 8633895967397272535068))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8781442900588476366880) (lf 3288719403) (lf 3288719403)) (lf 118761551593620) (lf 3293511)) (node (node (lf 14161240211) (lf 126458467762266) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 127557846040656) (lf 100617327796375) (lf 100617327796375)) (lf 1603345245797105732) (lf 3375485)) (node (node (lf 18143888236565) (lf 1044931879700398088) (lf 18143888236565) (lf 18143888236565)) (lf 13624729795) (lf 132507192090799) (lf 10469212184)) (node (node (lf 11611218053) (lf 6125012668180596998164) (lf 11611218053) (lf 11611218053)) (lf 114912724033677) (lf 17114710206) (lf 128653330300956))))) (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (node (lf 15369412741) (lf 972862191839690772) (lf 15369412741) (lf 15369412741)) (lf 114362968211596) (lf 3482023)) (node (node (lf 112711552868493) (lf 8486457137089800208438) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 7674728328156437577760) (lf 4228243499) (lf 4228243499)) (lf 103367511432038389123694614) (lf 3244363)) (node (node (lf 46732801155093) (lf 125359358771296) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 15638241477) (lf 3506557)) (node (node (lf 1279039888305635340) (lf 855758702299824136) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 8338874188302428700867) (lf 140203907735727) (lf 1026919677798285336))) (node (node (node (lf 1204363) (lf 8412535047308448284716) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 855765299369590804) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16040714443) (lf 3227927)) (node (node (lf 1433745) (lf 8412670162993851039802) (lf 1433745) (lf 1433745)) (node (lf 7583703087) (lf 972885283060613162) (lf 7583703087) (lf 7583703087)) (lf 52232909840411) (lf 3490135)) (node (node (lf 47832447000599) (lf 720652914045222924) (lf 47832447000599) (lf 47832447000599)) (lf 12819325083) (lf 127008828350631) (lf 1138712)) (node (node (lf 2080595991) (lf 6493920523659648335884) (lf 2080595991) (lf 2080595991)) (lf 1026937276495052932) (lf 202317723713616) (lf 981902372551442456))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (node (lf 15637749897) (lf 972881983183503382) (lf 15637749897) (lf 15637749897)) (lf 1080978823360118928) (lf 3260711)) (node (node (lf 5435957257) (lf 119860458373196) (lf 5435957257) (lf 5435957257)) (node (lf 1080961228892078224) (lf 7674728344649111994430) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 105785658228184424664186910) (lf 3457381)) (node (node (lf 13745439023113) (lf 7305541231908302716936) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705591) (lf 1925227) (lf 12214919222)) (node (node (lf 6509830173) (lf 972862191302819852) (lf 6509830173) (lf 6509830173)) (lf 5436399625) (lf 974899) (lf 17046683672))) (node (node (node (lf 756683911430455428) (lf 8634103146174271488052) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 164929965760554) (lf 1044942876024799258) (lf 164929965760554) (lf 164929965760554)) (lf 8043744303020015894674) (lf 3473723)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 972891881875308612) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15504023779) (lf 3408241)) (node (node (lf 120407060603027) (lf 7231844327605877866504) (lf 120407060603027) (lf 120407060603027)) (lf 4228259873) (lf 69826572574827) (lf 15301959780)) (node (node (lf 1859747) (lf 8781559983183671934988) (lf 1859747) (lf 1859747)) (lf 8634058124478226456714) (lf 7986798647) (lf 8412670146501176623132)))) (node (node (node (node (lf 286731) (lf 117659019165736) (lf 286731) (lf 286731)) (node (lf 1026919682631024772) (lf 7010483405318030360596) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 6376005711) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 117659958689846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 972886381901168672) (lf 7449600047) (lf 7449600047)) (lf 118211661586583) (lf 3440973)) (node (node (lf 117110136283283) (lf 139653010145376) (lf 117110136283283) (lf 117110136283283)) (lf 450585) (lf 13208400242012121219142) (lf 3408255)) (node (node (lf 88521223397517) (lf 972886380290555912) (lf 88521223397517) (lf 88521223397517)) (lf 6778691653) (lf 140203773485263) (lf 837769590141796376))) (node (node (node (lf 1597587) (lf 112161729380396) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 118757188681748) (lf 3288670247) (lf 3288670247)) (lf 7583965261) (lf 3195163)) (node (node (lf 1695883) (lf 119859250413626) (lf 1695883) (lf 1695883)) (node (lf 7583703081) (lf 127557845729322) (lf 7583703081) (lf 7583703081)) (lf 14698561738) (lf 3473755)) (node (node (lf 84023517546408279848181766) (lf 855768599447978010) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 855786745484361882) (lf 1044962122311188646) (lf 10470088732)) (node (node (lf 6375596055) (lf 7453151215494289850380) (lf 6375596055) (lf 6375596055)) (lf 6912925767) (lf 132507192074449) (lf 1008926169741606936))) (node (node (node (lf 73735) (lf 8412634130898297126964) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 6272613645666841002010) (lf 58827831877675) (lf 58827831877675)) (lf 5839167571) (lf 3260715)) (node (node (lf 9731940489) (lf 126457528238156) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 972886383914434622) (lf 3959873587) (lf 3959873587)) (lf 193520556818512) (lf 3424615)) (node (node (lf 1677910025) (lf 7010429355525432049672) (lf 1677910025) (lf 1677910025)) (lf 140200551866543) (lf 1630361895557480490) (lf 1008908580441292858)) (node (node (lf 123705863938193) (lf 7010483400919983849484) (lf 123705863938193) (lf 123705863938193)) (lf 1663051) (lf 13651122103079349665842) (lf 94568469331996))) (node (node (node (lf 221195) (lf 128654940913716) (lf 221195) (lf 221195)) (node (lf 1417387) (lf 1071975468905644058) (lf 1417387) (lf 1417387)) (lf 1531287650685190164) (lf 3408193)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1044949476047454278) (lf 1499191) (lf 1499191)) (lf 15772475619) (lf 3506545)) (node (node (lf 120409073868947) (lf 720650713478463496) (lf 120409073868947) (lf 120409073868947)) (lf 4765294659) (lf 110620845065368920025317422) (lf 15704612970)) (node (node (lf 12013887651) (lf 5682272796012252938260) (lf 12013887651) (lf 12013887651)) (lf 42336231399437) (lf 69826438225983) (lf 119857237147676)))) (node (node (node (node (lf 548899) (lf 125355600674856) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 1044923084412551188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 7449731147) (lf 3211535)) (node (node (lf 253963) (lf 125356540198966) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 1044928583178731558) (lf 16040468655) (lf 16040468655)) (lf 118211594469526) (lf 3391829)) (node (node (lf 810733704834072708) (lf 139653278580836) (lf 810733704834072708) (lf 810733704834072708)) (lf 1531963) (lf 131407277777123) (lf 92368305192984)) (node (node (lf 88521223348365) (lf 1044949471886704648) (lf 88521223348365) (lf 88521223348365)) (lf 125908377182403) (lf 9372026984762366017742) (lf 954865381221548056))) (node (node (node (lf 4630585349) (lf 119858310889516) (lf 4630585349) (lf 4630585349)) (node (lf 11879653543) (lf 972862191973908502) (lf 11879653543) (lf 11879653543)) (lf 132505178595533) (lf 3391773)) (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (node (lf 97318390276241) (lf 7305793455477668479024) (lf 97318390276241) (lf 97318390276241)) (lf 120410617757850) (lf 3375457)) (node (node (lf 118209782145171) (lf 936845487368699952) (lf 118209782145171) (lf 118209782145171)) (lf 1482925) (lf 128108608659625) (lf 1053934681110429736)) (node (node (lf 12819112095) (lf 1044916486805815308) (lf 12819112095) (lf 12819112095)) (lf 127008023109831) (lf 132507124957360) (lf 1035951066443415576))) (node (node (node (lf 1122439) (lf 8412670159695316156468) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 7305631313796454940698) (lf 129205167022243) (lf 129205167022243)) (lf 14698586323) (lf 3522861)) (node (node (lf 10805715081) (lf 117661971955796) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 972891881472655422) (lf 12550856883) (lf 12550856883)) (lf 15101264080) (lf 3441003)) (node (node (lf 2214797321) (lf 5903633718300100444168) (lf 2214797321) (lf 2214797321)) (lf 860289795624386718) (lf 129207851638955) (lf 1144016569262653498)) (node (node (lf 1008894837821505680) (lf 7453250294686092181516) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 120410416455883) (lf 15168323762) (lf 8633886960198017777692))) (node (node (node (lf 1269899) (lf 8412553067204515938358) (lf 1269899) (lf 1269899)) (node (lf 11879686285) (lf 972874287273082912) (lf 11879686285) (lf 11879686285)) (lf 118761551708356) (lf 3211591)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1071984267951456326) (lf 34638307581975) (lf 34638307581975)) (lf 15772442787) (lf 3449251)) (node (node (lf 8043618171440365453450) (lf 7231916385199915925512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 13624713411) (lf 132507192090855) (lf 1026906483658555416)) (node (node (lf 15369314467) (lf 7674521155976508391444) (lf 15369314467) (lf 15369314467)) (lf 114912724082885) (lf 2089198) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 7231979442191768993812) (lf 127005338443943) (lf 127005338443943)) (lf 14027448523) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 128655075131446) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1071984265803972646) (lf 12819226791) (lf 12819226791)) (lf 14564376788) (lf 3539285)) (node (node (lf 954862087519248516) (lf 131957099724906) (lf 954862087519248516) (lf 954862087519248516)) (lf 1414164371814563866) (lf 131407277777063) (lf 119856096296984)) (node (node (lf 1302559) (lf 5682263784414951669772) (lf 1302559) (lf 1302559)) (lf 125908377182341) (lf 9372026984762097385646) (lf 1008922871206674456))) (node (node (node (lf 1122437) (lf 126455380754476) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 720658410059857942) (lf 128104984289447) (lf 128104984289447)) (lf 132505178579089) (lf 3522845)) (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328744) (lf 972886382974910512) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332690034719) (lf 3514795)) (node (node (lf 963870385950048390) (lf 130857453920366) (lf 963870385950048390) (lf 963870385950048390)) (lf 1564735) (lf 1080992019110461608) (lf 12080021511)) (node (node (lf 1318945) (lf 6272586616372495335436) (lf 1318945) (lf 1318945)) (lf 1035945575865442438) (lf 974965) (lf 1053968763756265496))) (node (node (node (lf 2751602697) (lf 8412697181293080428596) (lf 2751602697) (lf 2751602697)) (node (lf 8633913990596238000266) (lf 1044931880908357658) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14430134467) (lf 3522869)) (node (node (lf 14027071633) (lf 8634112170965712289876) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 127556100276286) (lf 12550824083) (lf 12550824083)) (lf 1859683) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 675614717204676616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1144019320927797406) (lf 129207784521898) (lf 14362435670)) (node (node (lf 2886000675) (lf 972881982512414732) (lf 2886000675) (lf 2886000675)) (lf 120410416439491) (lf 8523800679) (lf 100066027552796))) (node (node (node (lf 42334217805837) (lf 8412634131997808754742) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 7231979448788838760480) (lf 3288719399) (lf 3288719399)) (lf 1761367) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 9371981937213971415130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 15571026014) (lf 105015642742935) (lf 105015642742935)) (lf 195720855199842) (lf 3391869)) (node (node (lf 18143888236557) (lf 7231979435594699227144) (lf 18143888236557) (lf 18143888236557)) (lf 14161600707) (lf 140203907735783) (lf 837761893560287256)) (node (node (lf 15369347241) (lf 6272586620770541846548) (lf 15369347241) (lf 15369347241)) (lf 114362968260804) (lf 17114710206) (lf 131951865233436))))) (node (node (node (node (node (lf 286725) (lf 102265856147496) (lf 286725) (lf 286725)) (node (lf 810742502202294404) (lf 6125039689778361270292) (lf 810742502202294404) (lf 810742502202294404)) (lf 1695823) (lf 3178761)) (node (node (lf 112710479093893) (lf 8634031089679745056822) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 972885282389524512) (lf 7449468971) (lf 7449468971)) (lf 119311441748167) (lf 3260747)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (lf 855784546461073558) (lf 127558718603460) (lf 3539325)) (node (node (lf 1279038238836817932) (lf 1044939576281907208) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1613893) (lf 140203773485287) (lf 1053941275965161496))) (node (node (node (lf 1335435) (lf 8633895976193365557292) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1044939577087213588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16040714439) (lf 3277079)) (node (node (lf 1695889) (lf 116560715481146) (lf 1695889) (lf 1695889)) (node (lf 3288703017) (lf 972886382572257322) (lf 3288703017) (lf 3288703017)) (lf 1558297154224275530) (lf 3359067)) (node (node (lf 84022336846697872777953286) (lf 891789699885613068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824091) (lf 131407143297191) (lf 139647305891864)) (node (node (lf 4228112411) (lf 7010429357724455305228) (lf 4228112411) (lf 4228112411)) (lf 8412670172895966150788) (lf 202317723713584) (lf 1008923970718318616))) (node (node (node (lf 1220741) (lf 7822257255745224917044) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 1044939577221431318) (lf 128104984289417) (lf 128104984289417)) (lf 1080987069898670224) (lf 3309863)) (node (node (lf 3288604689) (lf 8634085144969901506636) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 972885284402790462) (lf 1466419) (lf 1466419)) (lf 105785658228184424664121374) (lf 3506533)) (node (node (lf 1677910037) (lf 5534689829625983565832) (lf 1677910037) (lf 1677910037)) (lf 96114251522628260181950494) (lf 61030076604459) (lf 12214951990)) (node (node (lf 6509830169) (lf 6125039685380314759180) (lf 6509830169) (lf 6509830169)) (lf 5436383241) (lf 811091) (lf 8264898035527627112476))) (node (node (node (lf 92368171745412) (lf 125356405981236) (lf 92368171745412) (lf 92368171745412)) (node (lf 164929965760524) (lf 1044943975536443418) (lf 164929965760524) (lf 164929965760524)) (lf 46734814781461) (lf 3522875)) (node (node (lf 1812111379) (lf 119861129461846) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 1044949475913236548) (lf 1482931) (lf 1482931)) (lf 15772459235) (lf 3441009)) (node (node (lf 120409073885339) (lf 7305631303900850290696) (lf 120409073885339) (lf 120409073885339)) (lf 401441) (lf 69826572574823) (lf 15436177510)) (node (node (lf 11476983971) (lf 118756651810828) (lf 11476983971) (lf 11476983971)) (lf 8634058123378647646346) (lf 7986667575) (lf 8634031075386093895708)))) (node (node (node (node (lf 548875) (lf 8486484150990983086120) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 7231844334202947633172) (lf 1368103) (lf 1368103)) (lf 7449747535) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 119858981978166) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 972888580924456992) (lf 11879702699) (lf 11879702699)) (lf 118761685926086) (lf 3457357)) (node (node (lf 117108525670533) (lf 126459138850916) (lf 117108525670533) (lf 117108525670533)) (lf 434217) (lf 13208400242012121219110) (lf 3473791)) (node (node (lf 10805813403) (lf 1044943974328483848) (lf 10805813403) (lf 10805813403)) (lf 55531042086981) (lf 140203773485231) (lf 954863182198259736))) (node (node (node (lf 1597603) (lf 8412670155297269645356) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 127557845549076) (lf 26940786663433) (lf 26940786663433)) (lf 62128917192781) (lf 3244315)) (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (node (lf 7583703057) (lf 1071975469979385898) (lf 7583703057) (lf 7583703057)) (lf 14698561690) (lf 3277151)) (node (node (lf 84023517546408279781031942) (lf 855771897982861344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1532085) (lf 1071984270166769830) (lf 10470121500)) (node (node (lf 6375858207) (lf 7674512144379207122956) (lf 6375858207) (lf 6375858207)) (lf 98531217821735768159698950) (lf 132507191877809) (lf 14630469656))) (node (node (node (lf 188423) (lf 8633995059783214399540) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 6493974574551758274586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107603027) (lf 3309867)) (node (node (lf 10805715085) (lf 128656551526476) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 891817186132803646) (lf 12282405043) (lf 12282405043)) (lf 193520556818464) (lf 3457383)) (node (node (lf 18143619751945) (lf 7674512142180183867400) (lf 18143619751945) (lf 18143619751945)) (lf 140200551866527) (lf 131407411962059) (lf 1053944576715079738)) (node (node (lf 88521290514576) (lf 7231844329804901122060) (lf 88521290514576) (lf 88521290514576)) (lf 58829979623499) (lf 1859795) (lf 7527082315773431414812))) (node (node (node (lf 352267) (lf 131953475846196) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 6494019613846566944800) (lf 11611234445) (lf 11611234445)) (lf 119311307530437) (lf 3473729)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (node (lf 4228309031) (lf 118760544124998) (lf 4228309031) (lf 4228309031)) (lf 15504007363) (lf 3359091)) (node (node (lf 6862900449933387776138) (lf 1044923083607244808) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 5033730115) (lf 110621361578709332567638062) (lf 16107266160)) (node (node (lf 15235113123) (lf 5903633724897170210836) (lf 15235113123) (lf 15235113123)) (lf 1495239061920104516) (lf 1720444884563640414) (lf 8412724189696705167388)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 972868788909555732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6375989319) (lf 3244303)) (node (node (lf 385055) (lf 9371972910223507357750) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1044931881713664038) (lf 11745452199) (lf 11745452199)) (lf 123709622509781) (lf 3424597)) (node (node (lf 954848892909928580) (lf 128658296356966) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638576050203) (lf 128108608643271) (lf 100064886702104)) (node (node (lf 10805813389) (lf 127557845450760) (lf 10805813389) (lf 10805813389)) (lf 125908377247941) (lf 9372026984762366017710) (lf 12482723864))) (node (node (node (lf 1409392645) (lf 8634085127377715462188) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 6493974572352735019030) (lf 11342766217) (lf 11342766217)) (lf 132506252353743) (lf 3440925)) (node (node (lf 1695903) (lf 9371981919621785370682) (lf 1695903) (lf 1695903)) (node (lf 132503030833321) (lf 7674728336952530599984) (lf 132503030833321) (lf 132503030833321)) (lf 53332690034775) (lf 3408225)) (node (node (lf 118209782210711) (lf 118759067918384) (lf 118209782210711) (lf 118209782210711)) (lf 1482909) (lf 132506789404841) (lf 1080958477897957420)) (node (node (lf 10671579287) (lf 8781316788803793485836) (lf 10671579287) (lf 10671579287)) (lf 963883583311200390) (lf 1085498367650955440) (lf 15033171992))) (node (node (node (lf 1237127) (lf 116560312827956) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 972865490777276442) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14295916739) (lf 3178801)) (node (node (lf 11879456905) (lf 119860995244116) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 936853182406590526) (lf 12282388643) (lf 12282388643)) (lf 15101264032) (lf 3457387)) (node (node (lf 1269787) (lf 7010438362724686807048) (lf 1269787) (lf 1269787)) (lf 1144019321196298414) (lf 130857656139978) (lf 13691347020)) (node (node (lf 123156108132496) (lf 972874285930905612) (lf 123156108132496) (lf 123156108132496)) (lf 120410282221763) (lf 958565) (lf 98966515908636))) (node (node (node (lf 1400971) (lf 8486340043499488362550) (lf 1400971) (lf 1400971)) (node (lf 1417357) (lf 792721501656055840) (lf 1417357) (lf 1417357)) (lf 118761551708308) (lf 3227975)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 118760812560458) (lf 105015642841255) (lf 105015642841255)) (lf 8634112179769926238370) (lf 3187075)) (node (node (lf 8043618172539877081226) (lf 7305703361494888349704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14161584323) (lf 140203907735787) (lf 1035913683047514136)) (node (node (lf 15369347235) (lf 972859992816402452) (lf 15369347235) (lf 15369347235)) (lf 114912724082829) (lf 17114710206) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 8412526040109193527340) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 7305766418486741418004) (lf 127005875314855) (lf 127005875314855)) (lf 14027448519) (lf 3227925)) (node (node (lf 1187979) (lf 131953610063926) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 7674701312056231444522) (lf 16040452263) (lf 16040452263)) (lf 15034163414) (lf 3359063)) (node (node (lf 1237015) (lf 139653681234026) (lf 1237015) (lf 1237015)) (lf 1414162721943142426) (lf 128108608413863) (lf 123154631229464)) (node (node (lf 2214846491) (lf 5903624713299868942348) (lf 2214846491) (lf 2214846491)) (lf 1026937276964839618) (lf 9372022478413690945710) (lf 1026937269984591896))) (node (node (node (lf 13221568645) (lf 128654404042796) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 1044923084546768918) (lf 128104447402121) (lf 128104447402121)) (lf 132506252353681) (lf 3162407)) (node (node (lf 3288473613) (lf 8634031101774372962380) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 127557845778480) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 69825498701911) (lf 3375461)) (node (node (lf 963870386419851398) (lf 5460866824533992112136) (lf 963870386419851398) (lf 963870386419851398)) (lf 4228341815) (lf 128108541542568) (lf 12080701492)) (node (node (lf 2214830105) (lf 7010456379322219577356) (lf 2214830105) (lf 2214830105)) (lf 8486466157489704943750) (lf 958563) (lf 15435874328))) (node (node (node (lf 79790579942186610048679940) (lf 119858847760436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 7231979445490303877146) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14430134419) (lf 3359035)) (node (node (lf 14027202705) (lf 126458065109076) (lf 14027202705) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 1071984267414585406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6913040483) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 1044917586049024008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 9371806279240076607646) (lf 1071985919098699946) (lf 14630871130)) (node (node (lf 1368227) (lf 855760901323079692) (lf 1368227) (lf 1368227)) (lf 129207314768067) (lf 8523800663) (lf 102265050841116))) (node (node (node (lf 80999653353768227677749252) (lf 8633995060882726027318) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 972881983854592032) (lf 4228259887) (lf 4228259887)) (lf 52232641372183) (lf 3424585)) (node (node (lf 1220629) (lf 128657491050586) (lf 1220629) (lf 1220629)) (node (lf 104465887019174) (lf 130856380121182) (lf 104465887019174) (lf 104465887019174)) (lf 195720855199812) (lf 3416479)) (node (node (lf 15944730714125) (lf 7305766411889671651336) (lf 15944730714125) (lf 15944730714125)) (lf 15235342531) (lf 132507192058063) (lf 1008898681950502936)) (node (node (lf 12148088965) (lf 7010456383720266088468) (lf 12148088965) (lf 12148088965)) (lf 936861435992506508) (lf 3187075) (lf 139648446742556))))) (node (node (node (node (node (lf 548869) (lf 112161460944936) (lf 548869) (lf 548869)) (node (lf 1026915284316078212) (lf 6272613642368306118676) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 5436465227) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 116560447045686) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1044942876427452448) (lf 4228243495) (lf 4228243495)) (lf 119311441748119) (lf 3342667)) (node (node (lf 83417800140907063963435012) (lf 128657893703776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 450613) (lf 1892455) (lf 3359103)) (node (node (lf 1279039888305586188) (lf 972885280778911752) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 5704884293) (lf 131407411994831) (lf 12080021528))) (node (node (node (lf 1597579) (lf 100067101294636) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1044942875622146068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1712209) (lf 3293463)) (node (node (lf 1302667) (lf 9371900854828492554298) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 1044943976610185258) (lf 62125695672361) (lf 62125695672361)) (lf 1558297154224275482) (lf 3391835)) (node (node (lf 84023517438318590189256710) (lf 127552745021452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015911276699) (lf 1071984270166999238) (lf 756690508633669660)) (node (node (lf 6375596059) (lf 7231790286609372577804) (lf 6375596059) (lf 6375596059)) (lf 1026937276964839556) (lf 1657386792661942320) (lf 14362001432))) (node (node (node (lf 13221666949) (lf 102266661453876) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 1071975468637208598) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1080987069898653840) (lf 3326247)) (node (node (lf 5436088337) (lf 123158993305676) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1044942878440718398) (lf 3691421747) (lf 3691421747)) (lf 105785658223678075989245982) (lf 3359079)) (node (node (lf 18143619768329) (lf 5682263782215928414216) (lf 18143619768329) (lf 18143619768329)) (lf 105015911309471) (lf 1630363545429098570) (lf 1144014370239397942)) (node (node (lf 6509830161) (lf 6272613637970259607564) (lf 6509830161) (lf 6509830161)) (lf 180325276237892) (lf 811059) (lf 92369446043676))) (node (node (node (lf 92368641532038) (lf 8634112153373526245428) (lf 92368641532038) (lf 92368641532038)) (node (lf 11879686315) (lf 118757591334938) (lf 11879686315) (lf 11879686315)) (lf 1531287650685304900) (lf 3277119)) (node (node (lf 1812127763) (lf 9371927891819419615318) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 127557845942340) (lf 12148170901) (lf 12148170901)) (lf 15369789635) (lf 3457393)) (node (node (lf 120407194820755) (lf 7674566185375712411656) (lf 120407194820755) (lf 120407194820755)) (lf 175926021586976) (lf 69826438324327) (lf 1080992562758418538)) (node (node (lf 12013854883) (lf 127557845483532) (lf 12013854883) (lf 12013854883)) (lf 8634058124478159274122) (lf 3113076) (lf 116558702215196)))) (node (node (node (node (lf 286739) (lf 119858042454056) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 7305631310497920057364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5302214727) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 123157516910646) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 118757993988128) (lf 11879702695) (lf 11879702695)) (lf 118761685926038) (lf 3490125)) (node (node (lf 117110136348821) (lf 128658162139236) (lf 117110136348821) (lf 117110136348821)) (lf 434201) (lf 13208400238163494748198) (lf 3506559)) (node (node (lf 10537361557) (lf 1044946173351772168) (lf 10537361557) (lf 10537361557)) (lf 117111747289283) (lf 140203773452495) (lf 12214255640))) (node (node (node (lf 7158066364012550996100) (lf 116559775957036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1071975468502990868) (lf 2751782921) (lf 2751782921)) (lf 7584096337) (lf 3277083)) (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 972881984928333872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14698496154) (lf 3318163)) (node (node (lf 100615985488019) (lf 118757994176544) (lf 100615985488019) (lf 100615985488019)) (lf 1532077) (lf 1071983720075411622) (lf 1026913083346157608)) (node (node (lf 10805829787) (lf 972858892767887372) (lf 10805829787) (lf 10805829787)) (lf 118211393151171) (lf 132506789224625) (lf 1144034160575987736))) (node (node (node (lf 319495) (lf 112162266251316) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 7010483408616565243930) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6107619411) (lf 3391789)) (node (node (lf 11879456909) (lf 131955086458956) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1044943977952362558) (lf 12148170915) (lf 12148170915)) (lf 193520556703776) (lf 3359083)) (node (node (lf 2214797333) (lf 972858892499451912) (lf 2214797333) (lf 2214797333)) (lf 140200551833775) (lf 131407411962027) (lf 1080966174479351866)) (node (node (lf 1008894837821505680) (lf 7305631306099873546252) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 99740291233317385855918090) (lf 1859763) (lf 8043591149838238384156))) (node (node (node (lf 614411) (lf 139650057355316) (lf 614411) (lf 614411)) (node (lf 1450157) (lf 7305703374689027883040) (lf 1450157) (lf 1450157)) (lf 117112149942421) (lf 3522881)) (node (node (lf 14161191059) (lf 128657222615126) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 127557845958726) (lf 4228309015) (lf 4228309015)) (lf 15504007331) (lf 3506547)) (node (node (lf 8043492070650799079562) (lf 1044926382142177288) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5033746499) (lf 110621361578709332299202606) (lf 17046790270)) (node (node (lf 11611218083) (lf 7010438369321756573716) (lf 11611218083) (lf 11611218083)) (lf 1495237412451287052) (lf 1720444884563640382) (lf 8486511165991677591580)))) (node (node (node (node (lf 1138821) (lf 128654135607336) (lf 1138821) (lf 1138821)) (node (lf 100616656707747) (lf 972870987932844052) (lf 100616656707747) (lf 100616656707747)) (lf 7449731143) (lf 3260687)) (node (node (lf 647199) (lf 126456051843126) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 7305766428382346068006) (lf 12819226795) (lf 12819226795)) (lf 123159866687700) (lf 3473749)) (node (node (lf 954862087519248530) (lf 131956831289446) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414164371814629418) (lf 128108608643239) (lf 102263909990424)) (node (node (lf 10537312397) (lf 1071984263790706696) (lf 10537312397) (lf 10537312397)) (lf 117111747289221) (lf 8855513644349823500462) (lf 1144016568389681176))) (node (node (node (lf 9463472261) (lf 123156845821996) (lf 9463472261) (lf 9463472261)) (node (lf 15637749927) (lf 7010483406417541988374) (lf 15637749927) (lf 15637749927)) (lf 132506252353741) (lf 3473693)) (node (node (lf 1695919) (lf 128655343566906) (lf 1695919) (lf 1695919)) (node (lf 132503030800529) (lf 1044942877501194288) (lf 132503030800529) (lf 132503030800529)) (lf 53332690034767) (lf 3440993)) (node (node (lf 819742003734659206) (lf 118760007442494) (lf 819742003734659206) (lf 819742003734659206)) (lf 1417373) (lf 132506789388457) (lf 11543863340)) (node (node (lf 12819095707) (lf 5682272791614206427148) (lf 12819095707) (lf 12819095707)) (lf 1035941177349128326) (lf 132507124760752) (lf 1144037459110920216))) (node (node (node (lf 1368199) (lf 9371900851529957670964) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 6494019610548032061466) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14295916691) (lf 3424565)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1044949475510583358) (lf 12282388627) (lf 12282388627)) (lf 15101198496) (lf 3539307)) (node (node (lf 50031738724379) (lf 7674521149379438624776) (lf 50031738724379) (lf 50031738724379)) (lf 1144019321196298398) (lf 130857656139946) (lf 14228185172)) (node (node (lf 123156108116112) (lf 1044931879968833548) (lf 123156108116112) (lf 123156108116112)) (lf 129206375243971) (lf 958549) (lf 7527091322972686172188))) (node (node (node (lf 1663115) (lf 8633913996089433210934) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1044931881311010848) (lf 1433647) (lf 1433647)) (lf 117112082825364) (lf 3260743)) (node (node (lf 12013756563) (lf 125358956118106) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1071975472126869578) (lf 105015642841239) (lf 105015642841239)) (lf 1876069) (lf 3219847)) (node (node (lf 1286173) (lf 7674638242969750470664) (lf 1286173) (lf 1286173)) (lf 15235326147) (lf 132507192090831) (lf 1053928081825431576)) (node (node (lf 15369412771) (lf 1044917586854330388) (lf 15369412771) (lf 15369412771)) (lf 112713566560397) (lf 2089150) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 8633886968994110799916) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 7674701299961603538964) (lf 127005875298467) (lf 127005875298467)) (lf 16040730831) (lf 3162391)) (node (node (lf 1187975) (lf 139650191573046) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1044939578563608618) (lf 16040583343) (lf 16040583343)) (lf 15034163412) (lf 3408215)) (node (node (lf 30238650343447) (lf 139654083887216) (lf 30238650343447) (lf 30238650343447)) (lf 12819325107) (lf 131407143526599) (lf 125353654517784)) (node (node (lf 2214846487) (lf 6124985642184786214924) (lf 2214846487) (lf 2214846487)) (lf 954875284410613892) (lf 1974385) (lf 1053958868151468056))) (node (node (node (lf 10000375941) (lf 131952938975276) (lf 10000375941) (lf 10000375941)) (node (lf 11879653513) (lf 1044931880639922198) (lf 11879653513) (lf 11879653513)) (lf 1080987069898670284) (lf 3211559)) (node (node (lf 2214731785) (lf 116561923440716) (lf 2214731785) (lf 2214731785)) (node (lf 1080961229026328720) (lf 1071984266475061296) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332690001951) (lf 3391845)) (node (node (lf 7896026205551422750854) (lf 5682227753418909384712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8523341883) (lf 131957033582760) (lf 12080021515)) (node (node (lf 53328528777241) (lf 7231817308207136849932) (lf 53328528777241) (lf 53328528777241)) (lf 5436399685) (lf 958547) (lf 15704342552))) (node (node (node (lf 756683911430455428) (lf 9371927873127721943092) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 972881983451938842) (lf 1417261) (lf 1417261)) (lf 14698569923) (lf 3391803)) (node (node (lf 7674638256168252833928) (lf 128657088397396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 972886384317087812) (lf 1482805) (lf 1482805)) (lf 7181475939) (lf 3342703)) (node (node (lf 120407194837147) (lf 5903651732698609958920) (lf 120407194837147) (lf 120407194837147)) (lf 516145) (lf 1957999) (lf 15033524320)) (node (node (lf 1400995) (lf 1044939576550342668) (lf 1400995) (lf 1400995)) (lf 8043708269824413548682) (lf 8523800631) (lf 112160655638556))) (node (node (node (lf 81000834017446539126980612) (lf 112162400469046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1044939577892519968) (lf 7449485359) (lf 7449485359)) (lf 12618104422856248672326) (lf 3490121)) (node (node (lf 29139004497941) (lf 131956025983066) (lf 29139004497941) (lf 29139004497941)) (lf 104465887019158) (lf 15638241507) (lf 3441021)) (node (node (lf 18143888187405) (lf 7674701293364533772296) (lf 18143888187405) (lf 18143888187405)) (lf 14161633475) (lf 132507192058031) (lf 11274616856)) (node (node (lf 15369412777) (lf 7231817312605183361044) (lf 15369412777) (lf 15369412777)) (lf 114362968260748) (lf 3252619) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p22296 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119a27cc5d509f113ee2ea84fa8d831bcc36546a18de61a8233ec6f30cf91aee37986c08d131bf437d46718dfa1a22327c6fd0c9d18ce37e86328c3b1bc430e46118dea1842337c6710cdd199633886648cb719c432d46538ce2194a31dc6710c751ae635d86b88d471aec35146998d761a62347c6bb0d1d19fe35d867e8c731aec31c46d58dd21b52366c6e90d991a36374868c8d871ba436146cf8e121b3a363c7090d8d19a633486de8d6319a435846af8d5e1b72356c6db0d59179e38285e68e031c0c2f346fb8df6179a37cc6f90bcd1bfe38085e68ddf1bfc2f345cb8dde172a5bdc04f16f52e36073804d17192ede02b8bb696ab01d45aa4b5180ea2d425a9c07516a52d2603a8b48964b016459243df80ee0f7a047c071011d022e038808a961f015c587422380ae088a1f0c07707c10f9603b83e4844f015c113422580ae089212ec07504b9095603a825484af01d412b425980ea096258cc0751631096e03a825a876f01641db413780aa04da09ec055027904fe02a813e80cf014c033408980e20222043c071010d0236038808c8277015409d413980aa04e20b7c07302dd05b6039816c82e701cc0b943b980b20ee21ddc05907750ed602c83b496770de459d4be181ae2cca582c03d03ad032e02b8b04806f00dc065806097bf0a7c5d54b87836201545c34bdd89e200ba328c6e90ca12f6e066807104ea021a5ecc01f00560eda1dec05907792e661168b9897af11642584bd58aea17e25ccc0c117312f4e178860a8d0f19a434340638076018a5e8c1b101712f3e0ee82068c9319241284b1b80ea2c6a5e4c03d1651185e0278bc88137185c04d46738c5619ca5e6c36f17852e3e5c7809a96f70a045bd48fb81ba2f2a37bc3ab11f51a0637b8680979701d414680b887c701dc1f14bc985da08525c8c5eb098d049e04d8b91024d2f1e24a839e87cf01dc1f34bc585e6182a30dc61b01352f0e2a283d08c23184404d4b7f96fe08425ccc14b0c152e162d782c08c8b028405985eb0ade167c160460b8096182c3578645041e003c0028b848c17012c305862717312e3e5c782128ccf1b6c3334bc18b5e0af25dfc25f05711936357864c977b0a4c2ce467b8cd219ea309c61301352eee14985b09773028415c424d862a09325d1c44f096a129a5b9c05716e51f960db879f85220d6232fc6fd0cbd09c603880cf04e22e8a3bbc77701fe040c3f247778f3e04143bb4bb7851e088a5dac55f0a5d2dce1478b728d4f1bf435346198c32026a349c6fd0d252ece10c82fc976306e418045f18bba12f42f84baf836e0d725d6c2cb06860c620c9c0cd032520c641984c110612eae20f80b8973b032c5ce4b8981a60732324c09b171219225a3c03b168d2ea60ed85090429190637886408c0f1bc43034b1d809a026c5c8812c8cbb1c2432e465581b613440ea460d8dee1832157c655055d1bb62e585e7163a1bb25d3c5f10e0f179c58e8706974b2c3435e4ba38082021a595c06d009e076c595824f0c7e2e8637b8648971f2e3c3204b9f809e2caa5cec071006e021a30ac615013519d637886749737191435786789657076c108462386de11f41d645ff80762caa2fec04d018208c40a5809b0c2218542fe85ff0c0a188c5ccc05d00060492599c03b16652e5e03b8b95883602e25bbcb7701352e4e37886229723188c5c7c6f10c292dde30b8b430249064e038819316ed187e37a861e96f3017404d8b790c0918be36d862e971b068c092463d8dea18f202fc05300bd18ae37b862a9717026c3158b898dee184a0b8c07302e12e1e07481368c4b189436d8642970b049402e8b838c3e1bd43024b7d80ea2df2300c6010c892e0638586d18dfa1b425bfc6450136180430c4b7d852e09620bac07302e92dee0ed820e82eb03c40ba4655813619545bcc6f50c212dde01f808696eb015c14d8b7383ba088a032c05300c92dc602b829b03ba0892373c5a50c07180c3734b6f807a2caa1abc07302e90d561ab80b306a92db62dc841f0b392dae2bd85f496d3079c0f485d296cf02042014b6582ae06025b1c5e1075611fa5b0c1e1005d2d7e2ef85f096bb132c34986fd0d692d6e31a86958de61a52352c7090d491a76384869c96b32d5c2e946578de6195a5abc029005613d25aac1ed0532095a5a9c29704a92d4614a8256969f0e541fd444787b20fea21fc43f014a111a5a6c5d70896119a5a5c01900560e7a5a4c1df04d609525a3c05304860192598c37916612d1603b842106f20f9a0e7c0a5016a073a33bc67716871b6c3124b41876e14542e94b3f815602c401744fd8baa13f459ec5e70d821bcc37f41e183c2078c2e94b3b80b210841da4b39907e0cbc45c4b3781de118a59ac5cd091d075e069806180a601820e8c1d701420742031c05301aa08fc0314b3380a6090c0314b3180ee10841ef4b2780ee0dcc5934b2f883a2cb602c8371076d2cae02980d700c52ca602980d700c12c9e1f9841b07bd2c9620e83b49647080c0fb802e96430f342528b1f8bce1a9458ec7090df12c6e14c82589633079412a46bf8dfa1afa58bc263162b179c32886e90e012c4e10e830096230f342544b0f8a4a2c12586c7090e0d2c2e22a8457005d2c2615485a8960f0b2c19e8316960b079414a8226960710a41e34b018552098a57fc42b085e231a1e3c3ab078d) (ReplayFast.packedGroup 6 0x33fe140821499fb06a40964b8786220c3c40048538be617dc24a8cdb09aa32b42698b8705ee1144246847318422cba3f1c6ff0daa151a355c6d50d551e7661883fe8f071e0c3ce877302061f8a3cec0ff020a1e723c1c7830fa204044294cfb80ae089401280b899f315ec2f94cf788a2174a67ac38b191933ce22c84ab18e6124a678c38909f111962e2846509f133be1ec840099db137427c83ed0d1e1b12637c505009231ba675c07b19d31bfc34683f099cf158c26f83a7874e151a252c4b9094933960a984ce97f301dc03a8bf899c71aec3724ce18bae0b2c1a1861c8cc31aec3304cdf990a13322f7cb0d0bdd172e2e5869908cd33761d08476936f27ec4e58315136d336e24a8c5c989f313c2f349b780e201cc4db89ca99b301dc038843707fd335e26f84fa99ab01dc03984ae93f701d44fd8cd502f605f45034cd593f601c403a89a102f2271a669c3cd094932ee226846893d701dc03989ea9463137c12583cd0a95196e32d869a93d7114c25849b799aa0bcc4f58a3102fe26da495ccd319761d4401180a7027e02a41a9892b0e892f5e28985d292571cb4165807700e624ac332831902ae2f5c3ae492b997a1d740ab80731256179a669ccd30ea133560388073149227e40bf89b899a70cf43a24cd18dfe180c2d146638daa198a667c6e70dfd333636184f893f701c403a80731376292c0bf89fa99971b542a44cc98496292a3a3c33d067e1d1a663c4e30ba533161258cc398761522383c7070bdd32d603b80751805272e0388073137b272c4de4a4f944205f44ed49cb996a282c0be89ca937b26f45274cc18cca0c6265fc44507fd32f603b807317ad32ee19a8745060e1d0265cc44d18b132de62b846693fb15d42db49bd93fa05fc4de4cb582f205ec4d24cb382fa27423a4c4b90e9132c614a81e504492e0e5c18124995f0a3c0ee8233044932b6228848e9957159c344870b19351876125861c83d707ac0f685d2995301b413c8618994f077411b8224994b104c1b785090759328e07381269943046c1f34c9f850e06b430a4c9d836e0ca40b64c9b8bb617ba64cc0d9192f06cc05c4c95884a0eea649c5af083a110a648c28d04ce2a560ef825492df25bc4bc822f152925be115823112dd323e1c584fc991b137c27c4c8b81b603344d6451f86fa17cc28f83b69913011408c4c878a4a089a642c6b90e01320e03a8297017132062ab8b44824f01340934c7f809200ba63ec4ed0ba531ee00d805e98e7108463942c3836e0ca414b835285770b0c05182ba9543092c2b18aa098f3137427d4c77889611a208dc459095903ae075816c822f046c00c81168c6718cc35a4c7588a611ca639c379076d0e9e27c86bb0da50e761ce801d074d16a637f86030b51193e32786e298e303440454c6f86e60e7a636c4b9099931ae229847498d30f646124c6789f217142334c6588a611da18dc33f0635318e229839508ed19c633886b498c31bfc36a854a98bf1734282804906ea0e7a62ec45108e9316e1ec84b098b311a462bc6990e013156272855498a70f642554c518c721c02627c63b0309313614b83589897043423b4c4989d2139c0174c4788a612aa622cc4309ad16062f985830b0202e4621843d09ad310e0e581c90171310614f8596987f0e141fd4c3d836e17da61dc6d50dfd30e632e86308307070c0c14c378846165a5d7c29706522eba33cc04f0cf219d430086150016084261ac071019a02e2619c04301110d1618a834498630f8c1f38373080530be026847d0c4619dc09649e389d615524f0c9e30a122782616c2930b5a30ae20f8596985306d4078816c978309045e04c2785de049260ac0d5007a3052612c4590955062607581af031205b2611c16d02e203e42554bdd89e62f72610c51f0ba5307e27a85d2983b0df41bd85d28c9301b414183150c91306e384839e983310741db4c1788a211ca60ac24500bd304e2c085f2982310941db4b8581ba2e12607c055037202e2606c58b0be5302e2cf856a9813005c02f4c0789ca1412602c3370571300e2ba855896830a040ed806d009e185430c86410c9a2d02600c29305712ffe1768b7a97a301545e84bfd89ba13e25fdc4a102b92fe6275855a97ef15dc05c4bdf837201545ef4bf58a0e0eda5f9c70907452fc600c80608c3b2fb418b460f86e20ed2083c4e50ab501f603e81070c3a183a5f7c2f117192fb632e86f897d70dc41cf4be9805a0e825f3c1e1040d2f9623e812c97c70bac1a94bdb86e20ef25a0c07f168209425e6c1e104152f0e1aa8ba986a60a7c2f9466f8cde179a5c8c195010d2e3e59e84f896ff1a8c2e54b4185d60c4c1a94b2b81a20fe404541d78076075a384c37706ea174a382c05d17062e32381c7070bd91bf638086b909951bee01d80608deb01040ca8bda8c8b106432246f3809e2dfa378c04f171d1ba602c8b40807300e4030424d80da093236fc06f17851b760378bcc8db710645c846cb80a22ea2311c4110c45083e1408b2a80bb012c02e407f809e083a034c06900fd093e036824e82b701ac0ad415d80d6057203ec06900f90eb602883ac842b013c10a4211809e0842109c04f042504b6026812c82530134094412b809a04aa092c04d02490f3e03783ce85c71764171446b8bae11aa234c5d708d10946036825087a301bc1e844678bae)) (q (ReplayFast.packedGroup 6 0x1d863b0881d10470cc43fc481d8ec2372c19887f48ec320746c6868b103a175c6e487611ad9207e21b84d68ec3372c08285d707a601dc1e586ef0bce1bfc34a863b0daa0c344898b8f0ec2204c486881f0a6a087421b85b91a9a326426b481f920631dc6ae8dbd11d520763e8886a8fb310dc26947d7886e16c23e9c2b7056202e23e8cdcb10c91f36437856710d11a2e197881d1bae1a2c3e68db91b5d1f361978dd710aa1a2e40e83311b721a2c3e687d1060e1f623e8cdb906621fd46e783070fad1f362eb83310f9a1f4c6ec87d08d1720746dc832f0d16207c1e58823109a0c1c412807b1b892136183887c90470c1c448481f865e20743458db90796175c380868f103e373c6e0481f903e208c03d8dd090470c1c411481f860e21ea345ccf90796376c426881f10c6219c1c6807b09ba0fbc6e6868a9bb7213c6e78864903b207446f832f1bae20746ed4de1884e157c2db4ddd8082023a6edc8551b8f17646d388d89a8f0a842da4c4f9b8e1bba40ec331103a1fe41978331103a175c6d983cb1bb60e041f08423189e1ff46a387f69bb70cc440e87df1b9e1fd26e9c7cd1b9e1f4240ec32f103a175c1e5883d1ba623326e2c5d7071a3712680c37f1a0120761978dd71039351e37f86d5171d313e2988d46903b20741978ddb0bae1c0434c81051bba01ec6278ddf82aa12b422484689bbb175c6d388c89bb720ac6e788389bb30e34425481d865e20746ebc3811baa0f821c0c02d003a0e026eac0b7014a106c2118d790b6214dc15c4b8f89c2159c2a3484b89be2e3a40ec32f103a137c2eb86ef0d76213c1c684f8903b175c1e5884b103a374e03d87010d1e37461c383ee9b9f0e3426f85d7171d373635d84f89b97175c6e4c6ef0d7633d26e3c6bb19e13716380868f07dd0e061c083730a0a14dc1024dc3870213d26e0c30710fd36fe24f848c9b7b055408d4d79883635e26ddc46102d612b26dcc3490bed315e62b846a9b6f0b4c63e4db5897a337a6d9c37908420f82569cad315960efc5624db1884616726d7c307110d36b618387da9b571f5442e8da9838612e466f4da789be13ee59e84fa9b4b0a7c2db47e389be1f8a3d8c1c3037a1ec26d1c109005d368625a8cde9b3f17742608ba69b3b0f9c20d84029b3706fc6424d5180ee00bc0898d509b330c3c3dc4c4b872e312a6cbc6bb191936562ea88649aef35dc39e4d93836e0d626c8c30f0f85363e21785a29a9f00846a74d8d861e1efa6a7c0b107cd318621182991b19152e63085bd0b7e152c35584a898c31be463086a51a9d363612e802d07cd362e0da80f102dd362626e82c69b0f31440c34d8589ba2e3a58fc42f1909129658f84a49b07176c2b285ec894b11342524d8188ce11fc1df84ca9aff11742e94d7d88ba04cc2494885860e22126bdc30d102d35e621185b69aef0c1c3a1466f8cde0d9a6bac3ab0a1535ce19f88ae9ae30e2c5a64d6f876a14ba6b6c307112535ae183889a9ad3175c42a4d678aca326a6b2c1af0399358e0d780b89ac3253c3da4d5f838632126aac5d51aa935760e181808c67070c26786330301356e0f2829504b92826504835f1415356608281c31421355e298859c9aab137c6304c4f8bae04146274649834a1922651c5db19452f4e1178bd299db0e246764c9f809e327a617c1ab185d0d161418344973309ec5cc403981ae00e24b3c42712cd2e7e5cf8aee9a0f069c6834c9381ba324a64cc29119312f0606e8bc0984f06a4613424d8506093236fc4130dbd1b7620786dc8db706b436d46cb850a1b2a311c0510c45350e0248d42990f0a746434d2f8a2e34ba693c2971a4d2d562a78b5496330a5458c4d5387c60f842298d5186e611da6a7c5c5095105960b28d3e9a9b0b4c17e4b91819a2e426a5c5cf0a5533fe2e8830096e708cc5b94cb381a2023252ac1db19fd293e5278a5e9387270c6598a54929f27b44ac8145129d35262f085dd1231259e1e189669a8f138c2934a83932a2a0c5774d4591ba0e344654d438482099c2818d4183be081a69fc453095934f62e987091a7713bc0174d3986e22c9269bc51918212d460f28b509a6b054c05f805c9a6717cc1ac4d3189e20f5c2aa4c0581b230140e64d0f803a0dcc68182cd1a1d16560ee82268b27164c05b85949a5f173411d8b69051e0892696c043010d34ae4a7814b13e90b1e16386ec9a2314246884d29889a119a642cc85099d349e1908b4885870bac16146778cee0eb2570c4630ba5270e0bf81791385259e57083c515d52596228847692c7258c4b383bf12c93496057809f04d20afa358c6b10c51348e1258b06994715942854bc5818208b413d8611024e1814001805c973f0f045734a8387862be2540c1db0de5294e1408b9e93832a041e18a8292bf0a1c5e249499292294c0be89ce929305fc0bc89c0928f187c09249418346328a49fc93f129224f40bd8946927f24fc4a0817d12bd24fe0bf8179127d34860e18a8a928b05244a2495392a605144a449ed82a605440a589ec9a3f0854312812c9a3b015c02a82cd0601346e271852a8413082468cc333040d2dfe2f08b7f16c5345e00d82229a2b09ec3794bd382962f4a689c25d065e095a688c2890421343e23981189a1b00f40324d0b967e0eda684c51d194d341e251815c9a0b068c073812c9a07116c680c3810ba5) (q (ReplayFast.packedGroup 6 0xc343bf47f1855216a23c1c07100ee02740558cbe8ed313842b0854885b71e1c185884285b30b6416d802e8d530c1c187878e8c67367420045b58df21a9458843ef86e60f821d3c21d09c614cc294434b879a0d2a192c52b0a520c7e21283b4858f10a4675419386e60f920b4c47f0d421aa20b2c16507de064c4358169032605942ec82c719f236e418f88ef11fa243c48a889b089e17946c4431f98260c7a163c19302ca0cc448e85d911fa1fe46d48906830b070c26641699a8e0596163818508a612b40b48dbb02ca064c03b83a71a9e10dc26b8769064a073405180cd01b2100c2db83971a7a22442ce4185832621ac19782c70326059422984ad02aa16d42ec83cb030a23343fc8d511079061646287f1030a20d22dac193112218cc0c982c702ca0f4c2da8783070a13f44874783858e05946dd84530c6611dc201803f022516d62298395065e355c23b8403007e021c05180cf0b3a16d429b87828c670b1c22984ad032605941f9847701fa109c0aa89070c661fe23c1cd7b10d51d8643d85b08b8b0a3c2d9419383260fbc2e24657861e1eb22e2c1930796195c3b0832f0b8a36544328d6b0fc51d86197865710c2064c198886f0b8a36546d546578326195c19785c51b721d846b646578662195a36ac4ef0ba5195e3b0832f0cad1b3e26084b911d1195e2ec81930b8a23dc48989031b521fd2042c085072e100a265c42909950fbe19883ee8c6f0b4c67b43ef865e0fba18fc3e70bee0c7c68143ef977a135c3c183a7816a0fba1a6c6ef0cae1aec1718c9b09f1064e1d3834d074e0b1c22984ad02aa05941e5839508ee355c07e86cf0faa21a419784e1032621846ae86370daa2e3c2a38d6b10dd1b3e16383a7065e17641ca8d5702ca0f2c48287f709c21be43678b8f0a8e35ac3fe4905872a114c23b81930bb203f42568155079624146288d5c920b17646ab8c3b120a13842a38b811ad7157c2f94193886e135c0c984029aaf138c2988504874f0b1c0b2832f08a636ec2568169074e1d841638165065e114c6dd84ad02d236641d3c1550796365441088651aae35ac26f8437074e135a6b5c7d510ca365443086ef0e02070c35d8639030203f423b83851919355e3ea81551a9e213c4308d5180f61c0431c8182874f073406c80cd0b6e100c2af8385074d0616380807b0c721a3c0c24d4f87de0f840168021003a35421f7c0a50836073426b418587de061464dc38501fa11da5c0c90b171e24123e8c45300920e660228476858f0b1c1cc88de894b159c5c78b8119350e661cc8d470fa21d84252482385a60caa3e8c2c711b11296163885486972e3c5c08cb8858f0e646a38399094a33e46dc834b10d6175c4878915113623f426e85e3089a0b1a3abc44d0da7112c472434b86960e646a3434d865e375a1a5c7d1073212943698c131b72175c1e5834b0abe1d5a1a5c3e706e6353c03b85f906960d3405c843b0b6e033c20146d38732129460983e2894b1294369882298630e3440e48838716119a252c3991a8e0e6444184a4977b106c5de48838bae369c44181030f711f361c5881c894b0cbc25283990796355c21b84d70f0602dc05284231af216c42eb8865057214d43e687e28f070f9c3c18c309aaf1b4c1988dd2894b0e642528d47865e171265cc5670bb617b265bc44d10391bb610e8d4c894b1b4c1cc84a5196d0b8617086ec894b0f2c2eb8da7094932de19887fc98ef0c344074bbd886e0f8a369c6d3073221ac08285d7197223f2442c07b030d1b4e19783990b8a1b4c08285d707323724441c5d7197223da252c5d71206129447b4881819a021a42dcb4d1b611e0e00e8b908da7175c6e485d707320cbc37786950b8a05dc42d844d0f0611a22e2c3811baa0f9a1ccc3991b7217cc2af85c518ee2ef44428cf91b720c1c1e58883110213842f083ab0a8e1b4c360850a99330d342fb4c7790aa17161cc85c51123224443545c598ee0cc46dc8dad0be6157c1e581050bae1bbc37f86950daa151c2e2846898ef33e42f9855f0796175c37f86d50a8e13844344bbd82360c8c2fb48919b7235aa3abc7e31ad91cae15b85b88d1713842b38d7487331a2c448872b00ee36ec1ea83cb18ee176447188df0eae1bfc36a8b8f11ba138c2988505073200bc0f98bbc98ef1cac42a4bbd861a2022448c72b112221525ddc55f1a8d22466e388de8ec317646d3472b8d161d8419883d30e5610dc26984d7112231dc24d4b4d977616e243ec5370b7121ee5de85b890c70714642484d8d721a8c34c85dd10f51cae34587610662218c3fe85d71b760f5403b83cb0ff21cac38086ff0d321b545c787f709c614c4282838507322d3401787e905b2213243dc44b097a3602431c68b10c610dc26b81bb10f61a2c3b0817710c610dc1e984d7112221f463bc11b02d20732448c0a301b216e46ab85b690fb10dc42c844b103a0e1437a840290cf0b4c180486390ce1a2c3b085d7112221f41e589070dfe1b541838b8f111e2414169849f10c52246485887d838621ee08285d70bce1c0431d86991bbe0602433c68b0ec221bc43081c31b7621ac2eb83d500ee0f2c37f8cdf0daa12f45c7873d10b221a422c84e30a6214140f08399005d213624f884c90c721342718531167614141f985b900c62a0a426c459091a331c63948258166073240ec5d7196d) (ReplayFast.packedGroup 6 0xb6c6c8808b0542138c05842a1866234ac1508a7310ba21a4435834b109d0a862ec830f0f2a1ef465587be8117022c1988dff0a6e07cc00a8201031e02bc24a81c91b91022e6ff8537002a0cc40578201031e022c27182db016233dc6d781c98e460c3c3a040b1843a0c92057c0af1aed022e6ff8537002a022c19882db1b8e0adc15888e5016223d20c7c4e707261412045cdff040214dc0f984e50a0a022c0c78331157202bc0b18836831f00546ff808b13d614dc2728505072608040f98d7701df058c017408b866234aa00acdff0a6e07cc62f808b1aae2ec4100839f004e00545a5833105ba34f2045cdff0a6e03bc19882db015e2fac65b81c905420cc429b8c5f03e60ac404588e5031a2d2c41b84b082bf1eac557836514f9022e198853703e60adc158808b11ca057c5a58837031d072616d8dff0a6e03bc1988beb03920a862d985b91bb210d42ce82191ae907266ff8537196e03bc19882db18be0a8415b82b111ca0e7c1b881c9004e02bc6d580b9086a364426b81bb1a9231ba0e4c49b039103be6ff85371c3e371c6ff853718be387c19882b101de02bc4728b4b03e632dc41b83810956170a1c0cdff0a6e03bc158833118be02bc4728b4b03e632dc41b839f06e236fc2558d490d9e23b436940ef9bfe14dc65b8e1f0662317c0f98d7701de210c28284e70702234c70c48439696210c1cf43819c160e044698b3e90870b7438440ef9b3a03bc4214e1f9bfe14dc1988bea996f08046ff4c6f996e1a2419f866b06cd2396282823311c902c66ff82b1016a0d640f980b107260e6c0558daf167e372424e813305fd23d62ce88f48043173c17f4015802a00841cf41c9856213540e4835903922d2c1008233073e0c0c1b8848d0271057e0cc807302be06623c5c33f0f15057e0af80b9086a135a5f5c4e518de2ae25d8c53709c60874295820117d523d622085b091cb173c5d84119808e0462367c6cf11ca23d237ec4bd0df938761668c7c8637092c18d418f808e063c1cf83750961098e1258262894b0f342524d799c0a35e270dc39308aa11da1f2c5730aad0e061c083e49c0f17c442c4d2b9c0e32446954e19896201cc0174e17963214a241bc077106d385619f83189b5b36bc70942b9813a02a415c416382c636b2709c4590ba5382e1c083e09c0b02dc7024dd7851a0a4c2ab4d9d9b3a382a6e3cdd71bb216ca65bc8a51b8e32dc4554e11836a04e25dcc0b31771383e6f38e0d85220ae2600cdd91801382e4718cb71201381605282b89bdf077c12d4d2b957238142bb8d7918a922b66958151028a256243dc1b501e204da41bc373005d170e471887b121503be6a4883701de170c42e88ab1bde23f2077ce0b097222b41a180ee9c1722ac1a1888c9c1302dc12a4e0789ca155c2ad85771c0b0e041ef4d9d9b3a234243dc91d11a2119c48045c3906e12e44568ba70b86176c30e8914906f20ac419882f106e21ea127c545049d380e23b8cdb0ba2115c58581dd1bf538065ae8ab49087231c46b884311e92d766bf8b5c9ad31bd426b46d38da62e9a6a4c5d91ad123b66a488ec8da737b419f86d31b8e20726ffc335100537f66f382fc9bf70bf418081b9027137e62eb8c589bef0a7c2ce4df588fa25026f1c8bb067a227a55cc4e51bc6315255ac2cd0ba525de4bb8ab507822ae2469c4611be91b4e46986d29beb12ac25683e102c62cfa6ebc5b91bae16ca6f9cdaf0ba537c619f8def859218726f6c33f114937ae1808de981ea174a6f3c0a301420d62655c33f1955315e2eb8c569bcb211c125886a9bc7156c0ef8ddf8ab615e412a4dd5859e0b440174daf85aa3752057c057015e36ba595c0431655376e24385d29bb3028c052859c906f20dc25c88329baf107c2204dd585ae00ba6e9c29d04492f160278bc49ba310a426748e5897a23926e6c45d05ae174a6e5c44f09822d8a6e4cb0b005e042423a4dc7914a0e1c4504d9d870e238a246c48d0ba20bf25c3c8ab160e2232539c85d0982216241ac42b078d1eae1af836114e51e9619e87968f471e8c3d584c10f491ea63d784b50f51200e6ce8b8710690c26401830906161dfa401c78f0622200a370c6e1110d37161a0833f10f122b645288ab114221ec45640ef911a21fc443887b111d03b607680ef0ba537060d9835897630bf45d883589b7b07540cc464983b619226d8c33f1acd36be02a80ad06b20c0a6d6c461095936ae09a84929b5321b415588009b4f117c1f048ed8bb623b26cecb870f0d36466c8886e9b1315042934d8186e20ee26bdc4df0a8d35d637d82469adb15846ba4d51861e2152448c8910df1177e2ee85df11152c462c185f491a7113422788d2886310e421880b88d571aac5884d4f8b9a11541924d47861e1ed269dc5d31a5313b469d4d03871e11da675c45108ee01241d0802d040d1aa62e484a685b71aa416d46578cae2172665c1f103fa00ba65fc45b18f91b8618587a08bdf17bc3704c9b8cfe1b1261fc045179d1e8e25c84bd0f4530ee2178862977b1bfc26f8cca8d3b1a7437c4b8f983a0ef2336c5d51b4d180e301866c97030eac5774b5d88b62c8a483c45b0ba50f8e20d83e2920b0f2c61f48c58552333a448c6a5094d21ee1c3842916ba34a234bc38710391a3615485a488cf11341e683870852119c1f6868d0d2d210e1c38cb6906b)))) (q (q (ReplayFast.packedGroup 6 0x2662599c9b301a62cca571c363133903264da85a1081a03242838277016e11ec5718999009a06a468f899f052a268465486af0ade17ac4d84d1f83520134179800b0c2a2c74320800f0429002e004800b1a3d2b8e1d88ae29a2b01b40ed8d15045208b473cc067127939de0ed82f31ceb08543128d049ce726d4738c419136139be4cc82fb134937a60798de89cdb0f0c4d64e6b828e04de09b8998827f11ec23e813e9cd303dc2e9802b00520a6c2908227182235f2065c61f01960bac17d8999029604aa065c0cb1ccf146c4d94e658a86097206ac05301aa02e2731c3611349398603682830c29397e1e289a691f709ec14089a311f6268272ece571351378e1b0899c98ff1c2463f403180ae017401881dd006600bc38489a6960b2c144ce83bf1bc5396e5828c8a827f04fc4cc4c7b98f6029401683b71cb314744d94dc59b8a267272bc415136108f611e89b29cab0c4c1ae4e5384fa2692104c1dd04112c161e183bf127a2c144d34d17878624f25dccd1700bd09a61348bb89ca30db44e989a6950301b45404d358c221bcc30280051a69393e5f089b29c9b08b44d9893d1c962f844d64e4b93660f0c49e8b3301a635121f7c3f307dd349e13d86f303b6349c4d04b5b96b62662724c35f1349391e19883569bc7269c4d98c151b8b0d944d14d4586ca2672571c3b5147312244d7499186420cdc5a949879322261c1e18ae293230efc1e08990916b1e64187884e91630b2c30e4899916a0cf444c4895912a0cf4458487386820cfc439487586820cfc43a47a5890a174a3c8c7a50f171e2c3c8496992d2052c51c4c359b8a378a502cd4512190e9602483a493f70bfc4f6c1b701f5274e01e805e8f8b0dcc1d1477d8ae630d23b8c771038a06f43e247718efa070c3b848a781ee05b2444c889067a229a4a9cdd70af216ca4a2c9ed128a254a4c4c3c3077e26224ddc1c316c91cd6165833d0c39074e053809d03a51b4e3a785cd0da51ca6038807303321ca439a89fa8e9b092c03b807100ea01cc03d89d313760f340ab874c9387270c5024e45872a0462721c13905fd1f8e2ea87e29c83173c2934b07843a091a1f8c07b07e1280632e8b06939327240be8a4c938b05f44e24949929228023b3c0a9014e0d4a3a7c07700ea156a339c6230ce6341a39ac7350ece092c3a74e2f89d638ba71fcc7318320ffa619c45f0955041e03a8077020d1ede2978b3b0aa904a6071812887f30fe461947a98fce040c3ea47a38f461ea43db4e3d8a8214a271dc4eb1c7316142ab4e3786a204e271ac2fd060206e46f58cf7027138ce2ea884a9c630d2437641eb83d6095a717c5850a4d2fa600d8be89c5b00fc0474e2b872a11ca1a5c34b005d38a666d84951c4f011c2394cd3889e334a1f2c4eb07c9389621b83fa9c4715cc4f149b982fe05e44dc4ba5974a1f0a710c29904b9387e20e83ba94a3134c06d84d4939b175c34449bf937e05f40bc89cc937f26fc0bf8a50940328044d449f993f2267a502c9af140605ec5084a01941e05ec50049f993f205ec50249598292054c4ac4609845a182270cc027074138460f582549c1706dc1948c229bff07ac5a94dc7814202d422143ef88360fba6dec3cb095527c61e189f09b3b05b454bc019152d36561658318928b053c0dd89ed12892a5e01583a08fdf0bc454b47758fde07143ba4d7783ca0a541114d3d851e0b02695c0f11c212fc609e813b01422fc2687c42106f20ef2671c00d00261bca65bc4190ae132ae074813a994b06e409e4c6f8092082a102c21f040913b627683b10a5531862e684ac98bf17442474c4588560e242d18ce309f130d627585288aef15dc2ab470d841a0bf2366c6cd0e192e966b38ba518f12fae34486c897cb0b2c0c1833d0c622ef632e8318972b012441b4a758baa2ef2537c1af00e6036c5ca4259835e05b20c5c18b035e05b400f8c3483db096412a81ed0aa90fd60d58be48113034420d83f5011200741ef4a3594ea29bc23e8a34976313942ab4b9f8aea16ca5cdc5750be52e662ba855696ef0cec2fb4b6185920c6254bc2ef152d2d7e1e08ae48287197c18c4141828605044b64345834a0d125adc2f117312d362a88c60969717646ca4aaf86fe343a322c28b0c8929ce0268b76928314246528b9b04251826321860900ba001410848f580d62502472c03b16c1210e2ea86888f57011c5a581148e8306f40ca45918b2217d2234c0db17550f4e154836687030f4c2554195889a04042348b5b16c903be25c8b5e815f155c58c852e802b0cd419880af1bfe14dc00a80ef086e2d342d88cd9188a108c26b819507fd03be6ff8015040214dc0f9833101de0e540c785050b9a11dc0848119015e00ba08cc07100ee1002077c331015e37fc100853703e6046428285cd09ce0e0407786d380e601dc2584381802a04646ab8dff0a6e1414273838109ca127c31980370c5b2e7c4ca438198e630641fd41198a0204620b1c133091d04666ff81f3002a08041c8811902c60e022e1c21d073f04cc18043819bfe14dc0f98015093e08041c8811900460b6c6d78d911afe1b3c57d434b9b5e35fa08cc02f023201cc038809d014e36f216ec5d105fd0ac614e85b285430e54282408b8c5a2e4c6824015866e37fc29b81f3002a08040c78331015e022c4f580ee811737fc29b8015031e) (q (ReplayFast.packedGroup 6 0x3712490c9ad082e06940708921083626ac4d884a30bd6056c6af84c4847b08f468b452381e2266c13382fb134a03cc07a85d3026600ac2918e851a1e26d44d589b1096617ec25185eb12010b6629185d2850b0f4413bc3131cc9099e07a80f30052089c2e985171365095e13389b504ae399c12b8277194e26ca133c26704ae09dc014855f04fe268c14289e305673a5c112428584fe268c14589a50566099c12b8277005200441428227044608ec717835a850b099c14289a10aa609fc4d1855f056626a412b82d70ba61184657852705b224f45f08c1513590b661e089a7164e39b2159c26704ae0b644d58b05056626d2582c02b0052321c292854d05ae2c12159c02304ee007c00882d91356108405c825700520a1413f89a113462d4411182b304aa0cb416d4b5185b226ac2108267050a26842a9802b05ae3a3a16cc26704ae0f2c16c82d716a2269417d8b83136a09fc4d185551a5e26ca5c1c02b0a4a3a1422e8e6901f52d4616b826704ae00ac1458283136a2684292854f160b35fc74249d38a4a0eda16cc3cb04ce095c13b8029044e321c4f1426784ae0b644da82851342356c145826685b30b6420f84250b3b26b4190c56f13510b6612b8277003e008c014801101720b6412e89a104f2268c7338597056e089216cc02304ee007c00880b904ae00ac00c802905b20c8433982270b2e08942ce82b70692394c4d146738a42174a190c02b0626095c13b80e1005203d423080f913320f9c4cd89ab0642141c29289a90ce626c2411c32f16a20caa190c2270b3a0d24689882284af267c1438281134a2684190899f04f6268c008802304ee095c06a893d050e269400f89d3135a0a044d08289136a00ac014825d0a9e0d4c62682d71afe16147428e8084af267c14389a504ee004412b83590502268414382678642269212bc289136a0a044d0827b134609dc014858b04ce095a4e9c289136a004420f88fa83d3108c2a68ca083cf274c0f381e90f4a26ba4e9c02d07711dee144847d0a1239d211cc1a90c0e01340618e61134218140048611050e09f44cf89a3047224f43bd8e971961257e1b080d913391dee2928e80847308e47338cb0824b06a402680c30002000c0928b93195e0f0c4d48525136a103414586148c8b01b4061822f05da2dec3208c9f1361093e1498baa818f0a1412740c19cb2267a008c011127a028437d4011818226b40618645135200444cf80b5078a26bc4d389b3165a183c283851908f612244d889b5133204ac74d82891a3e23d44d281b71335030e06180c7054d19160608627935a15be1e18b0512790dae4d683c306d5030606089b286d739f449e40c181822f8449e412b882a04ac4d440c18022267c06089a5037206dc1b58999133615bc5a18bee8adf26cc06089a5136206dc0d9899d017e15bc4d4812b133601ac008899f009e066c313809a8257106420889b5025626aa313c011133e02cc140827b0c8915be06089a5036e266c03581b3133a02fc4d881b913320dac4d98011133e066c059841508fa2f146fa89a3050215bc4d040c1818226640d88de282570de469b40c19d3600444cf82f3050e066c060812b133a02fc5e940c18022267c3138601045e00444cf82f31366066c059895f16f60304322c9a1134615be1338bc086d706cc0dc899d028e266217cc25d07ce0c4c5fd42bd818a0304153c99d166624f2008c01103b308dc4d9412b836206bc4cc8b8d1335019e5998dc480b70eec4d44011802206c44ce81b91cc5004600881d91366019c09589b513320a9c02d89a8854f02cc63d82698a3a0892095c12b1d39087e0a5893c83b326645998149133904ae050801b00be00464cc893d002204ac4cc4011829626740d989a5136206bc4cd80b3002208941118e9d0a0e0bac4da8b8d08320a2c3138e8b0d5e03043224011933a06cc4d281af133600440f381e513420cac18a877a825704ac4da81dd1d3904ae49e8147017e066c7388e95025600040018a7304fe0a1473189a31d122682095c14700223a5405f819b025601740048b8282573a6c0258011033602fc74a870516f2266c14581b71349019e05080b31771004605080b3045204ac0088bb9045204ac00880671d062662095c229014239e474c80678452019c49e814b0021019e11480a100cd016e20b80a113a6269c17583bf135a0dac73e89a4802302cc4d98ca7136624f4025819b014202cc283851b0a3a26d44d48417002226640dc81b5036226944cd89b1133a0a2c2f5806b017e0f043098619134e2e84357856f0b3e016c1118d7703b22684126825f054e0af44d1405b815a029c10f82f9025e31fa008c9b30a3626d428e89a9082e24f474989b1135211f44da850703360bac09586290cf60eb402d800d002229cc13f8285134609a44d04e9d8166399c1124e9b82a626740d8814b13313a664cc81b102a62672322c64513453a36746899c9d2f08ec4d94e9585d63a4e05981dd04453a461b189a49d1f35fc1da4e8d86c6268a745c0e700d6066c1778a729d132dcc1a38c909d0f017c49e4e85884a0ef2741cb33133a0bec7314bd181b22f42740c3c3135139fe17d8e4896df2cb472f4677936608ec4d1436b8536035c599899d033e2dbc02f89a7003626c41b5822508fa141c33b812a982b30541df89a69cfb2ccc6f14e7b85de) (ReplayFast.packedGroup 6 0x267c078899b00d60934693419d82b626d473880f11336067412681cf1356056c4da81c10046007c00880c5017202ec028899f009e01ac12b80e1005600a404d86190c5e1abc1428a810ae226842a182f8849b09344d480c500562fd2142c0f113360674062824d135200ac2f48bf500a2267c02780f1133601ac12b8023003e004406280b90176026c31781cf1356070404889a501ea03cc070802b0de22a0417589a106ba0c4c0ae84a107ce09de2a985d2849b073c4d5815b136a0704011801f0022031405c80bb01222694028899f009e03c44cd806b01ea095c070802b0a12105c72d899d033a026c30c86f10cf21bcc31786af13620dac17580130a860eb42b884c10bd239540ae41cf82b626d40e08023003e004406280b9017601444cf804f01e2266c035825701c200a420981cf0bd209344d485091cb626740ce809b0c322a0431786af1362268468382770ae10936062802b076a073c2f4815b136a104c011801f0022031405c80bb00a2267c02780f1133601ac12b847b1362069c251809b0d5a131a0e7c15b136a104c011801f0022031405c80bb01222694028899f009e03c44cd806b04ae03840e7813306ba26c418981a71716341a0e7c1cf1352056c4da84130382008c00f8011018a02e405d8091134a01444cf80f11336095c070802b077a141c1a241cf82b626d4028899f0a120db20adc1c10046007c00880c5017202ec04889a500a2267c02780f1133601ac07a80f304ae00ac0ad83d10a86073c4d584b3049a174c2a7835b13420bac09981db16f618fc3208ba10d0218541288159050912ce07980f507a2073c4d5815b0a0e30841b689a887a3056c0628091134a03d407984151bed0db60e08023003e004406280b9017602444d28051133e03c44cd825701c2103c1a2c9b1009e01ac0d386f101360bac317835d0626341a0adc1c10046007c00880c5017202ec04889a500a2267c02780f1133601ac07a80f304ae038401580290bd2174c4d881a702b626ac20884a30136186430d862f0d5a18043438d07098e0c4c23d828504ba26845f18b7a850b150c27583d11d0a0dbc4d441c1818a03d4079802b1366070437489a88383008c00880c500a2267c72689a301aa099a0adc54d06d50316028899f038203141a289a8818b07041148051133e03140ad89a1080a029402780f1133601ac12b8421084a26c44d589b5034e128c30d86870dbe3944133c22f12790706028899f018a056c4d0840501222694078899b002207044d48421084a26c44d589b5034e15145a041c18c4e03140ad89a1080a029404889a500a2267c078899b04ae008c20e8bdf135226d44d88509034e2a02062c051133e03c407a8011018605dc4d6841d083626a42598345018a24f405f899d0caa26ba062c99b018626b420d89ab1362128c20e89b5018a2f8429640c59666267406289a3133e030c4d6841d1352142411f880c82b703c44cd815b034b069c4d8415b8032056c210841b135226b405283c300c224f20adc0f1133601ac12b840500a2267c027809b0c5e186c343815b01c200a44d581a504ba0c4c68389b0834b26ac202806b04ae013c30d86870a8631540d284a313610696202802b00320f441e7836d07d20e844d3415b880a03840148425084626a44d889ab0946341c1b78284812301444cf804f01e2266c035825701c200a40d2809102ee07043178267080a1094211861b135226c44d586870946341c1b7831502b60f42133c09101ea03cc133841597ae26ca133c09102ee03c44cd8051133e00ac07980f5049a070431780e1005226c413389ab1a0e0c544d08d130a9e174a133c99b04ce0dae25683e684cf013c2a185510c922682126c9b1082a10444d489ab03d33a140f485d2838302440bb80f113360694028899f009e01ac07a80f304ae00ac04d81c11361073e2a685d2838310544d48c21182105de00f8023002202ec06180b9083e26b2048c0f113360694028899f04ae038400f8023005200444da824d0176030c05c89ad083a106c4d489b1135614242f584a301221b643428cb70dba056e2a18d131341024606189ad1362106c4d584a3012218bc356815b098a05dc26481c1039e2672126c9b501e2266c0d28051133e013c0358257049a39c430c86150c0219d4133847b147226a428483ad0026185a133c0f1133601ac12b81a500a2267c0278e710c321abc300802b1362099c28483b91351099e2f58051133e095c0148cb70a86344c4d08a5505d6099a1a2ce4d045e268c031893c84cf03c44cd8051133e03cc12b80291a2626841768266849b141c4da80f113360694028899f009e03d40798257003200a42e984eb09c6344c4d081db062a0d14126825f1ce22a041148206868b01ac12b80e10c962e84317861302ba105c20984a113522d144d54267834a0cec027806b04920c5452a832b10ee190c32086670c2a15a41a240518022099c17d89a500a208741af8361134630144ce40518a4626a413382fb134a04cc078899b01ea007c011801100a202ec06180b9135a106c20f89ab096626d44d885fb094617ac37b88e680a3148c4d4826705f626941b580f11336099c17d89a50a4626a4014822500a226d400f8023002211a46f1405180a206940358257003e008c0088417013618bc356823d135a248405c8c8b01ba))) (q (ReplayFast.packedGroup 6 0x26740d08091127a01444cc80550019026e11d8cfa812303541228c0880a3004405f8bd311f60a0469289a0801b00340838538809b01341e089a8809b0a3c13489b2803f264464e401386ae266a006c0dd049d002e04889a91cae26c4014800b133e003414d805105d6088c00982bd0ced004e04d899b001a014417580290016267c14d822701f203dc33980c1134201b42838223002626640d58091135211f4026825701c2007c093861b047a19ec4d6862313560524537899c818317cc5d740518016267c006829b002626640d58091135211f404d899b01f203dc12b80e100a22c74036806f134226ac19482771ab5014601482bd018203144d1400d8016267c01489a500a2003415e89a3051e0304062c507056500364d2809113520384009899900a20fd4314867b1726002c4cf81ab08fa026c4cd80f7009a095c0148b1d1cc200344d083ad052a141c17f8226801707040d189a3012226a40b089b50a1203140098999035611f412b80e10182002c58e40c5812226a4009899901c20a3414889a1134a0bcc06283f482c3068c4d18013133206ac04889a908fa026c4cd825701c200441498177034a2c740e782eb05e626744d280d906a605840e641a58136266c015802900da01bc4d081a51355073e0d189a3052605dc0098999035602444d4847d04ae038411541a3802626640d58091135211f412b80e1057a068c49e8b33133a087c4da81cf0457052409341cf805201b403789a11356073c2a88e20843f0af40098999035602444d4847d04ae07a62848e4d01e5073e04d899b06523a420d1c2bd03450696211855104ba05ac1f341a38026266412b815b83562f4a079c67919c60eb204dc0f302b626d404d899f002626640d18257004600441498177034a03545e9893c834b056c4da80911352107c31340f38026266404d899f05e202444d48e5713460af4079415b8136267c0098999034602444d482570a12105c0f4821f13460af40ad81cf127a0bcc0d289a4843f07a404889a90136267c0098999051a0a444d089a503b60bcc3bd89b083d302444d4809b133e1424009899903d20bc406041e98026266404d899f05e2073a060c0911352004c4cc80e1003e008c00880bb018602e44d6841b136230bc4d5409b8052030404d82bd13460a3c159409b83d2004c4cc809b0536269417780f2813701ac00989990346095c02680c103d2026c5a1809113520384014824d044d07a60488e5c8183055404889a9005207a414d821f0456268c060822305d6395c0098999034601ac12b80e114e617f40a482a68183055400980911cce08dc060422b805208ac74b8bb6845701ac00989990346095c0aa81e90536087c0268091135208ac4d6840901362d0c070824d85d60fd44d8422b82aa07a414d80910026007c011801101ba093c060823b1709087e28380911352004c4cc80e1003e008c01480110176030c15e8177017226b44d180c1083608ec5db89b113560bac61741e9802600a44d981e9057a268c11d8bb705ae0bfa0f4c9a51366146c4da8051039f02444d4841701e702444d48013133201ac0d180e104ae2c7423e89b08183390429385cd01f5024607980910181070600982f11331069614882971346268415e822d15010246009899905e202420cec22f133d04b64d28c83134103ce01583b701220bac0098999005202dc11380f185e2267a048c0911362004c4cc8405035610744d680c301c2095c21089ab00de29cc052801900c2087a048c01901e226b40488b291279024604889a300560ed422e847b076e004c4cc80e1136206ac0968b4302960af428380131332095c304899f05b2149407b89b51336106447a409181e226b400f80230022024406e824f1ce503c64d880c300560edc28383b508ba11ec009899904ae03840d5840b163a01ac005899b133e03dc16c409180262664070802b01220a3c148828d133e26944d083b5076e11ec2838cfd018b189452a40918026266412b80e10056007c01180110172035405d80d9127a26740a3819f14e601ac4cd80f701f20312028c0131cf5013e21089b1094626aa009c25701c200ac07880f301ea266c03580510122004c4da8293053e0a6414e89a3134a26844cf82bd062a013c0d2819d135226c40f489ab1a0e10445c5419d80a2004c4da829313460a744cf822b053e269414c89a117fe014400989b5053a267c02780f113360a7c4d2829913420c540ed829313460af404880b700d6095c070802b0c7e19045d0862b0c2a09440ae840f0a8606720d2c013136a03d407984148027014400989a305220a3414789a51342267c0d2863f0382141c1768a548383069431f80510026268c147899f0522269414689a1038226a417686ca8383014405b8bd8834b03c44cd80510026268c14889a5051a268418a828f133e076c04880b704ae03840158ba10c5609440ae85430a8a067625083e71355004e0288013133e0a6c724401380a2028c00c8013045208b47434013857a26c420c801282b7392c72789ac8027024402780f1133601ac12b86150cea1864300801102b626a42848d110de2004c17583ad08f604f20adc051016e03d4079802b018b1ba44d9409181e206944cd405181e2266c0d28023003e004406280b9033a2674645815b136a2f444d1840d038202ec04889a500a2) (q (ReplayFast.packedGroup 6 0xf1410a89a70786141c59689a880b3001c06e89ad00ce24f4036815b1341004e006820d06050036003801301ba26b40068067127a26bc2448e80802700340098067127a001c1e18090809f257c003400d8016004409c40078016004400689b10356266409c800d027e001c009ca391351003600689ad00ce24f472f8013134201d400689ad00a2001c4d48059013602fc4cf827b00ce24f415e804b00220dc4027861500de26ac2108c830172269414c80c101922cea060c007135201bc4d584211659013e00989a100ea00344d680071352016404d8011009e0edc64180b9076a269414c80c8809f190402880071352019c49e809b017e267c11682bd084226ac037804f0772141c0798d271349013e033893d0096026c15e8051017e267c13d8007135210844d5806f0c2618ac11680b70026268400880c1134a030c2f4835b189a0bac189832900fe266c007804f02b9030e04d80bf133e09ec15e8067127a012c0288007135210844d5806f0c3619a4116800d135a10944da85a1055e097c05b8013134215b44d78543090a07aa009c00d135a014400389a9013602fc4cf827b00ce24f411682bd009600440ed8a811952141c32686af078a269c1b88c7318220edc4d589b5016e15142d082510ada0cfc5a089a4801b003400389a9083a0164033893d013602fc4cf822d057a004408f80f1190626840098507165e269c01980d50d06181c320805d01862dea06ac007135210740098507076e0da406a89ab136a004402c811f01e2320c4d0800b0dbe12844d881a1034e26744cd818d02dd004e06a89ab136a001c4d4841d0022016408f80f1190626842a280bf133e076c028809b04f6019c49e822d0016294c31f864717421a0433482510ad60c4c2cf844307d20f3c25081590025047e06a89ab00de001c4d4841d00a2016404d80bf133e09ec033893d045a0af4008811f150203cc096411f813602fc4cf827b057a03544d5806f00ce24f40258051000e26a411680110a0e2cbc70f89a7135e00cc2448b791332051c32a899c81e7014404d80bf133e09ec033893d045a0af400580110de20bac179813681e326940d689b081ab001c4d48c730a0e03544d2800713522cec028809b057a02fc4cf827b08f6347c51c899881ab001c4d48379083a014402c809b017e267c15e8011190626845928c730a0e34544d78489027d025e03383c5127901464d8840b0832031c4d6400780160044003809700a1001e0058011000e0bac09b8007017e03c2061c2eb0016004408f8136800f03542b789ad00ce24f404d80bf133e09ec1168127001a26d41e089a70426191c3348007018625044d5841b07de03cc2a18c0a8187002c008847b0242030a003c0bf133e15bc4d6812700ce24f404d822d04f6084c31e86050c8e19ec06a82bd0016004402e8007075a11ec09c813f933206ac4d840d580160044028c05101aa11ec09c41278a12031a06ace570ade26b404d80bf133e09ec15e81e9018f00344da4051813602fc4cf806700a1030e09c8998817f02fc14d89a501830d7c04d40bf80ae004405f89ad172e26ac06180c11351030e05f89ad00ae004420e80b9004e26cc28e8c18818326c405f89ad0136002c00889b3001a26d406180c1035604da061c27f06de103c03782bd00ce24f4025800b0022185433a80c30c460eb44cc8e7f027d030e2838ca6817f26cc68483208137268c4d980bf0186267c147851d0135030e033893d045e049c4d689a3017e01640618067127a00440b089a114a618fc5d080c701aa26ac03b80b905260a444da89a5081a191206ac1611342268c0618a530c7e2e8406380d5024e26b405f80591366019c49e80110796101c32289a5052202e439885150a3215744da85450e65031e0ed80d5134602fc05b8421084a26ac4da8bbf018d058609389ad134626cc033893d02b7350c72f40d581aa268a093c9a31366090400889b3017e1074093899f00b22f2c4d081db0b5e00344da80c305820aec148825f134a056c31f864317421ab406389ab167611ec63989b50a2a320425086db1361056e033815b1279049e11d828f0a3a33ea05fc9b30b3a16bc05f899f047634f205fc9b30b3a16bc09389a900ce24f405f89ab01e60f044d340f387e6110a05fc59d136616bc0938067127a03cc05f899d088a13444d740f380de167400689b5051226a420b89b30b5e049c061800b002204ac22289af09a226c44ce81a10de203cc175813e82b708bc529412b80ce099a093c9a901aa02dc4d98067127a2e1473640d5848226ca061c067127a03544cf80c3135214244da800d1cd9030e4d98507018626b46498b2f18e61002061c067127a03544cf85070186049c21289b1136a0a241e289a706e20ee44d7848902b62662093c067127a141c5b740e19cd6267206ac9b304760a3c06a8b85135903562838321051e026a062cb690449019e0318066818306ac0d68e6e813726cc11d81e704d101564d9851b195d003600689b3084e0154048cc8b1b8901564d785ab083e11144d184d11a8901465ad893c801b26cc2d5841f00220374006850717c2146c28c893d133e26a40258443088a08bc4d784d11362267409581a1017e0f044d383f31356014403789991a6a015447d400d802226cc20f80dd0526026c4cf8c2d0b5626bc22284d11362) (ReplayFast.packedGroup 6 0xbc622c848e8567116415984ac85df211c187879485db351c43042d981f634a214ac1c305290ace22c82b3066e0cbc6148cf3092609fc19b832f1852229c0db8303043a0b0e199880285832fb45d642bd867a3652159c33305b50a9e4e686b50bae0e1c2148c57099e05fc67442958bb2337a146ca13028228f2145c8a716b205b2143c7d5061e1de2142c2d906090a0621b85b884f711642f9811b04f612ac2118c290a3e124a13fc2d9060109f62fb81b701c10636235865b031909ee22c811b0bee174c0db88a684ef33cc614811a84d321cc44a42679aba30e419f8b6084cb1ee4187886481ef03dc0b9425d889e130423f42578bbe179444f4169889e05a466940db8d9e2402004c0db0011094e1ea8c32847700a411d40df85f6037a002c0dd000909462f488ec836b11447144175836a05d2127c0d107f109361668b5c80a7014c47242458bae172a11ec2d71bd508ee00c88d284730dc41bd847680b3261c02c8ade8463173c064422d821a0424694422b86461f92111cc9b1605087e1d4820d09190646258819107fd08561ca818f0a0a173427484771896368a109c5650339084610c821d0b2d07ae0ab889083d30d7c37340918bae02420f3c1b702e1002620f800883cb175426e8c4e83bf010c5c841db89ba142a02cc05915d1076622987d117cd073e22184d283830ba408b4181820a06020d6c1ad122e159c48d41ad8ac6159448a41ab9232247c2b0891c83530f640b841a780f62c5413241a58b0a278a0d1c2fd1c6e0c02023c4eb09de097201fc3d90956118408a8047007e33ba0d0c4dd1b061b34651419f8ab6155414c859a833b17bc2d1418d85920b8a062c2ff06020a6c06241778536089a0b0c157037a0cf45b28c391b29056e1668e0082b30e2c633413f8062173462d4137867e17c2096cbdd0ab504ae2298c52824f163c2f941258e16048632f86a70d520c6208fc4ab02e5040e60e83b481e7006c014811481e3028c41240e1975217da06fc1b905360d4a06cc24b0ed103562a48663062d032e6288b64819330741dc40c788c2117c59140c38d9e242a060c02d04aa096c14c8d30817f0f6460140bb80520064103406580760192058c45108aa02c204fc57917ed026e1cb847681330cb41ac4097859a138c700409585520f4c30185a4812710ac66840918202316203fc02b003a044a037c06f0fc203fc428406f8202040c3e7406d8eee1e12035c06b13e605444ab406b828a052c4a6406788ee126a02ec05d1476052c4b5405d82a605244ad405b8756144202cc987078a262a02bc9231b0d015602b809080a325644b4404f88a238aa026c5610b45012e24e8474806700bc279825300630f642ad401f837a0aa45388a790a8a29b2009c3fb00231004007c0d1010d003636785ec8017173c17e4009853e325a003c78b06821e42002c2930b5a0afa001c5930b36108c2ad400180020bac0048011133d000603380050002001c00189a301be09fc06340038012267c003809f013a019c49e800b000626945b981dd04660bd40074003800e03744d68009133e000c006899900ce24f4002899d028e000404c809501760a2c09289b500ba181411c89468013000413d82870502268c4d289a10012266c1948c90801300344cc82f100020a044d0800704f6268c0018067127a00144ce814701761c1401989a71a8626ca001c067127a06740008003134a09f414589a300aa26d2002c001000e03644d1827b04fa267c4d280050007000c0044005800e322c033893d01b2268c740800104fa269413c89a104fe26d413d899f012a00344cc80070176029404e8067127a002c2928b0f05ea2e3c0a5847b0062032c302400180a20002001c00703ba08a404f809d00ce24f400582f518fe08c44d3804d13450006003809f013a019c49e800b000200144cf80030452002417a823113460774007c091009a269a004c22916e9000e006899900ce24f40a58009000200144cf800f001a266400380bb00ce24f40258b79000629cc1758010801f002c036806b1342266c0f2801e800b019c49e800d1332052c0958001001e0014004c00d027d001600489a3025600344cc800701760294033893d009618545bc8bc50c82001423d82110756141c02d400f801a266400380bb00ce24f4036806b012626844cd82c30c1500260068999000e02ec033893d01b226740cf8bd2800300344cc800701760294033893d009626940d480011346037406c89ad133a051c037899f05e601644d940018026019c49e8001045a013c0ee899e8003001c05d8067127a012c0068999134a06a400086150c822e4c30886050026029400489a700de267c17986f100fe026c283800f078633f44d4847b17b501be009801183ba001c05181d904450026033893d00660042000c013134a00344cc8007013e019c49e800b00da01bc0008009134226ac0ef8b95134e013c00886050c3e052c613407f85e601fa027c0070146019c49e8229045a088c4cf4011800e02ec033893d001600441e2805d19160382009c9a5000e027c0058013133e013c036806f134226ac0f28097172a269a04bc00700ce24f404b89a301ba0f144d64097800e025c6458ae28137001c4d68c8b01ba3a32027c00d133206a4033893d05d6013c2fe89a28123077463f405980b218545398641001e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ca1e9c35b03e2332c27882ac87a316342fa43cf8b0a17ca1e3c38f08e50ef60748138875b37a409c437f89c235b21bdc95d02a628f21bcc14b029225b21b7c44b1bf10db60ff853886d314fc2824367889a02421b1c3c115110d7e2cb85f286bb1374666435b86ba34741ad435d8e860c2c390435b8e7a0c3c39043578fde29021a6c5cd18a50d2e2ea8d8486430c844c98b5f15d50d160c28adc86532a4c1178970864f15542ad82991c210c864b3898913190c661d58af2862f05ac19c431595ba2b442a28a9e86270d442fb430d950e298c0bc8a26860f01cc6b141999c8e066217ccae715de0efc57c42eb831a26f211ac23500c90266053809885b329dc4eb817b14b50b0e15282ab107d0b062ea85d711b10af658584768567241c1a542af947a29141b18a3e855b174c151c46108be00ba142c33d0fb909e61bf8e1c84df173416c426b90320aa43ff426788de2cda004c5f709aa0024269425f887a16da107c7c1061e21b20edc3ab129106b60a58145129506ae4f7815112a906361b0833b06be2724504418796322df417e416588c203ea072c1b7064e229a05ec165188d01f627883dd0ab900d601a80bd04c203940be807c815b229c07b80ad04a637520c2c1ad0355060621b85b907fe033c082c3ff1a5a0fea07fc4dd19e101e622784b516fd01b61d585e10d7a1b14363867f03b637841e34069866e0ccc143806d01fe351c15980ff00f231dc159832f00f222ac07f8069020a063203cc18102aa03fc034810503860cbc12f8157041e1a6c349863b0d6a061c183807910f237442678c6d030a2284213842f11760d3c1a88d3307fe100c59c857518260a12107c06901fe041465d4181865e0acc07f81c300d204140c086350d2a083c65d88ab04ce2402107c32f056603fc0e18069020a060431a86950c6219745bb8b61197622aa034c2b301fe1764197806911aa22940ab820f17da2d82107c32f067637b42fb88e280d30b0c19982db041e070c0368337056603fc034832f03a209d418787ad0f7a055c135845101fa11dc1c280ff04de07ec52687b906be137427c866116c109ae0ab89bb04ce18c43e1865d16ee2d82107c333065e0bba0c2c1c318da17dc45d418384ea038a0a1c1bf032904860ab82bc81ff0acc1998337065e1f5442e884702ae03fc0908333066e01b407f87d5030a2182090c6a7094e16fc34440ff86660acc42e806d10c212e443785f70be60cec2af80ff0dc604846c7886c82430ccc03682b310ba218425c886f0bee0cec19b87d5038601a443480ff0cd60d9c2f9855f097612dc197884702ae1cfc39d825f0b3e15d443584e1100608a40fd8b4b0e02330c31c8279030602f415740ff86660cbc42383370faa055c32f83190b821a22034c06d05660ccc197832101fe218442e88470386055c09084b7097612e443785f719f217cc19d855f0b0a21ac034866f06ce17040a1866a80d30ccc436832f108e055c0e1873f0e76097c6d482ad054607ec3098b4b10ca183438080cb0fc618e41e68183006a01a2090c333065e03fc4238321056621740ab806d10c2083c09081858d6a0612107c84706760cfc2fb886e81ff03fc03682b306420ccc19782ef061e1eb43da81571376099c318865d062506360fd88f70716063207fc33706660bd4190806d01fe1ed40e185d9066e0acc2838333065e097c22881d10f5a1e54164815705b60c34401827503f6087413587b91492292c10784df06990a6e2178d9a850b0dcc6504283836617da13ac17301f200ac07b81711b1602d46d581b7050a0eda0f7cdaf005e13cc67b41bb802e38620cdc157058105760d980e082530d641488da481cf272c39640e38b9e173409980fa811716244f1408985ba0a6c67f406f83de07e4017406d866e0ccc18b806d19b606d408980e9195901b61998337022e0c8418b82f909aa0c8c0d9806d04ea293a036c32f062e06ec17c84d3066e135419180b5036206cc19982b3064201bc0458b3518be124408b85e9000e0bac182890713a6038c57e8a2b02fa2794044826d15ea1554554854500d9038e159847b066e17ac5178a4702fa038c09489e90c420224136862b15ee2ab418a8d0681172cd462f84910bd2299c52f85eb000e29ac182890713a501be26a83230362045c0378a33028a280a037c4d5064606c424881b30336134c08b847b0116055c037833f1441022e1948a2113ea0a0c073815d0682022a194c0ff02022112141ca2b13ea17ac2518a2f14522d345988b4507ae022450b8e3f0506141c2928e77142906ee190831709920acc23d833706660cbc0dd82f909aa0c8c0cd81b1036617dc62f832901fe32b408b8a03144227d451588bb067a055c68286b109850ca63d7879702ae297c17f879083770c8418b82b3066e0ccc19784d5064606ec0d881b30bee317c59a885f0f1221240ca8cf710ad0c8e52881cd09a90c5e19b8333050e0c5c199849505660cdc1978323061e0bd43d087ad0f2a32ec16481570d22197470a4317892a0acc199832f06420c8c1948105068a17dc19d830f0f5a0c5c3ca43458f8622ec3a0890086530c3c3d0432390aa211c42e87410f0d0c8619b8333050d0c5e65d82c902ae2ef434843138592055c18c8b771b210be619b8a511aca135217ac2f50f52040407f885485eb1e843bc81050f0d) (q (ReplayFast.packedGroup 6 0x30e36780c301b612d44794681907e246c45c889d11c2338448f4487890e0c022a1c4950a2a1c242a1467f8baa032a1fecbf90cf5033606683fc8337066c44d4471854e2422146c321051a2a0a21dcaff119e10a448442f3831e1062146c4710f5505361c682f31379051e146814d028e27da219c5b90b6610ec219829f17be27b405c465f8cfe197c1e083c5159119fe561897b07862b0233dc4eb0cf119d60fb84e30cf105ee4a4893f078226fc000867502f627fa33ccd7f024a00ba33bc3c507862aca33aca0d0782283a335c4eb19ed19a61fd8c730641199e5738af9078a26522a2caf515fa1514554414182822572310c1f70a061882331c9c30ef102be2b980ae84af2b9c31682571329198626883208cbf25f41df897e8cb713f43dc464d88860c8231ec8930fb6223c31e889c8abb2cec2ae45779676325462a43df8aee0f7a0cdc91d121e1fe445b819b11f9192e47b84c111d519264188840833717540cd455d992a1572323cd410c8519162eb81a68007000c2ab429985320952321c5570ab201dc1ea437b91be0e1c466437986f20dea194cae7132a18b41e28e1f15f10456015801d0229095e1e28b2515f108be12b822f06522a6c2a28a988c8325cc1df89748c7f05440a589f084af263c4b88545132d06763d387c304ae158c0ce463d885e17546cd41238246224a31dcca50bed18d640383cd101d18c6451824b105906fe3f387a111ae06fc4978b1e8c5f1e9c47481bf0fd118ae125882e8c5312142128cf683eb38941f384b7103d034672283951c3618cc02082bd03ea021c05280d107ce2d3a313c3131b7217cc205842307c2103c015816c87f31afc36883f9191918961298424894f31f4253848c853b0a742fa462382ae3852310c2030579187e07285d28c370e4420c461989c633da084c10d02121212300c8db01fe22f220fc5f30c02107c2e2404d885e01322f6cc73184906c609e81b109ad085610a85ec84bb177412e4375886e100a133c37504cd08ee015823a8723139c1c8461788aa340a30ac02b155d09362e6824c842b391410a437f8bc20dfa262c7b10ee607143f640eb959e26141e08ac6816b311c1f080b501d634fa072c5d101ca12b2141c5f717860a0c262456d816a15b2309c45708aa1082251c45119b606d408584a28c23129c2b5409981520262306c2cd043a0c040998cbf084118262e88d030c11182e229827d095918261678519013611120aec15d0bed181e15f85f88c0b04ec655845708e907ae22784c103d5180e01583e08c0317dc62085f28bfb107c2cc45fb90ea22622fcc595048d0e364fc89b9138a2922158c24705621652122c38d048917b621b8395050209c420140e581ca17da025c417009517ae2d98b730b6234e4296421b8146086c6ba43b38afa0ecc29645e983ba08922d2c23d0b4903b607681148bcb03d417f45df89c6346c1b8832488bb11740b145cf869e2c422a8c3930aa1172e22b85c88b4b16942e4c20103e600ba2a8c4e3073615422e2c4b709ad10d621e8435181d16d62728dcc8b5f32c46e98556818b04cc062457f844a374c2e245298afe088429445ad8eea06f40e187b28b4b0dc428245a3873612121c8c3910a09168620c84e702b5167621d84330171164621e85b88b1f112c61845898fae10dc42d81808b0f2d5c6e644cd86c213322c0c02d003a081a2b8cd2b060515be228849283db07b42ac456d98ca367469f456b882e174a2b4c4530ba5154e0ab85b48aa3105c2464047852e011a257c0bb08c5117e22f846107c20964257451982221462116c5cd045a11d2208c2d31a9a10444114543836a150a2a4ce2708e9150e1d08c1689171734245852a8a4f0f2c623445b88a6116a241cbcf068504761d4811d0905148e26f8cc48a3f1e7c1234519821600ba048c44b0121116e3e88bcc868708f46fd412588b6128a077c34301de12e40ab81248a2b125460b451189722e9a284c5870b1202e202bc1c300f6015a283ca97057910160ab844f080913e624e8c6a880b1aac51841a58b0a13ac20281a489d30e1427e44d383fa07c4264c41708e9131e07d809b005d0b6615482d8898b371c26b44c38a36144c71a44bb8bf206cc69944b7814a02d40e644b3869e16421adc1b9092502c62e680b0811b033c04642bd86b60af2183c35b060d0ab61ad82ac85470d6c151426f86b609ba159c35b056507be1ad81ee80df0d6c037422d86b608b210ac35b042912c61ad87d2825b0d6c096409786b6025a063c35b018d129e1ad8d2889470d6c69d409f86b6027a250c35b18fd123e1ad8b94891b0d6c6f9448586b63122234c35b08d111fe1ad8836849b0d6c126447d86b6380a23dc35b1b59056e1ad815a88d70d6c6e4444d86b61602222c35b1ba910c61ad8430884b0d6c6d7442186b6332a20ec35b188510661ad8b2281730d6c05c402f86b600ba20bc35b1615105612085b6882713c448344119a560bfa207c4ad1b4e12ba05fc57507b202fc0f6829717a9103616584df04960352205cc23095d10261258d54880f32141b285a8815f13ac0574405967602ba1fcc9051af50fd62e4861c87d313ac2c2855c86970e341a54033871e0e5c019439987360e62018c3d90062382c257416b8b9a12ac2a685f280670d6c1d08c5b02d600ca1eac35b17b900261ad8cd50012) (ReplayFast.packedGroup 6 0x744098894506821efa0a4c32d186a0d5419a82e901ce157206bc48f01ae1cca0a2c145029e05244f741459416051451b412588ee07c40fe86dc81af13cc2a7408b89b61afa003c08b065a07fc12d800705ca07f40ff81f101160cb4199819f17e60d5461a853908ca035c075400783fe022c196825b000e0ba466d808b065a0ccc0f881fd03360b940ff83350d021b74092854f03ae2e7437d8bf11792028407d81a907fd075e2fc813d01f6314c0b8419b857a1d0c2b54125864e000c1f9837c81df32345fe87ba8117022c1998335065a07fc0fe80ef0582075c09283850746094c1a0819a824b0cb419a8333011607fc07781d703fa049400941d785820e1c27e861c824b001c196808b186a0d540ce812501af035c37d4125865a0d54003808b186a067407783331bde0b940fe81ff03e20ba42b58335024a0a8c0eb83fd16760f6a0ebc11b185206ac2498c210de5049620d8b4507c60f9c21c802b024a0f020cec4651b6635a420140ef83fa07c4174832d0666001c045856b057a03bc0eb8bc909ad03be1968335000e022c199856b05d207c40fe861308ea0af466d8c3506aa03bc213824f09a2067413483ef90f61b9a077c32d066a001c04583330ad60ba40f881ff03fa0b9430983ef057a336c0778a97047335a41ff40ef85d207f40f882bd070a07fc1968421027608e407743ef857a0e1466d8c3506aa0f2c1f7837308fe2cec0c9856d0b32131c0b385fb09ae2e2403545fb8f721f043df8ce70f85166643d8d3e8adb0dcc1f785c507cd15ae05480ab0b311576309847684d3052c26886ca833b06743df408b800e0cb41aa833317f213ac0ff826903e207f4172808b0cf62cec61a83fd01820e8c23283db88720f0624d83db0df60f021fecc35073a0d541c383db89362b12134cbf909d609a21bec0f109ad022e275808b152a156a08fc89306161ee2003c33303fe047c1968335000d0c6e3fc87dd0f960c6c3fe4007800e0dee185863c868b22bc12588388683212c30e411f865a047c1a081ff05d20cd461a83550a7228940e88705029e29fa1a0c2e503fa07fc0f8832d06aa0ccc1fe84eb05320f641a283410e2d0d163c1826985ca07f40f8856a823f0cb419a833303fe0df417481f103fa0b946ee811f04b7096c2fd826884b7164c1aa8344823f0ccc196825b06aa0cd461a837b01ce105c15e819307422a5c08f83db024a1c521bec33303fe10fc0fe81f105d20cb41aa856d0d021d0c61a819f06f911963908464833f07b40cf84f10ab91d0e36e84768d030e8454b847f09e21cca2b6c1ff05ca07f40f882e9065a0d545fc83fd09d630d43a182bd152e11fc2ad808b16910f0e50e8a1f0786252a1a0c269191e0d0201ccb9d0072100a0dfc1d1191e06fa2a7c3d50a9e01d43214193832615b46a9437b86f61a023a1c4970e851d1e0bf87788e870e741d7c38715890df629c839d08c9067e63981ed06fa0ebc0cf473d8f7e1e643dc8dcf0f411cee39d88a0835b307459f8b8e835706b40d546db8db6192456d45998b321cf239fc30b11350c5603b807506aa1dac61a83148e7b01d41aa876b0e6e1d443b7876d186a2a8239dc87f1056348c46646cf9c662452315c8df0c562292232cacf0d9e2b5a1ebc6ff18ae20743618464806f00dc24f8a82818303041eb4733833e02dc0014687814602942cd454f8b260f542a780a90d0d1cc634484fd0e161c6a392c4f10d610a4e14982be8e43090c32f452d80b2090c17c40058a5a001412343dd87ba0e0a216c8d711c210b445f471d93062b341e18ad4868b14e41a24717892e030c56c43878e2e0e1c46c461d986a18722c7c6ef1b2e163a38dc8af1222244c6d8890c8c031bbc33684fd0d760e2c300434191120cfc1a088708bf71b642fd458f91be23342c788ee8c3b22bc449890f05961872318cc79191a24521bdc39d087e2bfc5618a9d06f61c5c1c386308533156c14c8554870f0e1c1c588c88e2f0e241c588be8c3b22bc30e8838882b10542d84715818624e45308a2313ba05f43f487fd1b3e1faa1edc6170d2612ac1ed8d5281cf074c07347058f821ef45d287b88def23cc47180910ff91bce3df87950f821e0455087c28dbf074436f46f1837a1ab2374c30b11391b9e4de86ac8dbf1754262892c8dbb17343a784168db72a7c558826113bd1b6626e86be80bb0d544f5805c8d9f0efc56346af861621fa2fcc0b30d5e14e42fc463f812a1f7a0a5ca4302962602077c355186a196c035c1ad00d618fc4aa405d9256074407786cb00ba1d1c3a587490ea503be38a871d0e4a1c5c38880ef0e351b363c087950f1e1efc49b88b0812b228443f81611185001e00387bf0f021de43e087c30f6a158c0e180948d971b2c0a9814912a91b2e51b814b12c11afe2ea84fa83db0edc6088c73016e07b22b9c53507ca13ac2b98e168d63377c2aa46af8166028415f46ad86161f6a1e0c98107822b2a355c51b0aad15761dd8e090ab91aa666b8c7912291a9e3df87790f4e1eb43ca87b90f3210143c0469b84a63354017400384aa000a349c3dd0955065647087c10ff623fc0ca88b886b717441ad42138bb6084a348c74f05651a1e2788643167e166a1ebc3d70ab51a1663c87b8833b06743e043678fee1ef446e836711f11a0e47c8cbb11b9036e3fd88e111fe22e43e081431211))) (q (ReplayFast.packedGroup 6 0x2e6c04a81ff0a72089a04ac16b01290abe31783ab0b59053639687230ea21d8c3ae81bd0cfd025617481ff012a03ee16086ef0d7604c463c8366812b0254252833317360df46ee81fd03fe07c41b6831301f6027439687370eda0afc0e682d881f7141c1ab40958666157404a8b9b1bba07c425281770c7603ec04e80a701521d9c3968745057e07340a682ae812b37740ff82c10dde1aec2f186ad012a1b822aec1ff0c0903ee0fe81f10666184c07d8356853b047c14e86bf070a13743b2855c8c0b2e6c29c45e38d0a1ef2165c92b059515ce04e80a9057e15ca165c7670e5a1d444db8744848b1e3c3ca82cb04890a7627e811e848b1e3c3cc87bd0f4e1e842f184dd08960912113c49b0c0905de1138177053918161ce838715cd180e0ce87e90fe636843f5419f833e209a0a4c6af0d5a06744e88a1100f6052222fc4b708be103c255860304b1025608080010aaa01ec04a45fb8cc211e202bc7810f321de402b87b48247048c47545eb8fea224c47b8161115d064e0c98c64898b07442ea84c5126116662ea85e70dfe1994361873b19e203fc26f89148b2b246c71989108b2320f471988388327064c623457d96362df42fa4579922a23bc0368bfc8a9b127c4a7413b827615322b9c0a901561cb439187370ed61db42cb801e8ad71ba43e0455b8e5a1c8c3a8874502c21d722aac8290f02209c3e581611065153624c894e894b30f40b844898e122b8223fc587084111be66c82cd0626304c23284b1068308dc14042b7842e37ea0c0c11102160d0201ec46f007a0adc0c0446f810e033c0c043db843208cc5b683da88cb068c5ab83428873026415183c288370ff411b8233050207f416681f10d2217340168dbe881b0ebc060440b9bce021a0f3ccff01f6079c18143fd83fa07c4166869106020bf42788133013210821f7c09f0aad0f8e1d08a9708fe1c921eec2a307b90f6e11982370b6500862e683c300420e8e61484ac8233009c1d1811881830f54060802e8787364c25643c189ea33da1d7c0a701321d3c09c8020871f094c27a8e1286fb0d3c5d9436383e20a8c349842086bb0c4c191435787aa00bc68085550ab6163412a43558ba611dc1bb84f48307060c6e6434d93d6114c349802f18a62a5a1a0c26909ea00bc2e9846f02310c7e6238d01016906a60e281a884e3184c15e82710ba50c5622985690563370c255429993d615a4632827196ae1282134c38f1a02004a0efc9eb03bd097e1ea85d31c6a085c20b425b87b207c41a68298849f1374286424789d61eda11cc00f07f507b62fb83130be60d3c61b840a83bf07c40fe81d78546314a0b5c16b08a6187a018c16b006217da0d4c1bd0f91067e1858780833b06f40e287f28337243c464890d1226129447b41819bb2097a0bfcc73188d05e60e884c502a3258c4e083c506c5053e37b87c28297237c41788a51a46221a0a4c101105d051e33383210f4a126a0a0c56d047104c63dc88d911ee22bc3a087f481d711d462e8d4e815b051c0a0895080bb064c255403d886e100c3e28104805b31cc0f6801d805a1c92003c1190ab9001600381ff026200f421b8333000a007440f81df07fe0dcc0fe83a2807b0cb400282e903fe30d4098801d06aa0cd40e8849f144229f40a78779139605fc0bc89db14be010c0568bf2800b007400382e903fe04c41cb8617000a0cb41aa8333066a00f466d8cd9086e36040d88613088a174c0f184f5082a15e42a6859503020ffc12186f5186a25143c787bd0f4e0eac1ab403d865a001c17481ff003a0e140028355066a074402e803d056209c461a80eb0cb50176121832d05d207fc00e8385186a0cd40e8835500ba184c23a849d0cb605140758489049e0f0c0a8814f12c104c600e81ff03762fa454b82e5094103ae1f78144803b07fc00e40638df6018c2c8401d81d60ba40028007065a0d5419a8131186a00740a484371c4a31cc5694149986a0d541d7401d865a0cd41998007000a0ba40758131003a052421b8403173a19a20a4cc3506aa0e1c563401d865a0ccc00280eb066a001c1748131048630d41aa801d086e3894639865e803b30d41aa8387143625ec00e8151029227643bc84d102fa197c52e8c73035e308a00ec08d1966023c2db865f003a30420a4c9d9143629ec0a7874682630d540e8849f186a28845628a7d029e13143bc838b02f205fc3cd879317ca1e32075c2e9065a0d5419a855d00e601c404e80a7186a1cb40e689bc80d71bfc1ae86ce800b001c29a832d06660cd42b9800500d603ac0ff81fd073a0e8c1b9818081d70cb419a8333000e15cc002806b186a14d41aa82e901d608fc2c886fa81d707fc199832d0ae603ac21b819d07f503ae1c3873d12f6054450d406b986a0d5424f81d10d9a1bc453e4005865a001c61a853506aa04c407582e9007a336c199832d0ae614d419a81ff05ca17ac0028c6b0fb218140a586a6800b15f42af8cdb0a6a11b43078673000a06c403587b90f7e1e3c3c0840d0f2903ae098832d0666001c2b98c350a6a0d5428a82e90aba009c04e8315063e1bec0754131800e14d40a48131007b00f45e4872b00c104c60a482e9066a0cb41aa8333000e15cc61a80e70c2611d424e83850a6a07c40ff81fd05ca128433c8131033616cc2908246833714d411983b3096104c661a83550dbe) (q (ReplayFast.packedGroup 6 0x34e036849d03a211d40f88613014305dc165406d82d60134077816b009a10dc0d88cd903fe028405f84d71a7e311c07884b7035e12ec0c58189060e0f2c25883530abe100c069838500da06ac0c987e30af1028602682e9014104162f587b88143336421b800703e2105409e8575014215b4082416b866605aa14ecb87044e055c3ed423f90f20c2c3ca41df856600bc0608dc306ee004a0b5c04d02d6077c0ff823f18d2094c65e847e847f08fc14dc1ff01f506fe24f81be847f07fc0ef816b059a214c67b853909b6131435f87f50f72244414d890283bf05ac02681ff03be03ec12d81ec83bf07fc0f8816b059a013411f81df062908fe0ff816b059a01342528539019208fc27e838505d2001a11fc8af0fea243447b88eb02ae06761d58a64832b1fec3e081bd032905ae02681ff02d606740f881fd01f6094c65e8445047d06760b581ff10a614e426286ef0d760dec2f1416b83fe05ac2b5811f033a12640df419d82d607fc02681f1033a094c4f5851909f1067608f85d50d7e0a7426e80fd0b5a0b620b5c1ff02d6126c0048131191e1b820b5c1ff009a07c429c82b105d6094c0b584530a32311c1c0847707e6067426b42b183e201340ff853905620bac174813d8c26182409e42eb813a02a437d86068563028437d85f8827b185c09e8171098d09163fc88b711fa237c3a087be847f31a41c74217973615f20d9c5f30bee160c1a981b3103d03be24d87d880db1ee43de87a700da03ba0cec0f10b2e12ea026c3350099018611a8dfd00c10136196804c812b00140fe81f1059a0c0417f82190871002e180812f0015015e22989eb0d26042c210404d809a015c04a819b800a0b34709845903e207fc1588179800a32f40fe81f1059a0ff41e98219026610e417f4095812a013419981ff05820e1c1ce849b00ae08fc380868f02f2066c6f7858f028a2a8a0cdc1fd03e2126c369802d054614b42138dbd07d905e616088c907ae22fa04ac057009a001416680950216044418f89eb06c5025602b8453009a025423b81ff00b9015e174804d000a0ccc0fe81f1042e09d402b81ff073a0b341c3823f05d60ff40168691046a08dc07183d5064218b4396849f09a20c3202bc179009a001410b8333059a06ec13880fd1c5a07fc0cd85d50a86015c0ce82d909ba091216cc8b30fee032c47c4271859a07c40ff81fd04e105e60268005042e0b340ff80950a8633dc07e810b0222136c27884f307aa0e846858b3f013a1104030824502f1085e10b804d03fe0b640cd85d505f61a2412886c90712232c466868b11810bee46881e512310bae1c382d885cb08dc1ed42d980d6066e079819a857f14e449d8730851b17142cd428387be1ac210bc21703fe0a0a142c4fd01e50a0e098838709f908fe16086890dfe1cc438586c3140a31e438d400b8a3e002a10bc04d000a0b3404a815d821604441d7825e824b130438140f39ae6244a001c0f30006028c6eb8d7481e7085c10c8002812b0ccc0ff81f103fa04941f18680809b0ccc04a827b009a2e6c07981ff02ba0b0430040f381e60b3404a8cf709b6214c11f804d173603f40ff815d048b175438086ff0c721b0c67888c70fbe22844dd88c2847f0254228804d173607fc079814d859a04ee0f8835481e701345cd814c809b0a0c079809504ee04ec11f82cd19ee136c0ff815d0baa2cf43448cf10dc6233c46388cb009a233211fc09504ee03cc0a6c1ff0b320572079c23f027607fc04a82cd0826091467b827709e603cc07e814d0a3103ce0fe80f2850707fc09d8245873a10fc29c838715ca2bfc21687fb08e2233a11fc13b012a09dc0ff8539098a047c37c865d035a079446788c718761e6209dc41f012a0a0c0ff8853059a104c60683b71afa04ec21041ad91661fdc47c8121112d064e457833d11250576464890f115e1fd447b814502ae0f342a54149921e22bc4498735107105161a2890e82771d643b2875506961d8a08ac3dd005d03de27e86bf0712137446540f38b9a13c466e409581e6025431380f680af074402b40f785d20ccc07980f703a213e424c81ff023e09140a48b9d011e006409d40f781e6025422f84d503fe064c24d40f382ba051404a82cd01ee03cc08a8b370ba607fc27a40f7812a051419981bb02ba38b416680f703a2042c08881a3042e06b428c84171a021c241c184e70d4e067424e8a85125e2a3454589d10c060fac1df8d5f118d06ee3b5872d0ea21cdc3aa874d0eb905760a282cd066603dc0e8809503fe119411a86a7128a0bec2fb414581ee025419981d1033e07fc35386ad033a1abc03d8ddd1bde271c185889b049621e207bc1ff01f607fc04a82bf06661a9c07b8145059a119418980c9077a08dc11a828d087a07341bc414581ee03f40ff809506661a9c2aa85eb0c7e0e2431886c50c721ab40de888481ef07fc04a83330d4e03dc1668465062607c40fe8271019208dc11a8023037617ec09c837881ef0ccc04a81ff0d4e377416c80f70c7605744a2823f0df6028c0508353028a0bac14287da85b307f40f881ff012a0afc19986a700c60b6415e815d1256251216cc1f1152e06ec25040638486018a035c5d500d50afe19982e903fe025416c82cd062607c40fe8def04e201dc15f42d983fe02542cc811e857f02740e68572844f280437c409585ca) (ReplayFast.packedGroup 6 0x19e00282cd0ba6140403340a18156165a04ac333065a00141668b190afa02542e68342812b37fc1e88e1080ef14fc3168c190ccd01d629d83b9092e01d42ff82f880eb125c194406d83c2307a035c58d0b1602e2031c03b12dd01862eb82ab103a16a41e2897880af0aec3ff8817100a1f1c135880f0496055c52b4051849629d2026c0030a81012e29f861a808f318c068403f9012201c13587ff0c8a1f1a01ecd7907c1007e29e8575173e16c406e8e0d17a9003605d864680171f2c13187dc800f07dc101804a800b0c24001c32d000e00140018cbd0015000e19a8005059a000c10e830102ea001c09a82fd0666002c03a8077013a026439687370ea21c8c3ae83e9039a06f40ab8cc90ed5002e3068002800b0014003800b066a09ea005c333066a00f400f800b05ce003201ec00b01fa001400380030be6214c1e7855f03fe0cd42aa8105058201ac01f401f83fe000c00f80048017001400380030bee2f0c3b381b9036e002c168835b07621082005c00303e207f400540398116174a006c0fd000e000c228810b0222043c36a855b0c21002e1378678800f000c003800d0006002c00280c3059a087418082fd1bf605d40dc809900560cd407480f5075a0d6462684eb016e0a7c1b5849d09a61514122400b801a000c00581ff066a007e0988cf9037e036a005c003001a002c166821d0346008c085849d09a5002e19a800d003e07fc199803d023e175437c86a50bce19940cf823f0496002c691829d111e2e8c445401f80060ccc0d2400d801a000c003c007059a087418083431a563182006c00d0006001c166821d03fe0d0c19a813109b60b0427d400d800e0b34001821d06020cd46148d3f000e0cd400182cd043a0bf418081b903fe0ccc1a18dfb077a173427784eb008e008c00c84770a0e0e142b6800d1bce1e7c1ac8141039a0a7c21b801e801b087417e830103720df40938cf9181e00340678881173a2c1c261801f89fa16442ca87f5121e007c3dc4007866a00e40018005066607fc003804d19aa094c2fb80e1036e12b42308420809b0b040d285e70cca1bbc35d81490296013467a889b0ff2048447e404d8e021a646b888a8807f22dc44d87bf0ff2058447e40078006001431d803903fe0ccc0d2860b0afa01342ea803f070a001c07e810b0222156c2aa8051058a179c332803d047e092c14e831c80a3000c0f88610809b05143dc81231252052201cc333007100fe719803c8073000c00283cf00720cd401f4039824e00e201fc003000a07fc1e786a7047e0c2c00586ad104e21fc449889b080a222a01ec73f0f7d00e613e840e805b05441b289770cee1902001c32d0005003621883fe80070cd4001400b911a0c2c3d64003809a00e40028333059a002c006800303fe07c40fe85870232077a001c039000a003400580030666106c026400d85d200b4005804d000600e40028333059a07fc0f881fd058200f437c865d161a046417281d10932053c006869b05460e8c0b2830302aa059c1158433063604a412184271abe3582006c251048a0d9c2b3800c805b002c026800300720ccc0ff81f103fa0464016849b0fb2075c0e8849b01862bb41578a8e801700e4005803f0222042c026800503fe0ccc166818104d20094210403f80160444085804d007200140ff8003059a097c02b8cd90ede1d943a887630eba1d7c2ed833f0baa1442005c03f08a200e400282cd0336336c4b2800b03e20ff40c1827503a21284119807101321cb40c680e6807f0ba401c8005007e000c172804d03e207fc30b84f5059a0d0a01fc039000a0b340ae804d03fe001c0f881fd069a00e400281f103fa1b7423a804d000e0e141998003005a07fc166840d093a10dc031805103ce04bc09484fd007e244a028c233068100fe079864b0e39002e0ff814c80070ba4001803903fe002c16086ef0df21aec58686a90e35002e001803903fe06142c9804d000e0e1415f40038072000c1748005059a05e40f881fd0d2217342a780e300da05c2001c04d00720ccc001800b03fe0b0407e803f032a1bbc37c814f0d2a2c343418d830aca2314324400b809a0014199810b022207c420640038666013412d829b007207f40f8804d0dba000c62d8c290129000e01c800503e201340fe8333000e035c01181ff0a720e1436e8475059a127400180610016086458c823300da10c4146855907ee0142036c12f13f5014629c8359050a1b6a01cc33305d200e4166837d009a05ac0ff81f103fa01b402883130142161c0ef802707820462050c575196a167420a406d817e094c14c84f502320ab2028c03903fa05ac0ff82cd009a12945cd805100da125c5f980c90a5a003c3198d01080101b6077804c80a30b34064805104e201c43ad872d0eca074c0ed405183fe013421b846f0aea105201cc03904f60142035c523047d01460ff806d026202840358050814305ac10b808b173101b6174816b007201340d981d103fe11445cd813b059e0284304405185822294443862b044d00e6026805102d602fc01c81ff023e1b84035c38b00d5014601c81ff023e1b843ab87cc807305ac0ff806d023e013424e8039017e31d41c2806a8073034c655806d009a12740ff811f0baa074411f85e701e219941c2803900a21de43c781210f5903c62ea86ff0bce1b0c3328bfd0359)))) (q (q (ReplayFast.packedGroup 6 0x12a038c393073627ac212823b090a15a2030c9eb08a617cc2fb806109560d3c211841c80c317cc2fb84d7069e30aa02cccd50899015e05e8276809b127463a404b85ee124a023c5cd021211da01fc4e1198900de2288163006b0e6c1c98628805b007c632402b99b606d4228849502c6044a013c5751761007e03f80b480172cec0574009858609aa002c335065a002c67c8333000a0024005801f004e00ac0018c3e80570b342718619040603b2013c333003e000c0158bcf0092010405d8235004e00140058009059a0c4c2f985f702da148428d852501be12440a38655017d00ae0138005003e002c00482cd0006331c199844916320aec03b8235049a027405381cd0e52029c04e81cd0be617dc28d80df015a1c640308712804f002c00483330055007e199800b19f2007c004800b005600b400182bb00ca150424f896f0185007e0048003005a02ec002831302da046c00580270be637bc15d801f0a2601944b78056805b0024005802b000a0b34001820309c619d4076807300e2027405381cd005a127c4e18036805b0014005800909c6007e166801f06b900ae00282cd00061864228800f022200aa013c4eb0b0a38f2005c00301ae0ba4005401f9bb60c02005c333003e002401a827b004e2e6c0058130804f00240028035062600fc13d801f0006080c016809d039a017c01387230ea21d64396875d02861d7a013c02718260b342f987d909b2306c1db85ab0c5900fe01a8009000600fc2c08005059a17cc2ba848700d900fe00f849f001209ec001800900ca00d40fb8203000a0c4c0b8802d0046009c038809d19b2342c5e381cd02f600de38883110e4d00d600f8009006a09ec07d4035806a0014004803f005a00dc083841f0f0500fe1788cbd0266168201bc005001200b40838036806b007c0028009059a00d401f80fb1c2631a40f1838e807f000c01a8581003e0e9429d82bb007e0b0c1c38ab6806b001401a8008805b0b340164037800a0b340dd802d8b4200b40ad4035859a0bf4180834f0266376c2f985a109ca028200fc333003d00b6071813302e20d44182401f8012114400282cd19ee000c0f1801f040e00ae04d8cea803f00242288005059a33dc280847680130ba4004400f80062f9a004c32d06660022005c66d048900260048cf9000a007c2e680090b9e0b3400180dc80130024016801f012a0014166800305be0aec067800f0016094c230802b006e00d40398c2902da0d44182805500b100d60e88034806f000c002801f0b9a003c1668041090500ae007804c8017000c00f802d0012002c00780d30b9a115423c83970a822f3c192400f803e0024067804b0016033c04a801f0b9a002471c804700060014101806503a200b41668075005603e407a854d0ef2270c043800f014a0f9c08180370a060fea03ac095003e1734004800b1c72011c0028203059a118c244827904721004004400b819e074400182bb005a002c29d8a91157a0b0c3b8400b819e002400f800b00971e0c063400b803e17340048203019e01d40168095011e002c07c804b010e028c052835e8097000c15d836903a20b7c28180348017002c001804a811f007c00185cd03ee001416685af068501d600280cf03a2000c15d8009005a007c04a82cd05be114c22b847902e60e54686853d019200d45958a828017008c013846280130ccc03a8cf9001200b4001800b0b020e9402cc06501b5002e002801f001200b42e682cd00060d0c5e7804908f1002603a8cf9003e01d4004800b00060014101802d0b9a0b3421f806518360b341a185050a3a0162005c01f0406023c229845702e6115400481d1005a17340018419013a029c02f83ad1386253c388400980ea33e40708ddd012a01d471d8003057600b400484a500ae09141618a19126a275452c85e702fa194c00540e180ea33e4093802d003e115422b8419013a073a01acabd145a2aac5348a9113ce00d413081a881bb17a41a140d796e217da069c581095d033e0028313064600b624e833300ea007c01680cf0936000c2c08127000a12cc18985cd012a0b34229846d1c7207d403281030a820c941908bcf002e10c2067c003005a02ec2c08075003e025400280cf08c638ec31340cf9bba00141898003005a02ec0b6801f0b9a0eb403a8127059a11b4032810319f215042fd80bf815a05ec3bc402d80ea025403b80bf003e01d40938cf9005a126c001845508da115c17983b500ca0274326402d800a01d40018cf90576049c18982cd168e140c24d81030c4202740e68443005901de2c28bb080eb0ccc03a8005059a000c05d85f716e237ea03ac01f000a173418983ad03ee1734166800306860224112406788620d3c2fb401f8666001403380cf003e0b3436a8003040e012406b401f819e034c0338005059a174c00181e10666160410384f5013600ec020804900ee007c03a407786ea01da069c33300ce001416680d3019e11d463e83a501ad036e2a0825681af0b3436a8003040e00ec05d81a301ae037c2fb40d7859a174c180827f0a2e18b2069c0cf00ce001416685d308ea078419980030b02081c1d284f500762e6c03b40d18a7a16ca067c49b00ce11dc00181e100923462061c1d10ee22a42033c067000a0b342e98cc7000a0b3427f85010186032431640c38006019205fc0470935) (q (ReplayFast.packedGroup 6 0x37ec5b885e905fe02cc09c40198006072400180e30006006433680e68033006400f81b519b61254001803100d200ac22e833103de185400e40318032007c28a83850006214c6c88495041e00c402984dd0bb615945fe86bd161a1b1c6b38ca3049e0cec10f40318006083c00f8019036a114424a85d5043a01d4275802d076214bc45a855f0125007e00f82d300620c4c1a4832f0bea0bfc69583ad16aa0caa018c01f0006023c00c85d51b2217740188053008600cc073856700a2000c05e40338006014c6c8808f0baa13dc07b84370066195c34e8dca8087007c0018031011e01f4001820f00fe014a018c00305a613dc10e86ed10ce00a471a8347077a173423b832f18dd007e00c800309ee011400f83130086173c60984b1017210f44fe803100ae1e7404180810671015e05788b480870114001808f00a61754107804301ce2fac1bf40438006023c00c8045003e010c32b831300a60bbc03580a300ae03dc21880ee80af029400184f7050e12940ab853907760672021c003041e014c229806118a6311c45a83cb085633b200fc003011e014c2f085d51b22010c0738567003e01460928656803f000c07380591b22159c2f082ef09ee014400f40438006023c02980430cae000c6c88dcb10861a7a021c00300a6114c02b81e5008622d202bcd9100a61754107812b01ae10ac45a404580060bbc047821d008a01dc07384df00ae000c32b844f01ce00642598127062602e4177806f0862023414381570baa1be471986a5070a12a426b83cb0199023618984b30862049c04680b880df000c32b844f01ce0bbc2ea88b500de154c143406f8cae0f341778337081203b202bc4530be617dc256855f188e0cec0aa8d2b07960c042a382c519821b5a022c0290006023c00c85d509ee364402b80e700b214d403786570982113c59088b5050202c415a820b008a026a02ccd910bba175410785630fc61c0c1e584c1188e195a02bc003011e36442ee821d0baa13ac02b86570dde13042278d9f0d421c0c19d855f0606047429740318626114c02c80310c4d018603081ec811b02043ce401f81da0cdc00f868b086e039203ec00301ce014c6c8808f041e164c03e8003041e014c2b3808f09ee114c04688b5070214e41dd8318811b159c26e8c44808710dc1ec804303220ce203fc0031b2201fc03ec657098201f203fc0031b22159426e812b188a22d203ec3ab034101be29a821d08a601bc1e182910435015e10e84eb1c6a174402b80b3078601be2b884ac80af13ac10e83ad0606379c1ac8c4d0a1201f405640198032000c07140198032000c27b806f011a0b4c06f8349012a0cc45ea8823016e015c03f40af83ca014a046c06f0006006402980af01be0c4c2e78003182602e40f288b50b3a0234077c4e916cd037e001801900a6364417680df01ce159c07787e30a4e195a06fc0030032014c0f288b51b2202bc17680df0cae03be25c85db0baa1a245d386b506c231b206fc45118a502fe0cb82bc815f000c00c8029011e014c176803b116a0e2411180fe8077023c02983ab093a0bb401d802d03a20a1c1dc8d20811f216418787a680a7014c3de406f8006006410782ed085e175437788630d7631e43de4053861e21a201dc02d08d60e5c08684788033175410e80190076023c29a83b309da1bbc34a806f0dda219c1a38133091612c402980de80df000c05780e719f236442ea806f017e1754177830f067e215441083f5110503ae21784068077006410e8451011e14d41d980eb05a61bb44338347026612c4253803b01bd03ae00c808f19f2000c29a80af00de039c26f82ed0baa364405f830f05de208419f81c510c6379433784271776330a05fc7950f0e37c43c0406f8a6a07e4037408f8006006410782ed011e10bc2ea8d6b19a1023e2ea86890dc61ad4377867d0006364410e842f19a2157c2b180e709d614bc1d4808f19ca0f22047cb0900d21e0200cc0030baa006471886ed1b220cec0774019811e00640018cf9017d039e6c6886a817f175437786f90d761a5458680bf061e05643d04019811e127429a80b100520874075801908e6039c6fd802f06e2352a077c6f9161a03bc1878e0710c103be3da85f10f4d03b63c0830f104103a66a887a0811f000c04780e381c60c3c64787a0811f000c107849d005208742ea8019082e11cc23a80e7011e044a073c2d701d22c4a047c08f045a11ac21d8371176a334200cc0190a9217446fd40e587f21b22071cc8f10a903862f7868c81bf14d458340af843a02ba06ec44b05c20dba06dc5db0aca1bfc0f4870681af159466840d3897a13342f840cf8d0e0a4a061c373064d02fe437886110b204dc42340b786921042018c381062603946dc80310be612b41458c290af6084418040b58abe2312005c00b1c4502be29a877c80df08742768425073e01ba033c31300cd008e1668023014e0264721405d887a017421a40ad816e0a7c6b740a186b20b7204ac3491a9900a601482d5056d023e016846a8087336421b83d9088e0ffc021808304e609b42db813f025a059c04f403388a600cc223408d80d20ce2035c31300d617ca03fc34916d632642c3816e80ef161410e824680eb13ac246405d81660a5c1f7402d88aa0f1a007c00f1799007e229801f00ba00b2039c08d196616e2025ce1308b2) (ReplayFast.packedGroup 6 0xce201dc39500ce0ce42018095173a08dc33440219b22083c0108052807335ac462403580160992000c07b1bba0002018c9cf02a6250a016c0e7016e15842708cc505dd003e29b81f309ca003c29b81f30b6a2ae42478c068037080400d40259b020fea00dc21d09da10942e185c88033355c29880510031005e00b82ec8033355c29885df0092081200bc031005a002c00c801710ca2004410886d03e6006c67c802710d221ac27085f30bee36e42af833b108e379466185c101a9006e29b81f3002a1f5400d8459004a2154153884f04020e44312802f198e04cc67940258a6e08040c7862908f604cc271817f0add006e4378859097a006c6a4803510a9006e4108025009a213c1c28429099619c41f84017803200b42ec8039002e20643ff8cf9102a2e6c2f98db9102e157c01f8804802f011c00b801b08b233e42f68dbe8037011c00b8cf9092e006c29b81f300be011c00b8054804f2f54013834916a5006e67c85d9001623ac48688d90bc22e6c00d890e802f002c01d8cf9173630942fb80bd19e609dc639804b1b3204cc00b403b88b614dc10080250076063c0f98d3f009a00bc03883168077114c272807703c215a41cc857705ae0b4c21280c3022900e640180390076011c00a8055893e015a028c21d0bbd00ee00c803908a600ec02385370402063c0f98425005e331c0bf8d7c8077006401c80250bb200b401d8015009a0e1407688b5058e0a1a01dc5d9123e00ec4784025893a009201dc43b0df900d64268700803300b401a880110da006400588650b9e14dc42e803b10aa0c4c60984b110fa2e7c2ce886b08ce213a01dc00b10ca33e4434853703e62174100818f082e00bc21285d300a2139442c886b096a17841d581690076213a00cc85d0016219400a87d5038621bc63686b50032352434440198016219400a87d5038621bc63686b3161a12e429b81f30402063c20b802f084a00642da813310d62c4c65c8868803321bc005886510b200646638868806b200c32b80350072011c02a853703e6173c67c849f00ae017c1898c1308ba12c464482010b9221f42d9839118e211a40cc405f80a603b42e7808f003e0cc41d582ef04aa009c552824b01cd015e07481d1050e045c6ac40558a6e07cc67c8201031e105c01784250ba6136c27280510bb2014c04780b700f20b24177405198260edc6be4047805a083a01cc00b1b3100666e586a3003100d6016820f0016366400a82871b22195c25c8294805b00b4018c229100500b6176802d00722002016c42f005a00c4020842f006200e4434882105522c2437186e50da21b0402386890b7616f46a48035012a18dc10684e50a1a158407340359a921144410859f108e036443585b503c200d41008c070182090421f8932808f00e4410842f16121bac35c86e50d821a8433e886901d621642dd85bd0b7e0eac5b184cf0792143c2858481097e071c1448bd2807317640754031801600c2016c00b007200b4020c53309c608742d2852a805b10bc01685bb0b7a1764437886910422c2410985650dca0cec19f86c1108e1434169870c805b10bc01687f1107500b6217802d0fe2210201cc42f00632d2c3f88838805b10bc06b4025805a172c71540218bb2036a00fc2311b02141200dc4e101b9006638786a10d6e034a00bc5a3008d003e169850500920aca006c4eb16321aaa005c4f7003200c40058025002e3462005c031066a00c4199800b001a00e401882cd0032175427b801f065a32fc02281c1017600840c3801b001e0104024806108b2046c614827f0925003e1668209001e0174180401b8efe1f1c40b8809100a006c0de81010496046c12c8a06804300640188045065a17542758ab500ba33fc58c83e50aae02d402b401f859a128a005c031066a00c41998031000a002c0068039059a006427b801f065a00cc03e8075017616046fd805504422f3c02080610042017c2018375164a0142030c07500fa18cc02fcdcf00b100ce3bf80610f8d007e00c800b0062001427b832d03b2018c019400b80620ccc00c8031059a003427583430baa0cb40058b1900ae00242ab855f199d00360188335003200c401c801f059a13dc00683330b0201b402e8cff16e20bfa02ec5cd059a04d46ed832280371dfc3e3880f100a20240de81010195003601882cd0072007c27b8019000a0ccc006832d0176017400d806906020bf409a8de71c1e027c068405d84120f5418082fd00ba017a006c019006213dc002806f01160032037c01900dd01d618887a080d3374c112828f01a1017e17e805f016604a2031c66d00f9018640580911011007e00c8031066613dc00f405f85fa370426b400d8a760aec00682070b5e018a006c01b03ba00344b7868700bd01661888798808b01643ff403980620cd40308031000a0b3400c85d500ea011419680690df21afc01c865d0b8e116418887c30ef21e5431187ac808b19ac336804480fb0c443df4075803201bc35f84dd06221ef2037c6d9102901a6647880880c300c419a8031000a0064030806910861c2c18887c30f6a1e9c09b879480d30cb401840618ee21754408881b1b6a202a02cc3110f01015e40c83110f8101462fe8d888087164c02140458f7e0c4440b4043830a2afa019c5d50f8e201440d880b03d6203a018c0191005007e16680bb003b))) (q (ReplayFast.packedGroup 5 0x186c07a88ad0f462bea007c203065a0cd427183330a060034004827900220fea004c2cd0ba6031c101832d066a0ccc20c863308160062003c001066a001c1748000800f001c0008021040607dc199800f099200243ec80158002000c022803300ea01642eb83110ef20a940d340098666000c29f82bb00122af2007c49b000e0004010820303ee0cb4002833300060af470d85010a060e546c080150afe003c69583031c1e364c14f85b2801f000c19680050afe37740328045001e34fc702857f1bba00746f7803d18021d842688017045e01f2007c5b912de1344007880a803b254c5a48282802b377403282bb002a25bc2d78009008500560228009100e1f1c00a8927034d001e0008021000e126400182cd00ca032400e850109fe18b200ec003059a00741a18b7100310046008843e80430004001800b10260c443dc40018002200a00fc5cd09ce1094062802e803702240504001806a07ec00040198bca174a000c0011005005e3ff87c7102a205c00a863513c20e3200ac7c700f6201a007c77f0f8e205440383ab00f600c2000c03500320004299801a8003006400b80350002214c2f980211a92157c10788c501d9000601a801f0a6e00640078017002a00ac2c48000803f005c01a8019041e014c6c8801f116a10ac0128d4901ad009624a80370a29007e10780531b2203b400f8d490aca231200fc495009d006601a80250032007a010c3131826173c05c84b1087a21f200fc035004a14dc010801f011e014c24d8b80804b00d4020802101da083c0138024800322d40768287022e0bd400040279a9200e2012c0211b22023c076820f01d2014c2b2844b09360eac0128697116900960128af1019e0aa455d40259a1e387c0124021806a005c01080190a6e080410a81f3003e063c017808f01da014c45a83ab004e00546c8828700e601ec19c89250dde1a8412e8dbb0cad009e076853703e6009c6dc857d01ce0bbc1258aa6804300d4010882110da0aa4014821d0a660e9c27185df054202c4192855f180e213c6db886b08560bbc2d3864f04c500a600b802110b221a401a83ab10da20841548787005a21bc1898029109e10ac58486e50cfa1b0441a83c906fe0e140a980e7180e01ac2728577007e09040e583ad146900a60148047007500b62f0856501c21a3419d833f0dca0bbc36082d30e1a016a010c017006a008410e853309c6177c05883250402331c603847d1b6e0b1407e82ef05c6083c07680e70cb2092c3288b00804300842ec820f00a603b41548035005200b42728201082e174c4628b1705ae157c1248642808f0e540338403010a02fa01fc237012a) (q (ReplayFast.packedGroup 3 0x2e1668003000202ac05480a7013a33ec17e8005013100260e48000800f0004005871f061e0c4439c80030e5d000600480070002025c01040098002008400382cd000607dc101801f0565001e003802109c6000416680091aae01240fb82ad0a6214a41998005198e12842a8826701ea08f400c80f9066a0cb411a8de71b82021c4a2849b0cc5002600082e900020014010800f000e000416684e3068608842e9820303ee105c19683350666126c00a80090c3600646e084d48013080c196833509c60ccc281800d001209e4009400f80020084166800709c6174c063820303ee105c24c8343046a0cd41998015001e) (ReplayFast.packedGroup 1 0x500060004184400585b60006004833500020274053800700120ccc00182b90016001404c82cd0046138c663832d0036376c02e81d502bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22296 : (runProg 6 (evenMask 217) (s22296,get4 s22296 0) p22296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h76 h82 h94 h96 h100 h111 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s22296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5086 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z906 82),Z7061,(R u82 Z906 82),(R u82 Z906 82)⟩,(R (R Z1975 u110 110) u118 118),Z3326⟩,⟨⟨Z288,Z5464,Z288,Z288⟩,⟨(R u7 Z1141 7),Z7461,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2213 u44 44),Z3663⟩,⟨⟨Z453,(R (R Z5837 u60 60) u124 124),Z453,Z453⟩,(R (R Z1391 u92 92) u123 123),(R u82 Z2596 82),Z3877⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6852 u44 44),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u65 Z1704 65),Z2859,(R (R (R Z4782 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5206 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z7141 u44 44),Z961,Z961⟩,(R u71 Z2016 71),Z3424⟩,⟨⟨(R u71 Z320 71),(R (R Z5540 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z7659,Z1182,Z1182⟩,Z2295,Z3719⟩,⟨⟨Z500,Z6029,Z500,Z500⟩,(R u94 Z1475 94),Z2652,(R (R (R Z4042 u60 60) u76 76) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6889,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1761 u100 100),Z2888,(R (R (R Z4866 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5312 u60 60) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1009 82),Z7258,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R Z2078 u100 100),Z3501⟩,⟨⟨(R u7 Z340 7),(R (R Z5723 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u96 96),Z7769,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2413,Z3778⟩,⟨⟨Z547,Z6716,Z547,Z547⟩,(R u32 Z1560 32),(R (R Z2718 u100 100) u124 124),(R (R Z4308 u60 60) u124 124)⟩,⟨⟨Z773,Z6925,Z773,Z773⟩,(R u36 Z1822 36),(R u57 Z2937 57),(R (R (R Z4901 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5401 u60 60) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1079,(R Z7367 u111 111),Z1079,Z1079⟩,(R u121 Z2128 121),Z3593⟩,⟨⟨Z387,(R (R Z5786 u60 60) u124 124),Z387,Z387⟩,⟨(R u28 Z1291 28),(R Z7801 u52 52),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u57 Z2518 57),Z3826⟩,⟨⟨Z631,Z6784,Z631,Z631⟩,(R u32 (R u28 Z1612 28) 32),Z2826,(R (R Z4686 u60 60) u124 124)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z7016,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1920,(R u57 Z3032 57),Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5155 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z914 82),Z7071,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u7 Z1984 7),Z3355⟩,⟨⟨Z295,Z5472,Z295,Z295⟩,⟨(R u7 Z1148 7),Z7469,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2224,Z3672⟩,⟨⟨Z473,(R (R Z5850 u60 60) u124 124),Z473,Z473⟩,(R u32 (R u28 Z1399 28) 32),Z2632,Z3881⟩,⟨⟨Z679,(R Z6861 u52 52),Z679,Z679⟩,(R u36 Z1724 36),Z2864,(R Z4798 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5233 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z7159 u44 44),Z970,Z970⟩,(R u36 Z2041 36),Z3430⟩,⟨⟨(R u71 Z325 71),(R (R Z5557 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u32 Z1197 32),(R (R Z7682 u44 44) u111 111),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2320 u46 46) u61 61),Z3737⟩,⟨⟨Z517,Z6185,Z517,Z517⟩,Z1487,(R Z2661 u123 123),Z4112⟩,⟨⟨(R u7 Z722 7),Z6894,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1765,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4875 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5339,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1023,Z7294,Z1023,Z1023⟩,Z2083,Z3519⟩,⟨⟨(R u7 Z344 7),(R (R Z5741 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z7777,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2454,Z3786⟩,⟨⟨(R u28 Z552 28),Z6733,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1592,(R (R Z2741 u54 54) u61 61),Z4392⟩,⟨⟨Z788,Z6935,Z788,Z788⟩,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2947 57),Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5410 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1104 94),(R (R Z7393 u44 44) u52 52),(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R (R Z2159 u44 44) u46 46),Z3613⟩,⟨⟨(R u65 Z415 65),(R (R Z5800 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R Z7823 u44 44),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨Z641,(R Z6789 u44 44),Z641,Z641⟩,Z1659,Z2839,(R (R Z4714 u60 60) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z7033 u44 44),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1924,Z3211,(R (R Z5027 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5176 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z7078 u44 44),Z940,Z940⟩,(R u7 Z1992 7),Z3382⟩,⟨⟨(R u7 Z306 7),Z5495,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z7484 u44 44) u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2240 u111 111) u123 123),Z3707⟩,⟨⟨Z486,(R (R Z5860 u60 60) u124 124),Z486,Z486⟩,(R u32 (R u28 Z1411 28) 32),(R Z2638 u52 52),(R Z3976 u76 76)⟩,⟨⟨(R u94 Z686 94),(R Z6874 u44 44),(R u94 Z686 94),(R u94 Z686 94)⟩,Z1744,Z2869,(R Z4812 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5283 u60 60) u124 124),Z35,Z35⟩,⟨(R u28 Z987 28),Z7173,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2058,Z3451⟩,⟨⟨(R u71 Z329 71),Z5576,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1215,(R Z7703 u52 52),Z1215,Z1215⟩,(R (R Z2346 u110 110) u125 125),Z3757⟩,⟨⟨Z532,(R Z6341 u52 52),Z532,Z532⟩,(R u126 (R u94 Z1536 94) 126),Z2693,Z4172⟩,⟨⟨(R u71 Z736 71),(R Z6898 u111 111),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1805,(R (R Z2925 u118 118) u128 128),(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5374,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z7299,Z1049,Z1049⟩,(R u121 Z2112 121),Z3531⟩,⟨⟨(R u71 Z364 71),(R (R Z5752 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z7785 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2498,Z3803⟩,⟨⟨(R u28 Z560 28),(R Z6746 u52 52),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1598,Z2761,(R (R Z4416 u60 60) u124 124)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z6942 u44 44),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1897,(R u121 Z2963 121),Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5421,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1114 82),Z7438,(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2177,Z3620⟩,⟨⟨(R u65 Z424 65),(R (R Z5814 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1349 28),(R Z7829 u44 44),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨Z649,(R Z6827 u52 52),Z649,Z649⟩,(R u65 Z1689 65),Z2851,(R Z4733 u76 76)⟩,⟨⟨(R u82 Z892 82),Z7046,(R u82 Z892 82),(R u82 Z892 82)⟩,(R (R Z1950 u46 46) u54 54),(R (R Z3234 u61 61) u64 64),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5190 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R Z7124 u44 44),Z948,Z948⟩,(R u7 Z1997 7),Z3388⟩,⟨⟨(R u7 Z316 7),Z5502,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z7621 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2291 u76 76) u124 124),Z3713⟩,⟨⟨(R Z490 u76 76),(R (R Z5868 u60 60) u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R Z1470 u30 30) u61 61),Z2645,(R Z4012 u76 76)⟩,⟨⟨(R Z700 u110 110),Z6884,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1757,Z2875,(R (R (R Z4857 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5301 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R Z7198 u44 44),Z1002,Z1002⟩,Z2071,Z3456⟩,⟨⟨(R u71 Z333 71),(R (R Z5584 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u96 96),Z7713,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2404,Z3762⟩,⟨⟨(R Z541 u76 76),(R Z6589 u111 111),(R Z541 u76 76),(R Z541 u76 76)⟩,(R (R u94 Z1547 94) u96 96),(R (R Z2713 u100 100) u124 124),Z4292⟩,⟨⟨(R u71 Z748 71),Z6919,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1815 u100 100),(R (R Z2930 u118 118) u128 128),(R (R (R Z4892 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5388 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R Z7349 u44 44),Z1073,Z1073⟩,(R u121 Z2121 121),Z3568⟩,⟨⟨(R u71 Z368 71),(R (R Z5777 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R (R Z7791 u44 44) u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2505 u111 111) u128 128),Z3822⟩,⟨⟨Z615,(R Z6760 u44 44),Z615,Z615⟩,(R Z1603 u96 96),(R (R Z2769 u118 118) u125 125),(R (R Z4584 u60 60) u124 124)⟩,⟨⟨Z811,Z7001,Z811,Z811⟩,Z1905,(R u62 (R u57 Z2972 57) 62),Z4962⟩⟩,⟨⟨⟨Z247,(R (R Z5429 u60 60) u124 124),Z247,Z247⟩,⟨(R u7 Z1132 7),Z7443,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2188 u110 110) u122 122),Z3649⟩,⟨⟨(R u65 Z431 65),(R (R Z5830 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R (R Z7844 u44 44) u52 52),Z1381,Z1381⟩,(R (R Z2581 u52 52) u54 54),Z3873⟩,⟨⟨Z653,(R Z6837 u52 52),Z653,Z653⟩,(R u65 Z1698 65),Z2855,(R (R (R Z4749 u60 60) u76 76) u124 124)⟩,⟨⟨(R u82 Z902 82),Z7055,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1963,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z5052 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5100 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z910 82),(R Z7064 u44 44),(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R Z1976 u110 110) u118 118),Z3335⟩,⟨⟨Z289,Z5468,Z289,Z289⟩,⟨(R u7 Z1143 7),Z7463,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2215,Z3665⟩,⟨⟨Z456,(R (R Z5841 u60 60) u124 124),Z456,Z456⟩,(R (R Z1392 u92 92) u123 123),(R u82 Z2602 82),Z3878⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6853 u111 111),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1706,Z2860,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,(R Z7142 u111 111),Z964,Z964⟩,(R u71 Z2019 71),Z3425⟩,⟨⟨(R u71 Z321 71),Z5545,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1191 32),(R Z7663 u44 44),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2310,Z3722⟩,⟨⟨Z503,Z6041,Z503,Z503⟩,(R u94 Z1476 94),Z2655,(R (R (R Z4044 u60 60) u76 76) u124 124)⟩,⟨⟨(R u7 Z716 7),Z6890,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1762 u100 100),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4868 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5325 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1012 82),(R Z7261 u44 44),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R Z2079 u100 100),Z3503⟩,⟨⟨(R u7 Z341 7),(R (R Z5730 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1234 u96 96),Z7771,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2424,Z3780⟩,⟨⟨Z548,Z6724,Z548,Z548⟩,Z1566,Z2719,(R (R Z4362 u60 60) u124 124)⟩,⟨⟨(R u32 Z774 32),(R Z6928 u44 44),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u36 Z1825 36),(R u57 Z2941 57),(R (R (R Z4903 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5404,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z7375 u52 52),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,Z2131,Z3594⟩,⟨⟨(R u1 Z389 1),(R (R Z5788 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1313 u18 18) u30 30),(R Z7808 u44 44),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,(R u121 Z2535 121),Z3827⟩,⟨⟨Z632,Z6785,Z632,Z632⟩,(R u32 Z1614 32),Z2827,(R (R Z4688 u60 60) u124 124)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z7026,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z1921,(R u57 Z3033 57),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5163 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z915 82),Z7073,(R u82 Z915 82),(R u82 Z915 82)⟩,(R u7 Z1986 7),Z3357⟩,⟨⟨Z296,(R (R Z5479 u60 60) u124 124),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z7470 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2230,Z3674⟩,⟨⟨Z476,(R (R Z5852 u60 60) u124 124),Z476,Z476⟩,(R u32 (R u28 Z1400 28) 32),(R Z2634 u52 52),Z3882⟩,⟨⟨Z680,(R Z6865 u44 44),Z680,Z680⟩,(R u36 Z1726 36),Z2865,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5266 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z975 28),(R (R Z7167 u44 44) u111 111),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u36 Z2042 36),Z3443⟩,⟨⟨(R u71 Z326 71),(R (R Z5564 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u32 Z1200 32),(R (R Z7683 u44 44) u52 52),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3738⟩,⟨⟨Z518,Z6257,Z518,Z518⟩,(R Z1499 u125 125),(R Z2663 u123 123),(R (R Z4114 u60 60) u124 124)⟩,⟨⟨(R u7 Z723 7),Z6895,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1773 36),Z2910,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5367,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z7295,Z1032,Z1032⟩,(R u57 Z2086 57),Z3522⟩,⟨⟨(R u71 Z361 71),(R (R Z5745 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z7778 u44 44),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3787⟩,⟨⟨(R u28 Z554 28),Z6739,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1594,(R (R Z2744 u54 54) u61 61),Z4396⟩,⟨⟨Z799,Z6937,Z799,Z799⟩,Z1871,(R (R u57 Z2948 57) u61 61),(R (R Z4935 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5413 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z7394 u44 44),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,(R (R Z2162 u44 44) u46 46),Z3615⟩,⟨⟨(R u65 Z418 65),(R (R Z5805 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z7825 u52 52),Z1341,Z1341⟩,(R u121 Z2544 121),Z3831⟩,⟨⟨Z644,(R Z6790 u111 111),Z644,Z644⟩,(R u1 Z1663 1),Z2848,(R (R Z4716 u60 60) u124 124)⟩,⟨⟨(R u65 Z854 65),Z7037,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1931,Z3231,(R (R Z5034 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5181 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z7080 u52 52),Z942,Z942⟩,(R u7 Z1993 7),Z3384⟩,⟨⟨(R u7 Z308 7),(R (R Z5497 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z7576 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2241 u111 111) u123 123),Z3708⟩,⟨⟨(R Z487 u76 76),(R (R Z5862 u60 60) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1447,Z2640,(R Z3980 u76 76)⟩,⟨⟨Z689,(R Z6876 u52 52),Z689,Z689⟩,Z1746,Z2872,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5290 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z997 82),(R Z7184 u44 44),(R u82 Z997 82),(R u82 Z997 82)⟩,Z2059,Z3452⟩,⟨⟨(R u71 Z330 71),(R (R Z5579 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1220,Z7705,Z1220,Z1220⟩,(R (R Z2347 u111 111) u125 125),Z3758⟩,⟨⟨Z535,Z6513,Z535,Z535⟩,(R u126 (R u94 Z1544 94) 126),Z2696,Z4176⟩,⟨⟨(R u71 Z739 71),(R Z6899 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1808,(R (R Z2926 u118 118) u128 128),(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,Z7300,Z1067,Z1067⟩,(R u121 Z2115 121),Z3534⟩,⟨⟨(R u71 Z365 71),(R (R Z5759 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z7787 u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3805⟩,⟨⟨(R u28 Z563 28),Z6749,(R u28 Z563 28),(R u28 Z563 28)⟩,(R Z1600 u96 96),Z2764,Z4420⟩,⟨⟨(R Z808 u96 96),Z6976,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1899,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4948⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5425,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1116 94),(R Z7440 u44 44),(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R (R Z2183 u110 110) u122 122),Z3644⟩,⟨⟨(R u65 Z427 65),(R (R Z5816 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z7832 u52 52),Z1358,Z1358⟩,(R u121 Z2551 121),Z3861⟩,⟨⟨Z650,Z6831,Z650,Z650⟩,(R u65 Z1692 65),Z2852,(R Z4745 u76 76)⟩,⟨⟨(R u82 Z894 82),Z7048,(R u82 Z894 82),(R u82 Z894 82)⟩,Z1951,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z5040 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5192 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z7137,Z950,Z950⟩,(R u71 Z2007 71),Z3390⟩,⟨⟨(R u7 Z317 7),(R (R Z5504 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z7632 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3715⟩,⟨⟨(R Z492 u76 76),(R (R Z5869 u60 60) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R Z1471 u30 30) u61 61),Z2646,(R Z4020 u76 76)⟩,⟨⟨Z705,Z6885,Z705,Z705⟩,Z1758,Z2876,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5305 u60 60) u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1003,(R Z7199 u111 111),Z1003,Z1003⟩,Z2072,Z3458⟩,⟨⟨Z334,(R (R Z5586 u60 60) u124 124),Z334,Z334⟩,⟨(R Z1230 u96 96),(R Z7714 u44 44),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2405,Z3763⟩,⟨⟨(R Z543 u76 76),(R Z6709 u52 52),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1553,(R Z2714 u124 124),(R (R Z4305 u60 60) u124 124)⟩,⟨⟨Z758,Z6920,Z758,Z758⟩,(R Z1816 u100 100),(R u57 Z2933 57),(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5391,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1074,(R Z7351 u52 52),Z1074,Z1074⟩,(R u121 Z2123 121),Z3570⟩,⟨⟨(R u71 Z369 71),Z5779,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R Z7794 u52 52) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2507,Z3823⟩,⟨⟨Z621,(R Z6761 u111 111),Z621,Z621⟩,(R Z1604 u96 96),(R (R Z2770 u118 118) u125 125),(R (R Z4616 u60 60) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z7005 u44 44),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1908,(R u57 Z3029 57),(R (R Z4964 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,Z5458,Z267,Z267⟩,⟨(R u7 Z1135 7),Z7453,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2189,Z3651⟩,⟨⟨Z436,Z5831,Z436,Z436⟩,⟨Z1384,(R (R (R Z7849 u44 44) u52 52) u111 111),Z1384,Z1384⟩,(R (R (R Z2582 u18 18) u52 52) u54 54),Z3874⟩,⟨⟨Z654,Z6848,Z654,Z654⟩,(R u65 Z1700 65),Z2856,(R Z4754 u76 76)⟩,⟨⟨(R u82 Z903 82),Z7056,(R u82 Z903 82),(R u82 Z903 82)⟩,(R (R Z1971 u110 110) u118 118),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z5054 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5113 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z911 82),Z7069,(R u82 Z911 82),(R u82 Z911 82)⟩,Z1977,Z3351⟩,⟨⟨Z291,Z5469,Z291,Z291⟩,⟨(R u7 Z1145 7),(R Z7464 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2217,Z3666⟩,⟨⟨Z459,(R (R Z5845 u60 60) u124 124),Z459,Z459⟩,(R Z1393 u123 123),(R (R Z2607 u118 118) u122 122),Z3879⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6854 u52 52),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1712,Z2862,(R Z4795 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5218,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,(R Z7143 u52 52),Z966,Z966⟩,(R u71 Z2022 71),Z3427⟩,⟨⟨(R u71 Z322 71),(R (R Z5549 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1193 32),(R Z7669 u44 44),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2316 u46 46) u61 61),Z3733⟩,⟨⟨Z514,Z6073,Z514,Z514⟩,(R u94 Z1479 94),Z2658,(R Z4048 u76 76)⟩,⟨⟨(R u7 Z719 7),Z6892,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1763,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5330,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1015,(R Z7263 u52 52),Z1015,Z1015⟩,(R Z2081 u100 100),Z3505⟩,⟨⟨(R u7 Z342 7),Z5734,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z7772 u44 44),Z1235,Z1235⟩,Z2425,Z3782⟩,⟨⟨(R u28 Z549 28),Z6731,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1579,Z2735,(R (R Z4364 u60 60) u124 124)⟩,⟨⟨(R u32 Z777 32),Z6933,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u36 Z1831 36),(R u57 Z2945 57),Z4914⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5406 u60 60) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z7381 u52 52),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,Z2145,Z3596⟩,⟨⟨(R u1 Z392 1),(R (R Z5794 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z7810 u52 52),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,(R u121 Z2538 121),Z3828⟩,⟨⟨Z635,Z6786,Z635,Z635⟩,(R u32 (R u28 Z1623 28) 32),Z2830,(R (R Z4704 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z7031 u44 44) u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1922,(R u57 Z3034 57),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5167,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z7074,Z917,Z917⟩,(R u7 Z1987 7),Z3373⟩,⟨⟨Z297,(R (R Z5486 u60 60) u124 124),Z297,Z297⟩,⟨(R u71 Z1158 71),(R Z7475 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2236 u111 111) u123 123),Z3675⟩,⟨⟨Z484,(R (R Z5855 u60 60) u124 124),Z484,Z484⟩,(R u32 (R u28 Z1405 28) 32),(R Z2635 u52 52),Z3884⟩,⟨⟨(R u94 Z681 94),(R Z6867 u52 52),(R u94 Z681 94),(R u94 Z681 94)⟩,Z1729,Z2866,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5271,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R Z7168 u44 44) u52 52),Z976,Z976⟩,Z2044,Z3445⟩,⟨⟨(R u71 Z327 71),(R (R Z5570 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1202 32),(R Z7684 u44 44),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3754⟩,⟨⟨Z519,Z6313,Z519,Z519⟩,(R u126 (R u94 Z1533 94) 126),(R Z2664 u123 123),(R (R Z4116 u60 60) u124 124)⟩,⟨⟨(R u7 Z725 7),Z6896,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1791,Z2914,(R (R (R Z4881 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5369,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z7296,Z1044,Z1044⟩,(R u57 Z2089 57),Z3524⟩,⟨⟨(R u71 Z362 71),(R (R Z5748 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),(R Z7779 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3789⟩,⟨⟨Z557,Z6743,Z557,Z557⟩,Z1595,Z2757,Z4408⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z6938,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1879,(R u121 Z2961 121),Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5415 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1110 94),Z7423,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2164,Z3617⟩,⟨⟨(R u65 Z421 65),(R (R Z5809 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1346 28),(R (R Z7827 u44 44) u111 111),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨Z646,(R Z6791 u52 52),Z646,Z646⟩,(R u1 Z1666 1),Z2849,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u65 Z856 65),Z7038,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1945 u46 46) u54 54),(R (R Z3232 u61 61) u64 64),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5185 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z7103 u44 44),Z943,Z943⟩,(R u7 Z1995 7),Z3385⟩,⟨⟨(R u7 Z314 7),Z5498,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z7586 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2269,Z3710⟩,⟨⟨(R Z488 u76 76),(R (R Z5864 u60 60) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1461,Z2642,(R Z3992 u76 76)⟩,⟨⟨(R u94 Z692 94),(R (R Z6879 u44 44) u52 52),(R u94 Z692 94),(R u94 Z692 94)⟩,Z1755,Z2873,(R (R (R Z4824 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z999 82),Z7191,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2064,Z3454⟩,⟨⟨(R u71 Z331 71),Z5580,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1221,Z7707,Z1221,Z1221⟩,Z2402,Z3759⟩,⟨⟨Z538,(R Z6517 u44 44),Z538,Z538⟩,(R u126 (R u94 Z1545 94) 126),Z2699,Z4244⟩,⟨⟨(R u71 Z742 71),Z6900,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1813 u100 100),(R Z2927 u118 118),(R (R (R Z4887 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5380 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z7303 u44 44),Z1070,Z1070⟩,(R u121 Z2117 121),Z3545⟩,⟨⟨(R u71 Z366 71),(R (R Z5766 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z7788 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3806⟩,⟨⟨Z599,Z6755,Z599,Z599⟩,(R Z1601 u96 96),(R (R Z2766 u118 118) u125 125),(R (R Z4548 u60 60) u124 124)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z6988 u44 44),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1902,(R u62 (R u57 Z2970 57) 62),(R (R Z4950 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5426,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z7441 u111 111),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,(R (R Z2185 u110 110) u122 122),Z3645⟩,⟨⟨(R u65 Z428 65),(R (R Z5821 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R (R Z7837 u44 44) u111 111),Z1378,Z1378⟩,Z2556,Z3866⟩,⟨⟨Z651,Z6832,Z651,Z651⟩,(R u65 Z1694 65),Z2853,(R Z4746 u76 76)⟩,⟨⟨(R u82 Z897 82),(R Z7049 u44 44),(R u82 Z897 82),(R u82 Z897 82)⟩,Z1954,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5045 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5202,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z7138,Z952,Z952⟩,(R u71 Z2010 71),Z3415⟩,⟨⟨(R u71 Z318 71),(R (R Z5506 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z7655,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3716⟩,⟨⟨Z493,(R (R Z5871 u60 60) u124 124),Z493,Z493⟩,(R (R Z1472 u30 30) u61 61),Z2649,(R Z4024 u76 76)⟩,⟨⟨(R u7 Z707 7),Z6886,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1759 u100 100),Z2877,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5308 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R Z7200 u52 52),Z1006,Z1006⟩,Z2076,Z3498⟩,⟨⟨(R u7 Z337 7),Z5713,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1231,(R (R Z7728 u44 44) u52 52),Z1231,Z1231⟩,Z2407,Z3775⟩,⟨⟨(R Z544 u76 76),Z6713,(R Z544 u76 76),(R Z544 u76 76)⟩,(R u32 Z1554 32),(R (R Z2716 u100 100) u124 124),(R (R Z4306 u60 60) u124 124)⟩,⟨⟨(R u32 Z770 32),Z6923,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1817,(R u57 Z2935 57),(R (R (R Z4896 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z5395 u60 60) u124 124),Z162,Z162⟩,⟨Z1075,Z7362,Z1075,Z1075⟩,(R u121 Z2125 121),Z3589⟩,⟨⟨(R u71 Z370 71),(R (R Z5781 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1282,(R Z7796 u52 52),Z1282,Z1282⟩,(R u57 Z2509 57),Z3824⟩,⟨⟨Z625,(R Z6762 u52 52),Z625,Z625⟩,Z1605,(R Z2771 u125 125),(R (R Z4644 u60 60) u124 124)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7006 u111 111),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z1914,(R u57 Z3030 57),(R (R Z4977 u60 60) u124 124)⟩⟩,⟨⟨⟨Z268,Z5460,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z7457 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2207,Z3654⟩,⟨⟨Z440,(R (R Z5833 u60 60) u124 124),Z440,Z440⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z7850 u44 44) u111 111),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R (R (R Z2586 u18 18) u52 52) u54 54),Z3875⟩,⟨⟨Z657,Z6849,Z657,Z657⟩,(R u65 Z1701 65),Z2857,(R Z4761 u76 76)⟩,⟨⟨(R u82 Z904 82),Z7059,(R u82 Z904 82),(R u82 Z904 82)⟩,(R Z1973 u118 118),Z3318,(R (R Z5056 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5146 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z913 82),Z7070,(R u82 Z913 82),(R u82 Z913 82)⟩,(R u7 Z1981 7),Z3353⟩,⟨⟨Z294,(R (R Z5471 u60 60) u124 124),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z7466 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2219,Z3670⟩,⟨⟨Z461,(R (R Z5848 u60 60) u124 124),Z461,Z461⟩,(R u32 (R u28 Z1395 28) 32),Z2613,Z3880⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6859 u44 44),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u36 Z1723 36),Z2863,(R (R (R Z4797 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5220 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z7150 u52 52),Z969,Z969⟩,Z2030,Z3428⟩,⟨⟨(R u71 Z324 71),Z5550,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,(R Z7671 u52 52),Z1195,Z1195⟩,(R (R Z2318 u46 46) u61 61),Z3735⟩,⟨⟨Z515,(R Z6093 u52 52),Z515,Z515⟩,Z1485,(R Z2660 u123 123),Z4052⟩,⟨⟨(R u7 Z720 7),Z6893,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1764 u100 100),(R (R Z2902 u54 54) u64 64),(R (R (R Z4874 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5338 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u92 92),(R Z7289 u44 44),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2082 u100 100),Z3506⟩,⟨⟨(R u7 Z343 7),(R (R Z5736 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z7774 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2427,Z3784⟩,⟨⟨Z551,Z6732,Z551,Z551⟩,Z1591,(R (R Z2740 u54 54) u61 61),Z4368⟩,⟨⟨(R u32 Z778 32),Z6934,(R u32 Z778 32),(R u32 Z778 32)⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2946 57),(R (R Z4919 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5408,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u82 Z1103 82),(R (R Z7392 u44 44) u111 111),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R Z2157 u44 44) u46 46),Z3610⟩,⟨⟨(R u1 Z398 1),Z5795,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1320 94),(R (R Z7813 u44 44) u52 52),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u121 Z2541 121),Z3829⟩,⟨⟨Z638,Z6788,Z638,Z638⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2836,Z4712⟩,⟨⟨(R u65 Z851 65),(R (R Z7032 u44 44) u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1923,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5019 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5170 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z7075,Z938,Z938⟩,(R u7 Z1990 7),Z3375⟩,⟨⟨Z298,(R (R Z5492 u60 60) u124 124),Z298,Z298⟩,⟨(R u71 Z1161 71),(R (R Z7483 u44 44) u111 111),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2238 u111 111) u123 123),Z3677⟩,⟨⟨Z485,(R (R Z5858 u60 60) u124 124),Z485,Z485⟩,(R u32 (R u28 Z1406 28) 32),(R Z2637 u52 52),Z3885⟩,⟨⟨(R u94 Z684 94),(R Z6872 u52 52),(R u94 Z684 94),(R u94 Z684 94)⟩,Z1743,Z2868,(R (R (R Z4811 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5275 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z978 28),(R Z7169 u44 44),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u36 Z2047 36),Z3446⟩,⟨⟨(R u71 Z328 71),(R (R Z5575 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1205,(R Z7701 u44 44),Z1205,Z1205⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3756⟩,⟨⟨Z531,(R Z6333 u44 44),Z531,Z531⟩,(R u126 (R u94 Z1535 94) 126),(R Z2665 u123 123),Z4168⟩,⟨⟨(R u71 Z733 71),(R Z6897 u44 44),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1802,Z2923,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5371 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z7298,Z1046,Z1046⟩,(R u57 Z2095 57),Z3528⟩,⟨⟨(R u71 Z363 71),(R (R Z5750 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z7780 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3801⟩,⟨⟨(R u28 Z558 28),(R Z6744 u44 44),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1597,Z2758,Z4412⟩,⟨⟨(R Z806 u76 76),Z6939,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1895,(R u121 Z2962 121),Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5417 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z7437,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,Z2171,Z3619⟩,⟨⟨(R u65 Z422 65),(R (R Z5812 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),(R (R Z7828 u44 44) u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2548 121),Z3840⟩,⟨⟨Z647,(R Z6816 u52 52),Z647,Z647⟩,(R u1 Z1672 1),Z2850,(R (R Z4732 u60 60) u124 124)⟩,⟨⟨(R u82 Z891 82),Z7044,(R u82 Z891 82),(R u82 Z891 82)⟩,(R (R Z1949 u46 46) u54 54),(R (R Z3233 u61 61) u64 64),Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5188 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z945,(R Z7114 u44 44),Z945,Z945⟩,(R u7 Z1996 7),Z3386⟩,⟨⟨(R u7 Z315 7),(R (R Z5501 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z7598,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2289 u100 100) u124 124),Z3712⟩,⟨⟨(R Z489 u76 76),(R (R Z5866 u60 60) u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,(R (R Z1469 u30 30) u61 61),Z2643,(R Z3996 u76 76)⟩,⟨⟨(R u94 Z695 94),(R Z6883 u52 52),(R u94 Z695 94),(R u94 Z695 94)⟩,Z1756,Z2874,(R Z4825 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5296 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1000 82),Z7193,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2070,Z3455⟩,⟨⟨(R u71 Z332 71),(R (R Z5582 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1227,(R Z7710 u52 52),Z1227,Z1227⟩,Z2403,Z3760⟩,⟨⟨(R Z540 u76 76),(R Z6585 u44 44),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u126 (R u94 Z1546 94) 126),Z2705,(R (R Z4248 u60 60) u124 124)⟩,⟨⟨(R u71 Z745 71),Z6901,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1814 u100 100),(R (R Z2928 u118 118) u128 128),(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5381,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z7332,Z1072,Z1072⟩,(R u121 Z2119 121),Z3566⟩,⟨⟨(R u71 Z367 71),(R (R Z5772 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z7789 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3809⟩,⟨⟨Z609,Z6759,Z609,Z609⟩,(R Z1602 u96 96),(R (R Z2767 u118 118) u125 125),(R (R Z4582 u60 60) u124 124)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6990 u52 52),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1903,(R u62 (R u57 Z2971 57) 62),Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5427,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z7442 u52 52),Z1129,Z1129⟩,(R (R Z2187 u110 110) u122 122),Z3647⟩,⟨⟨(R u65 Z430 65),(R (R Z5826 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z7839 u44 44),Z1379,Z1379⟩,Z2560,Z3868⟩,⟨⟨Z652,Z6834,Z652,Z652⟩,(R u65 Z1695 65),Z2854,(R Z4747 u76 76)⟩,⟨⟨(R u82 Z899 82),(R Z7051 u52 52),(R u82 Z899 82),(R u82 Z899 82)⟩,Z1957,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z5049 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5204,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z7140,Z958,Z958⟩,(R u71 Z2013 71),Z3422⟩,⟨⟨(R u71 Z319 71),(R (R Z5508 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z7658 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3718⟩,⟨⟨Z499,(R (R Z5872 u60 60) u124 124),Z499,Z499⟩,(R u94 Z1474 94),Z2651,(R Z4028 u76 76)⟩,⟨⟨(R u7 Z710 7),Z6888,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1760 u100 100),Z2878,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5310 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1008 82),(R Z7246 u52 52),(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R Z2077 u100 100),Z3500⟩,⟨⟨(R u7 Z339 7),(R (R Z5715 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u96 96),(R Z7732 u52 52),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2408,Z3776⟩,⟨⟨Z545,Z6715,Z545,Z545⟩,(R u32 Z1557 32),(R (R Z2717 u100 100) u124 124),(R (R Z4307 u60 60) u124 124)⟩,⟨⟨Z771,Z6924,Z771,Z771⟩,(R u36 Z1819 36),(R u57 Z2936 57),(R (R (R Z4899 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5396,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1076,(R Z7366 u44 44),Z1076,Z1076⟩,(R u121 Z2126 121),Z3591⟩,⟨⟨Z386,(R (R Z5784 u60 60) u124 124),Z386,Z386⟩,⟨Z1288,(R Z7799 u44 44),Z1288,Z1288⟩,(R u57 Z2512 57),Z3825⟩,⟨⟨Z629,Z6764,Z629,Z629⟩,(R u32 (R u28 Z1611 28) 32),Z2825,(R (R Z4668 u60 60) u124 124)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z7007 u52 52),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z1919,(R u57 Z3031 57),(R (R Z5010 u60 60) u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5462 u60 60) u124 124),Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z7459 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2210 u44 44),Z3658⟩,⟨⟨Z452,(R (R Z5835 u60 60) u124 124),Z452,Z452⟩,(R (R Z1390 u92 92) u123 123),(R u82 Z2590 82),Z3876⟩,⟨⟨Z663,Z6851,Z663,Z663⟩,(R u65 Z1703 65),Z2858,(R (R (R Z4766 u60 60) u76 76) u124 124)⟩,⟨⟨(R u82 Z905 82),Z7060,(R u82 Z905 82),(R u82 Z905 82)⟩,(R (R Z1974 u110 110) u118 118),Z3322,(R (R Z5071 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22296 ok22296)
