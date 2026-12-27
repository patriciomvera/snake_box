import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s39254 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 936849886958714892) (lf 90117)) (node (lf 55528894275619) (lf 112157300195368) (lf 122057602416688) (lf 55528894275619)) (node (lf 99740291233317385855918090) (lf 1026932871938097228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 138004279394336) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 614411) (lf 116553870163979) (lf 82468069965846) (lf 614411)) (node (lf 97318390243469) (lf 954857686116761644) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1117015860944044118) (lf 5839151123) (lf 5839151123)) (node (lf 1007707) (lf 1103500667773452336) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 15033491552) (lf 122058139975706) (lf 1543675923)) (node (lf 12416508055) (lf 1117015860944044084) (lf 12416508055) (lf 12416508055)) (node (lf 15101304989) (lf 1130484879457419272) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 630578716770140168) (lf 3162391) (lf 3162391))) (node (node (lf 711654513434574986) (lf 954848888949997596) (lf 8560081973902582349860) (lf 711654513434574986)) (node (lf 1859779) (lf 116561118134336) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798918) (lf 1103478675661520916) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 1071957875511640072) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 85771235573788) (lf 999881590580625428) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 123151745499176) (lf 14899675206) (lf 88859811084653856798556166)) (node (lf 13758980237) (lf 1026932872340865100) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 1103496268921569316) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 12886007872) (lf 8560054944608236683286) (lf 112711552966797)) (node (lf 3154468903) (lf 1026915280154820652) (lf 3154468903) (lf 3154468903)) (node (lf 14564368533) (lf 15033172058) (lf 14564368533) (lf 14564368533)) (node (lf 2007229) (lf 138004280049768) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 16644104312) (lf 792724797103849504) (lf 1220629)) (node (lf 16711688377) (lf 105560230330426) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323032608) (lf 134699301781512) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326241) (lf 8781316786604770230280) (lf 3326241) (lf 3326241))) (node (node (lf 121506572181645) (lf 10469720092) (lf 7674638259462424887334) (lf 121506572181645)) (node (lf 15369674885) (lf 105561572851776) (lf 15369674885) (lf 15369674885)) (node (lf 66527500755045) (lf 1130494776001740822) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 5682263784414951669772) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 112159246352424) (lf 747678906701889556) (lf 2483200005)) (node (lf 57727649128457) (lf 136347898544168) (lf 7674755366246876266558) (lf 57727649128457)) (node (lf 14966989007) (lf 116556688965716) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 134701315047462) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 13691314252) (lf 936831191234428950) (lf 1302673)) (node (lf 8781505959783715651750) (lf 136347495383092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332425) (lf 15033253984) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 138002668585030) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 954848888547082268) (lf 114361557975072) (lf 10256777031044682629126)) (node (lf 69823350956079) (lf 14227767354) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 666609718919331852) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 101164196823048) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 94564040146984) (lf 7969930279830390702118) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 109957203279944) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093924) (lf 1130494776270176282) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 999881590043754508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 9060171828) (lf 7969930269934786052116) (lf 1122439)) (node (lf 95668988559498) (lf 7822320301741961707564) (lf 1071975465952673862) (lf 95668988559498)) (node (lf 123709085573325) (lf 126458065109076) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 1130514568553513002) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 123154631229526) (lf 738675003700281370) (lf 3288473613)) (node (lf 1466419) (lf 116554273030196) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191309338) (lf 1032298) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326217) (lf 134705074274384) (lf 3326217) (lf 3326217))) (node (node (lf 101165137297544) (lf 864776898818342940) (lf 1071975465952673824) (lf 101165137297544)) (node (lf 106115691421873) (lf 126450951569466) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241507) (lf 1103492968776024076) (lf 15638241507) (lf 15638241507)) (node (lf 3277119) (lf 7969741112153366380552) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 136347495383080) (lf 8560199070791429079082) (lf 2885984291)) (node (lf 15638077641) (lf 126457259802696) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 138000118136864) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 8560027917512914272268) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 999903580276637708) (lf 155659)) (node (lf 55528894341157) (lf 116554273030184) (lf 7969930285327948841008) (lf 55528894341157)) (node (lf 927853687049044106) (lf 112158642454604) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007735) (lf 1130496975964553252) (lf 1007735) (lf 1007735))) (node (node (lf 1663115) (lf 6040272907) (lf 6493992586751244533782) (lf 1663115)) (node (lf 130303739076749) (lf 1026915279752052780) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1117018059967332438) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 1130534360165761072) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 15301959780) (lf 122056126021658) (lf 1812127763)) (node (lf 12013854871) (lf 15435874356) (lf 12013854871) (lf 12013854871)) (node (lf 15034212558) (lf 137997836353544) (lf 15034212558) (lf 15034212558)) (node (lf 3293463) (lf 999876092217098248) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 116558702215196) (lf 1044936279626416164) (lf 1286173)) (node (lf 15369576643) (lf 12885606464) (lf 15369576643) (lf 15369576643)) (node (lf 135805726957799) (lf 137998641971220) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 122054918062088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 1008892087498440732) (lf 7969687075554907602964) (lf 1335435)) (node (lf 15503515811) (lf 136347495645224) (lf 1044946176573243466) (lf 15503515811)) (node (lf 130306155323533) (lf 13691076684) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 138003608797220) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 918844284475113544) (lf 7969786155846221561878) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 126455380754476) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 15301640282) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445858999802391134396) (lf 138001460543550) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 46732801122309) (lf 1032203) (lf 122056931065888) (lf 46732801122309)) (node (lf 32439015923739) (lf 13422362682) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179345) (lf 1103496267042521096) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 6493929528659879837704) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873420) (lf 9150611967044938924060) (lf 101166210400294) (lf 990895282651873420)) (node (lf 1026937276696379524) (lf 7822338331533634011208) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 66527500754985) (lf 134702523662358) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 6272559594774731063308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122437) (lf 126450682626059) (lf 8560081965106489327636) (lf 1122437)) (node (lf 58827831877675) (lf 94565113954348) (lf 8781587032269226901566) (lf 58827831877675)) (node (lf 16040845519) (lf 14227816532) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 1103496269055787046) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 116554273030155) (lf 7674755344256643710998) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 109956934729780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691792317210438565960) (lf 1117015861346893920) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3285391) (lf 134705744511046) (lf 3285391) (lf 3285391))) (node (node (lf 1237139) (lf 85769020932124) (lf 972881979022753824) (lf 1237139)) (node (lf 11732417495893935505438) (lf 704570) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 137998104789004) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 122054917750792) (lf 3309873) (lf 3309873))) (node (node (lf 999903581552459926) (lf 11543085096) (lf 8560262118987189125158) (lf 999903581552459926)) (node (lf 57729796874311) (lf 109959619199048) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080077512) (lf 1130507970409906202) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457383) (lf 7674539165976971395084) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134925950981) (lf 9060401204) (lf 8560262109091584475156) (lf 40134925950981)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 999917878088761418) (lf 24741897609229)) (node (lf 123709085524113) (lf 116556689129556) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 1103509463463952426) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 704523) (lf 936833390257373210) (lf 5435957257)) (node (lf 1466531) (lf 1117009263874179124) (lf 1466531) (lf 1466531)) (node (lf 6510321755) (lf 137999716098084) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 1130534362313244752) (lf 3326221) (lf 3326221))) (node (node (lf 118759605043336) (lf 900805694495195164) (lf 7674593222366639472676) (lf 118759605043336)) (node (lf 141300197695665) (lf 8456585274) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 1130522263121756172) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 999892584891760648) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 105559156588584) (lf 855785096081817648) (lf 11208532131)) (node (lf 15638012041) (lf 136352864600136) (lf 15638012041) (lf 15638012041)) (node (lf 15906676909) (lf 16845832224) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 999890386136907788) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 7674755338759085572108) (lf 548883)) (node (lf 94569074278532) (lf 1117009263874179112) (lf 8560262124484747264048) (lf 94569074278532)) (node (lf 1679437) (lf 13690945612) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 134702523777060) (lf 1007715) (lf 1007715))) (node (node (lf 81000833945388945089052676) (lf 9329000506) (lf 999889287296352278) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 94566456410156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632852) (lf 868438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056413) (lf 138002266783818) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 15436177510) (lf 999917874867535898) (lf 12013707411)) (node (lf 1107989974287270054) (lf 8456585268) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123160269275294) (lf 1130494775062216712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244315) (lf 6124985639985762959368) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 1008892084881113116) (lf 122056797110308) (lf 18143888187405)) (node (lf 14295867593) (lf 1008911876761583680) (lf 14295867593) (lf 14295867593)) (node (lf 135805726941351) (lf 138003608666132) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 7969930263337716285448) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 81368558338068) (lf 1597603)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 1044949475108126800) (lf 22542605918217)) (node (lf 1695823) (lf 1117004866230616140) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 1026930675263766600) (lf 936849887629803542) (lf 647185)) (node (lf 12819243183) (lf 1116987273641803820) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419557713690646) (lf 136347495776346) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1720444884832141374) (lf 1130522266477199422) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14295408787) (lf 85767678656540) (lf 1044928579017981984) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 112157300195386) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441489) (lf 134705073684488) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326247) (lf 999881589775319048) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 10469851164) (lf 122058140074022) (lf 2214846491)) (node (lf 56629748359235) (lf 918844282260521032) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139051561) (lf 137998776188950) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539291) (lf 666609715362562060) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 327691) (lf 1044936278552674324) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 864785690750566444) (lf 972888576092618822) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 8486511196778003169364) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 1103509463195516966) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 116557293109332) (lf 7969930271034297679894) (lf 1695879)) (node (lf 106114751783085) (lf 954875276826345524) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272265) (lf 136354743648356) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 1130517869235929162) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 85767947239452) (lf 14898741280) (lf 14563860629)) (node (lf 12953575583) (lf 126450683035706) (lf 12953575583) (lf 12953575583)) (node (lf 1035953273856082082) (lf 1130496974353940492) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424565) (lf 7674584199774221926408) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 5771788328) (lf 122058140106794) (lf 53330676293661)) (node (lf 57729259986953) (lf 1008916274808094792) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1130517866014703642) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 101164465258508) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205152083120300038) (lf 126452897726516) (lf 7010456384819777716246) (lf 9740205152083120300038)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 8781695125257353756746) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 7114276950) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136904835801273) (lf 1103486374122078256) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731940489) (lf 9060565082) (lf 747682205236772890) (lf 9731940489)) (node (lf 1387172460461703188) (lf 704564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321749) (lf 138001460928574) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 1130534362850115672) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 918820091930968092) (lf 7969759141945038684196) (lf 50031738724379)) (node (lf 1153027620231151792) (lf 900825484362317888) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616135) (lf 1130534357749841932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 7969786148149640167432) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 954873077803057192) (lf 972878686393663536) (lf 11476983971)) (node (lf 1044953874766045320) (lf 8412670172889455689804) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61030076833871) (lf 134703730999328) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473785) (lf 8560054939110678544396) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 9060401163) (lf 999917873928011788) (lf 1138821)) (node (lf 1026915284114751620) (lf 7114244136) (lf 122058542874686) (lf 1026915284114751620)) (node (lf 12249124504285601153036) (lf 1008918473831350348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 811059) (lf 134701180829732) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 136348770959418) (lf 7969741119849947774998) (lf 112710479126669)) (node (lf 3288719403) (lf 11543461932) (lf 3288719403) (lf 3288719403)) (node (lf 14564368595) (lf 1032278) (lf 14564368595) (lf 14564368595)) (node (lf 2105565) (lf 138003206307928) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 1106026) (lf 101166075904032) (lf 14161207443)) (node (lf 1107989973884518550) (lf 918839882200645690) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332555735073) (lf 134702523547656) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178785) (lf 666607516339306504) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 1116978477548617756) (lf 8781695104366632828964) (lf 103914386186389)) (node (lf 15369576581) (lf 126456722931776) (lf 15369576581) (lf 15369576581)) (node (lf 1108013067185963174) (lf 1130488178931875862) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 8560262102494514708488) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 9328607272) (lf 828752501322055700) (lf 1409359877)) (node (lf 57727112241161) (lf 15435874344) (lf 130856783380590) (lf 57727112241161)) (node (lf 5302214727) (lf 1035944469373567060) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 134702523793446) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 13422878792) (lf 855766397270605846) (lf 647215)) (node (lf 16040452267) (lf 1116987274044571692) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 1026943867457142880) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248821441) (lf 1130534361105285182) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295408773) (lf 7084324429206577840156) (lf 972874282441244704) (lf 14295408773)) (node (lf 105565801250972) (lf 116554004594746) (lf 105565801250972) (lf 105565801250972)) (node (lf 1153045214564909264) (lf 1103512759717183496) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244331) (lf 693629114103578632) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 94561892663336) (lf 936839987327451174) (lf 4228112411)) (node (lf 56630687883331) (lf 8265096218100487585864) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 1130531059885998102) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 999880490532110348) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 900814492802809900) (lf 972858889278636052) (lf 73735)) (node (lf 783720904639398026) (lf 1116987273641410604) (lf 122059749982278) (lf 783720904639398026)) (node (lf 12396576851988690042896) (lf 1026937270387376212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 1130500274902138922) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842271574581133446) (lf 116557293273172) (lf 8560262110191096102934) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 112157300195380) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133398212635) (lf 136354877866086) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 138003609108554) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 864776896402423836) (lf 972891874627551264) (lf 12416360585)) (node (lf 175926223028272) (lf 123152416636986) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 138001058463756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 7010510420318724866056) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 6040272936) (lf 972870983906541610) (lf 87046201075363972919820304)) (node (lf 57730333745161) (lf 8486529204579442917448) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1130534358689366042) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 122055186186252) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 9060728884) (lf 8559982887014198624278) (lf 1138699)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 1071984269562069096) (lf 103915460059301)) (node (lf 5839167571) (lf 1026943867054456918) (lf 5839167571) (lf 5839167571)) (node (lf 9187586568371679461560) (lf 1103492971191943216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14026940553) (lf 136348502523994) (lf 792718201510559770) (lf 14026940553)) (node (lf 12416606375) (lf 125351037190196) (lf 12416606375) (lf 12416606375)) (node (lf 6241820701) (lf 1103458883646619656) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 1103512766159634536) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 918820093004709916) (lf 792723699068698660) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 1130493676355878932) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 936849886690279432) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 954875276826345512) (lf 7674701315354766327856) (lf 15235113123)) (node (lf 58829979639883) (lf 9150539935839179931724) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 134704670638112) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 7969786150348663422988) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 122058139861004) (lf 155653)) (node (lf 29140078370853) (lf 13690830888) (lf 1044931877553094704) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 112157300277324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 138004682096672) (lf 16040706222) (lf 16040706222))) (node (node (lf 1155211) (lf 116557561364538) (lf 936831191234117654) (lf 1155211)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 123153758814294) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 138003608895536) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 15033171979) (lf 1044936278955327514) (lf 1812111379)) (node (lf 16577405095) (lf 15301640244) (lf 16577405095) (lf 16577405095)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 6124949611188743929864) (lf 3211543) (lf 3211543))) (node (node (lf 86871888846986) (lf 8265096193911231774748) (lf 101166076182564) (lf 86871888846986)) (node (lf 14161633475) (lf 954868682575216704) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 1130500273425743892) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 999903580008202248) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 900805696709787676) (lf 828747003763834900) (lf 1335431)) (node (lf 10847144904496058220550) (lf 126450683035688) (lf 127555697705030) (lf 10847144904496058220550)) (node (lf 14832771277) (lf 125358016593996) (lf 14832771277) (lf 14832771277)) (node (lf 2007267) (lf 1130517866685792292) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 828759098526138390) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 125355869110316) (lf 4228243499) (lf 4228243499)) (node (lf 14832803989) (lf 1117015860944044122) (lf 14832803989) (lf 14832803989)) (node (lf 1941725) (lf 134706147819630) (lf 1941725) (lf 1941725))) (node (node (lf 29139004465171) (lf 16643981323) (lf 101166210138144) (lf 29139004465171)) (node (lf 34638576115755) (lf 12885426234) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401054597152) (lf 137997836664840) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195173) (lf 675614713043927048) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 8412724189696705167388) (lf 7969786164642314584102) (lf 846763051944411276)) (node (lf 1026937276964864194) (lf 136352327729216) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 57731273498697) (lf 1130496975025029142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 666609712812425228) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 116557292929064) (lf 7674593213570546450452) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 918828887084269612) (lf 7969903271426765963326) (lf 10920940892388331929636)) (node (lf 16040730831) (lf 1008922871206723668) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 137999849930790) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 972859988790263830) (lf 1433745)) (node (lf 1450033) (lf 105560230330420) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 123153758896224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 134704670638150) (lf 3227907) (lf 3227907))) (node (node (lf 1252047976952643590) (lf 85767678754844) (lf 118759604551712) (lf 1252047976952643590)) (node (lf 69823350956063) (lf 1117009263874179130) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 1130484879725854732) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 74771488571400) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 1008900880973791272) (lf 999913477626265638) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 109958277021768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542600) (lf 1130496975293464602) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 6272586616372495335436) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 9328607284) (lf 999913476418306068) (lf 1237127)) (node (lf 1417261) (lf 8412616112101741101100) (lf 127558247841862) (lf 1417261)) (node (lf 123709085573321) (lf 1035944470984310868) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 1130517867088445482) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 125353386082390) (lf 101165404782618) (lf 5435957261)) (node (lf 3959857203) (lf 1008922871206674484) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 136347898544234) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 138003609157712) (lf 3178765) (lf 3178765))) (node (node (lf 118757323341960) (lf 7527172387765978988572) (lf 6494001601647080685604) (lf 118757323341960)) (node (lf 106115691389105) (lf 15435874362) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789605) (lf 1130514566540247052) (lf 15369789605) (lf 15369789605)) (node (lf 3309887) (lf 999890385868472328) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 8456192040) (lf 8560262121186212380714) (lf 2886000675)) (node (lf 14027399305) (lf 13422641224) (lf 14027399305) (lf 14027399305)) (node (lf 7315693613) (lf 134701985955872) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 828753600296828940) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 936825693676290060) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1008922871206674472) (lf 8560226095687728234544) (lf 88255274378863047984037892)) (node (lf 113263389532298) (lf 1008918473160212556) (lf 113263389532298) (lf 113263389532298)) (node (lf 974947) (lf 1103478676735262756) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 9328869434) (lf 828752501456273430) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1035922479141011500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132995624981) (lf 125352782102614) (lf 51132995624981) (lf 51132995624981)) (node (lf 1711434936395595868) (lf 138001461477438) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5570224147) (lf 125353386295396) (lf 1044919782925189146) (lf 5570224147)) (node (lf 12819161239) (lf 126452293746740) (lf 12819161239) (lf 12819161239)) (node (lf 123160269275294) (lf 1103472077786349576) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 5534689829625983565832) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 9150539909450900865052) (lf 1071957877390688292) (lf 18143888236565)) (node (lf 14295867587) (lf 1116998268757917760) (lf 14295867587) (lf 14295867587)) (node (lf 131407277777063) (lf 1130514567077117972) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 1044909887320539144) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 1035913685531148316) (lf 999883789603913748) (lf 1597579)) (node (lf 15503581351) (lf 8456454184) (lf 1071967774337515594) (lf 15503581351)) (node (lf 14832738445) (lf 1117004865827848268) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 1103509463061299236) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 109960223178824) (lf 999895884366217238) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 126450951569498) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975227967) (lf 1130514569895690302) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10182836931262867980292) (lf 136348502573176) (lf 1044926379994693664) (lf 10182836931262867980292)) (node (lf 11585104751532957909034) (lf 112156226453562) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490649) (lf 1130517864806744072) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 828744803935240200) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 1035913683316555804) (lf 909828290939273254) (lf 8117414155484147122316)) (node (lf 1026937276964814980) (lf 918844280918343752) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 57731273269289) (lf 138001058545686) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 6493920523659648335884) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 9329000488) (lf 101165002440724) (lf 10000375941)) (node (lf 58827831894059) (lf 11543150636) (lf 999917877283455038) (lf 58827831894059)) (node (lf 1071978771065200842) (lf 1117009263874228308) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007269) (lf 1130517866820010022) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 7969903249436533407766) (lf 1695883)) (node (lf 11215841098488869093392) (lf 1008916274136809524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272277) (lf 126459138850916) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 134706147213382) (lf 3293443) (lf 3293443))) (node (node (lf 1302679) (lf 1116978477548339228) (lf 1044939574134423584) (lf 1302679)) (node (lf 11732696719620923834398) (lf 136347495612474) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789603) (lf 1103472078054785036) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 1044909887320227848) (lf 3326257) (lf 3326257))) (node (node (lf 35736342749213) (lf 1116987273641295912) (lf 828759099868315690) (lf 35736342749213)) (node (lf 44535120453641) (lf 109958277054536) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084387) (lf 134700509741082) (lf 61030211084387) (lf 61030211084387)) (node (lf 3228009) (lf 7969687071156861091852) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740061023700435124228) (lf 5771788299) (lf 1044957169273602068) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 900814491930394668) (lf 8560262138778398425162) (lf 59926403964965)) (node (lf 1008921229322191048) (lf 136353669906516) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988130267224) (lf 1130531061228175402) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288604689) (lf 136348502523990) (lf 972862187813208090) (lf 3288604689)) (node (lf 1466515) (lf 116556688949300) (lf 1466515) (lf 1466515)) (node (lf 6241869909) (lf 134701181263908) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 134705074339928) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 109961632350236) (lf 7969741127546529169444) (lf 1269787)) (node (lf 869299194305118384) (lf 16643981370) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041039229092) (lf 138003608600588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 828759097586614280) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 1008911876090232872) (lf 101166881488944) (lf 11476967587)) (node (lf 128107668971721) (lf 13422805064) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906480301) (lf 138001460477984) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 828755799320117260) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 7969930265536739541004) (lf 548899)) (node (lf 125355869642914) (lf 123151745466408) (lf 8781623053369664536624) (lf 125355869642914)) (node (lf 59928820162635) (lf 1117004865827717196) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007699) (lf 138001058660388) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017446539126980612) (lf 475147) (lf 828753600967917590) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1008900880974168108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623764) (lf 136347495776342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056381) (lf 134704134553680) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 8560262112390119358490) (lf 14161191059)) (node (lf 1107989974287270038) (lf 16643981364) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14966964382) (lf 1130496974085505032) (lf 14966964382) (lf 14966964382)) (node (lf 3293467) (lf 6493920521460625080328) (lf 3293467) (lf 3293467))) (node (node (lf 10478164982626875818004) (lf 1026906483659030556) (lf 7969930278730879074340) (lf 10478164982626875818004)) (node (lf 15369609417) (lf 9150593972437638709312) (lf 15369609417) (lf 15369609417)) (node (lf 1108016365787996386) (lf 1103509461987557396) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375445) (lf 999913475612999688) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 94560953106439) (lf 936830091722489876) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 15301640232) (lf 122060287705176) (lf 57727112241189)) (node (lf 5436465227) (lf 116554273046612) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 1103478676869480486) (lf 2056403) (lf 2056403))) (node (node (lf 253959) (lf 1035937874518523976) (lf 122058139942934) (lf 253959)) (node (lf 16040468655) (lf 94566456573996) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 8456585306) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075838) (lf 138003609010238) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 117108525670547) (lf 85767947091996) (lf 101166881308704) (lf 117108525670547)) (node (lf 12953559213) (lf 13690830906) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 138003608567816) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457321) (lf 8559964864919107715080) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 85770363551772) (lf 1044936279760633894) (lf 2214846487)) (node (lf 47834058006599) (lf 112163608428616) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 1130514567211335702) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 1138728) (lf 7674701299961603538964) (lf 1220741)) (node (lf 90068884532267570048622602) (lf 94564040261676) (lf 1044946171204288582) (lf 90068884532267570048622602)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 1130531060959739942) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 14228185172) (lf 999913476552523798) (lf 1433759)) (node (lf 106114751766673) (lf 112155958018100) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 15301853284) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 1103500669518282826) (lf 3514795) (lf 3514795))) (node (node (lf 12416376969) (lf 1008892084880883740) (lf 127550328717344) (lf 12416376969)) (node (lf 105565935485086) (lf 7114276922) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 1103478675124649996) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7969732104954111623176) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293649) (lf 426024) (lf 1044936280029069354) (lf 53330676293649)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 1130522264061280282) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 76970511826956) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9731907717) (lf 1105972) (lf 693636810684973078) (lf 9731907717)) (node (lf 103915728511147) (lf 8412634126500250615852) (lf 999917878491414608) (lf 103915728511147)) (node (lf 1008921229322158224) (lf 737366) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812360920) (lf 1130507971886301232) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11879456909) (lf 737287) (lf 7674593216869081333786) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 136347495612468) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321741) (lf 138002266234954) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 134705745477736) (lf 3293455) (lf 3293455))) (node (node (lf 50029859659795) (lf 8265060165114212745244) (lf 8560054952304818077732) (lf 50029859659795)) (node (lf 1153027620231119024) (lf 8265042170506912530496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616103) (lf 1130488178797658132) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 855785093397463048) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 109956934729768) (lf 122058140155952) (lf 12013854883)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 138002265882656) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 828759097855049740) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 8560262104693537964044) (lf 1204357)) (node (lf 125355869642884) (lf 704552) (lf 1044939579503476798) (lf 125355869642884)) (node (lf 12249124504285802504204) (lf 123158993305676) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 679987) (lf 137999715713060) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 9060728890) (lf 999890386807996438) (lf 112711552868493)) (node (lf 3288719399) (lf 1116987273641672748) (lf 3288719399) (lf 3288719399)) (node (lf 14832804051) (lf 136347898544214) (lf 14832804051) (lf 14832804051)) (node (lf 2105533) (lf 16443490488) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 1138794) (lf 855774093314916384) (lf 12013756563)) (node (lf 1581241) (lf 954868679756480570) (lf 1581241) (lf 1581241)) (node (lf 53332287299617) (lf 138001058430984) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 7674512142180183867400) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 1026906483659063324) (lf 828755801064947750) (lf 103914386186381)) (node (lf 15369674957) (lf 1035933475868033088) (lf 15369674957) (lf 15369674957)) (node (lf 1108016365787996326) (lf 137998775877654) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539285) (lf 1044957168468295688) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 105562176487464) (lf 738671707447132180) (lf 2483101701)) (node (lf 26940786647049) (lf 868392) (lf 1071984267011932264) (lf 26940786647049)) (node (lf 7449731147) (lf 116555346788436) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 101166210834470) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1117002667811340360) (lf 7674701301061115166742) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 116553870164020) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348809) (lf 125359358771296) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303889002688) (lf 134703730999366) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 1044931877552914464) (lf 954848892909928580)) (node (lf 1564735) (lf 116554273030202) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 1130534357481406472) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260715) (lf 738665108095631368) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 864785690750451752) (lf 972868784883286054) (lf 4228112407)) (node (lf 56630687948871) (lf 954873079279550536) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659657) (lf 1130534358420930582) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 8559955859918876213260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 11543863340) (lf 122055723368468) (lf 188423)) (node (lf 783720904639398026) (lf 864785693569187884) (lf 1044949469739221062) (lf 783720904639398026)) (node (lf 12396644407632502292496) (lf 125358553464916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 138001058709546) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 9060434006) (lf 8781623039076013375510) (lf 1187857)) (node (lf 864788446912544912) (lf 13690830900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 15436071014) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 1103509465611436106) (lf 3227913) (lf 3227913))) (node (node (lf 14563844233) (lf 864776897476165660) (lf 1044949469739221024) (lf 14563844233)) (node (lf 175926223028256) (lf 15033172026) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604255219359170596) (lf 1130507969470382092) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391803) (lf 747672309632122888) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225552) (lf 126450682773544) (lf 1044928579018211370) (lf 10625756967207516225552)) (node (lf 12101532535098593321030) (lf 1026930673317609544) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7315742821) (lf 134701180551200) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 6493992581253686394892) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 109955995090955) (lf 765694402843901974) (lf 106507)) (node (lf 95119232770189) (lf 918828890439909420) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1035951066443415638) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 1130514568956166192) (lf 2056315) (lf 2056315))) (node (node (lf 14027202705) (lf 136348770959450) (lf 7969786158045244817434) (lf 14027202705)) (node (lf 12819308711) (lf 737332) (lf 12819308711) (lf 12819308711)) (node (lf 6241755165) (lf 1130480481410842632) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 1130534363923857512) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 112160655638556) (lf 7453277329477995986980) (lf 85232590957989897477251082)) (node (lf 5570617411) (lf 112163071557696) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 1103473178103300116) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 972878683709308936) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 112155958018088) (lf 7969849220534656024624) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 954875279644983372) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 16443490336) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375485) (lf 999895883695128588) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 1044936278015803404) (lf 286725)) (node (lf 55528357437477) (lf 1117004865827602472) (lf 7674755358550294872112) (lf 55528357437477)) (node (lf 113813212455107) (lf 13690912844) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 1103473179177041956) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 9060401210) (lf 972859988789952534) (lf 1269899)) (node (lf 130304007577741) (lf 9150539918246993887276) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 125351439925334) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 1103509463866605616) (lf 1007725) (lf 1007725))) (node (node (lf 3422724115) (lf 1117015861950873696) (lf 909811792090808346) (lf 3422724115)) (node (lf 12819259559) (lf 1117018059967332404) (lf 12819259559) (lf 12819259559)) (node (lf 14832803997) (lf 1130488177992351752) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 828739306377019400) (lf 3227927) (lf 3227927))) (node (node (lf 85772310036618) (lf 8486457122796149047324) (lf 936849888569327652) (lf 85772310036618)) (node (lf 15235375299) (lf 1008911876090413120) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 1130507970007253012) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 936823494653034504) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 954848891969896476) (lf 693635711173345300) (lf 1597575)) (node (lf 10847144907794660253702) (lf 7114276904) (lf 130854232637510) (lf 10847144907794660253702)) (node (lf 15906513101) (lf 1026932873683042380) (lf 15906513101) (lf 15906513101)) (node (lf 2007251) (lf 1103500666968145956) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 1116998268757737479) (lf 792716002487304214) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 123153758814298) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941693) (lf 138004682702958) (lf 1941693) (lf 1941693))) (node (node (lf 46732801122323) (lf 16644137080) (lf 91264163037216) (lf 46732801122323)) (node (lf 34638576115739) (lf 1116998268757737530) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025212121) (lf 1103492968507588616) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 6051207670890045292552) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 8560081975002093977638) (lf 990878240020267148)) (node (lf 954875284611940484) (lf 12885934144) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 57731273498665) (lf 1103478675795738646) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277145) (lf 6051198665889813790732) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 9060401192) (lf 999890386673778708) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 94563771777068) (lf 8560199081786545356862) (lf 10920940892388331913224)) (node (lf 14966972619) (lf 1026937269984641108) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1103492970520854566) (lf 958549) (lf 958549))) (node (node (lf 1695889) (lf 116557292945492) (lf 122055857586198) (lf 1695889)) (node (lf 35737416622121) (lf 1116998268757737524) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 136354475212896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 16443490374) (lf 3252619) (lf 3252619))) (node (node (lf 1252047977422446598) (lf 85767947190300) (lf 14899675168) (lf 1252047977422446598)) (node (lf 69823216705583) (lf 116556688949306) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181459491) (lf 1130485979237498892) (lf 7181459491) (lf 7181459491)) (node (lf 3244337) (lf 909801896485847048) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 8560226090190170095654) (lf 14966579351)) (node (lf 1646665) (lf 13422477384) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1130500273828397082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 828747003226963980) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 109955995041803) (lf 8560226080294565445652) (lf 1368199)) (node (lf 26941055131685) (lf 900814490588217388) (lf 1071984262045827142) (lf 26941055131685)) (node (lf 123709085556937) (lf 14227947604) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543863466164312) (lf 1130522265135022122) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731785) (lf 126452897726550) (lf 855768595756744730) (lf 2214731785)) (node (lf 3557187619) (lf 1026937269984591924) (lf 3557187619) (lf 3557187619)) (node (lf 12765696388194831515674) (lf 16644030584) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 1103509466014089296) (lf 3195149) (lf 3195149))) (node (node (lf 118759605059732) (lf 900805693153017884) (lf 828753601907441700) (lf 118759605059732)) (node (lf 141300197744817) (lf 868410) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1130517865075179532) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8560036922513145774088) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 900825483422728232) (lf 8781623050071129653290) (lf 3422904355)) (node (lf 15638143177) (lf 1117002666804592712) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 138000520839200) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 747674508655378444) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 122055186497548) (lf 548875)) (node (lf 125905692565667) (lf 1035944469373550632) (lf 8781587024572645507120) (lf 125905692565667)) (node (lf 112163810721930) (lf 1026932871938129996) (lf 112163810721930) (lf 112163810721930)) (node (lf 974931) (lf 792723702625468452) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 7114014727) (lf 7674584207470803320854) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 11543429164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076821) (lf 15435874390) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105595) (lf 16443179078) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 15436144742) (lf 7674755346455666966554) (lf 10134659219)) (node (lf 16577454231) (lf 868404) (lf 16577454231) (lf 16577454231)) (node (lf 15034212510) (lf 1130493675550572552) (lf 15034212510) (lf 15034212510)) (node (lf 3162395) (lf 666607513789169672) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 954848891365916700) (lf 936838887815823396) (lf 18143888236557)) (node (lf 15369609411) (lf 105560230543424) (lf 15369609411) (lf 15369609411)) (node (lf 135805324288167) (lf 1130517865612050452) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 7674755336560062316552) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 8559982885914686996500) (lf 1335443)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 972891881070067792) (lf 1035923583015338118)) (node (lf 15906480269) (lf 136353133035596) (lf 15906480269) (lf 15906480269)) (node (lf 2023635) (lf 1103512761596231716) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 109957203165195) (lf 8560081966206000955414) (lf 253969)) (node (lf 11879702699) (lf 1035922480751755308) (lf 11879702699) (lf 11879702699)) (node (lf 12618104419557713788998) (lf 15435874394) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141422) (lf 1130517868430622782) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10182981046450943836164) (lf 918820090991149084) (lf 93463186325536) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 1008918473160097850) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490641) (lf 1103500665089097736) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 675614715594063880) (lf 3260711) (lf 3260711))) (node (node (lf 990895282651824268) (lf 126454307012636) (lf 936849888703545382) (lf 990895282651824268)) (node (lf 1026937276964864132) (lf 918844281186779208) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 66527500738633) (lf 1130507970141470742) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 828743704692031500) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 327687) (lf 936849887495585812) (lf 11074117765)) (node (lf 58827831861283) (lf 1116987273641361452) (lf 8560262132181328658494) (lf 58827831861283)) (node (lf 1712209) (lf 116556688998484) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 1103500667102363686) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 1026937272333533268) (lf 999910178017591318) (lf 1302663)) (node (lf 11215908654132681342992) (lf 109958276907060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368585) (lf 15301689444) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 138004682096710) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 864776894657544220) (lf 114354578571296) (lf 10134659209)) (node (lf 11732696719070832476190) (lf 123151745499194) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007363) (lf 1130493675819008012) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 1071931485487104008) (lf 3375413) (lf 3375413))) (node (node (lf 53328528793629) (lf 94566456066088) (lf 7969786166841337839658) (lf 53328528793629)) (node (lf 57730333745223) (lf 13422510152) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084331) (lf 137999044624410) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309929) (lf 747674506507845644) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205138888510980100) (lf 9060433972) (lf 8781695095570539806740) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 8781623067663315697738) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 14228111444) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185305) (lf 1130534359763107882) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5436088337) (lf 9060728918) (lf 6493992588950267789338) (lf 5436088337)) (node (lf 29140480991253) (lf 123151745466420) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 137999850315814) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 1103509466550960216) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 7822338307344378200092) (lf 6494019616045590200356) (lf 32437539397651)) (node (lf 9445602264933595545776) (lf 1032250) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1103509461450686476) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 792708305905909768) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 12885426216) (lf 909828291610361904) (lf 12013838499)) (node (lf 128107132035209) (lf 954875277229064268) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 16442245152) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 7453250294686092181516) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060024331) (lf 999913475881435148) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 125351037157416) (lf 8781695110963702595632) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 112158642487372) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 1103486373316771876) (lf 1007667) (lf 1007667))) (node (node (lf 81000834017453136398098442) (lf 1138746) (lf 747680006213517334) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 1026915279752085548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262509879316) (lf 8456585302) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105589) (lf 138002669437008) (lf 2105589) (lf 2105589))) (node (node (lf 10403111059) (lf 126452897923174) (lf 747687700647411744) (lf 10403111059)) (node (lf 1107986675349635222) (lf 1032244) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1843297) (lf 1103478674856214536) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 828743704423596040) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875768844) (lf 85769021210652) (lf 8560226089090658467876) (lf 10478164982626875768844)) (node (lf 15369674953) (lf 1026926275271098432) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266394278) (lf 1130531059751780372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 8560226073697495678984) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 94560953106443) (lf 972858889278324756) (lf 1089541)) (node (lf 26940786663433) (lf 1117018059967332392) (lf 1044953873154637912) (lf 26940786663433)) (node (lf 5436465223) (lf 1008922871206690900) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1130500274633703462) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 109960223342664) (lf 1044936278686892054) (lf 385055)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 16643981402) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 1103509464806129726) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312389) (lf 10469310492) (lf 96761721258016) (lf 10537312389)) (node (lf 12953559197) (lf 1117004865827602490) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1103509461182251016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162411) (lf 693629111553441800) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 136349911810076) (lf 1071957877524906022) (lf 4228128799)) (node (lf 56630151028807) (lf 954873077937373256) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282128667113555558440) (lf 138003608682518) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 7674512144379207122956) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1351813) (lf 136348502523944) (lf 8560145015501272629268) (lf 1351813)) (node (lf 90068884532267569981440010) (lf 94565114003500) (lf 1071967769371164742) (lf 90068884532267569981440010)) (node (lf 53331750363153) (lf 9150593983432754987092) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 1103512761730449446) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 14228217940) (lf 8560226081394077073430) (lf 1695903)) (node (lf 864788446912544912) (lf 112156226453556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 15435907174) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 1130522267282505802) (lf 3383707) (lf 3383707))) (node (node (lf 14563860617) (lf 85769020981276) (lf 936859778536783904) (lf 14563860617)) (node (lf 1581121) (lf 737338) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 1130500272888872972) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506485) (lf 6494001586253917896712) (lf 3506485) (lf 3506485))) (node (node (lf 10625612834976808796176) (lf 136347495333928) (lf 7674701312056231444522) (lf 10625612834976808796176)) (node (lf 48933703852041) (lf 9150593976835685220424) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 138003608715290) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244399) (lf 936825693675978764) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13490069641) (lf 1138740) (lf 7674539171474529533974) (lf 13490069641)) (node (lf 97318390292621) (lf 918828889097732140) (lf 8560262142076933308496) (lf 97318390292621)) (node (lf 1008921229187940496) (lf 136347495645270) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812360888) (lf 134701986136112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14026940557) (lf 737291) (lf 7969741122048971030554) (lf 14026940557)) (node (lf 1387172460461588500) (lf 8456421428) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321693) (lf 16846143605) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 138004280361064) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 8412634117704157593628) (lf 828759099465662500) (lf 50031738740763)) (node (lf 1153027620096901296) (lf 900825485704495168) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273252903) (lf 137998641659924) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 101164197134344) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 1035937872303685672) (lf 1044936280431722544) (lf 15235080355)) (node (lf 50032947060803) (lf 954875278302806092) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324271) (lf 134704133701664) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 792710504929165324) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 675621312663830548) (lf 1335429)) (node (lf 1368103) (lf 136347495612456) (lf 114361557975110) (lf 1368103)) (node (lf 14027432139) (lf 9150593979034708475980) (lf 14027432139) (lf 14027432139)) (node (lf 111830139851395718072385586) (lf 1103492970386636836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95118293049477) (lf 105562176667712) (lf 765694404723032086) (lf 95118293049477)) (node (lf 4228259887) (lf 1008900881645305900) (lf 4228259887) (lf 4228259887)) (node (lf 14295916693) (lf 1026943867054456922) (lf 14295916693) (lf 14295916693)) (node (lf 2007277) (lf 16846143672) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 136348770959466) (lf 90164651393056) (lf 14161240211)) (node (lf 16711688377) (lf 105558888153146) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323098192) (lf 1103486371437723656) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244321) (lf 999880490263674888) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 1035913683048022044) (lf 828759099599880230) (lf 121506572230797)) (node (lf 14295867525) (lf 12885770304) (lf 14295867525) (lf 14295867525)) (node (lf 1108016365720846502) (lf 1103472078725873686) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 1071978766232567816) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 57727649128485) (lf 16643981352) (lf 936853181466984510) (lf 57727649128485)) (node (lf 7449731143) (lf 14227783764) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 138001058676774) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 109960223506504) (lf 7969849206241004863510) (lf 1187979)) (node (lf 16040452263) (lf 7114014772) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 9150612004428334268512) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 138002265882694) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 9150359765465805717532) (lf 12348604448) (lf 1237015)) (node (lf 35738356244527) (lf 1008922871206674490) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 666609718516678668) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 747672307484590088) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 954857684640038952) (lf 122056931328038) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 116561655005256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 137999044313114) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 8781316788803793485836) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 1044916484390305812) (lf 319495)) (node (lf 95669055742090) (lf 105564659515436) (lf 122060286918726) (lf 95669055742090)) (node (lf 12396644407632502259728) (lf 9150611997831264501844) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 1130507971483648042) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 6040502283) (lf 1044957169407819798) (lf 1140957193)) (node (lf 105564995960976) (lf 1117004865827602484) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696388745191374922) (lf 1117019159881777254) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260681) (lf 1103512764146368586) (lf 3260681) (lf 3260681))) (node (node (lf 14564139157) (lf 105563585773596) (lf 122060286918688) (lf 14564139157)) (node (lf 175926222913568) (lf 125351439925306) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426148) (lf 134699570216972) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506491) (lf 7453232278088559411208) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 7114014760) (lf 7674755355251759988778) (lf 1335331)) (node (lf 99135754527527676485877768) (lf 125357748158536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742797) (lf 137999715434528) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 828752500785184780) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 109960491499578) (lf 792716001010778134) (lf 221195)) (node (lf 130303739125925) (lf 954857684774584364) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 123152416637014) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 1103496269726875696) (lf 1040507) (lf 1040507))) (node (node (lf 936845489248239752) (lf 9060728922) (lf 101165405093914) (lf 936845489248239752)) (node (lf 12819308695) (lf 136347495645236) (lf 12819308695) (lf 12819308695)) (node (lf 15101305045) (lf 666607519493423112) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 5460866824533992112136) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 918820094346887196) (lf 7674638258362913259556) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 9150503900445091135552) (lf 1663171) (lf 1663171)) (node (lf 61029808136231) (lf 1130494775867523092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 122058139828232) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 112156226453544) (lf 936845484885590064) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 112156226535500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 16846143520) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 8560081960708442816524) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 7674701295563557027852) (lf 548869)) (node (lf 55528894308389) (lf 116554004594728) (lf 8560199074089963962416) (lf 55528894308389)) (node (lf 927853687049044106) (lf 1117004865827684428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130494776941264932) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 9060433978) (lf 122055857274902) (lf 1400971)) (node (lf 103915460010125) (lf 1008900880974135340) (lf 103915460010125) (lf 103915460010125)) (node (lf 116562394103954) (lf 15301640278) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007709) (lf 1103512762401538096) (lf 1007709) (lf 1007709))) (node (node (lf 5570207763) (lf 15301927012) (lf 936833390257684506) (lf 5570207763)) (node (lf 12819259543) (lf 125352782102580) (lf 12819259543) (lf 12819259543)) (node (lf 14832738461) (lf 134699301470216) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 7674476113383164837896) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 954848890023739420) (lf 122058140057636) (lf 86871821664394)) (node (lf 13758963907) (lf 105560230510656) (lf 13758963907) (lf 13758963907)) (node (lf 128108608643239) (lf 134700107087892) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 972852292208869384) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 85770967367708) (lf 7674539170375017906196) (lf 1204363)) (node (lf 10847144907794593103878) (lf 737320) (lf 122059348181066) (lf 10847144907794593103878)) (node (lf 14027432077) (lf 126457528238156) (lf 14027432077) (lf 14027432077)) (node (lf 2007219) (lf 134705073913892) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 1116998269764829248) (lf 7674638250666331865110) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1026915281496997932) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 125351439925338) (lf 48934106488855) (lf 48934106488855)) (node (lf 1810621) (lf 134702925660222) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 1106046) (lf 936839987327189024) (lf 46732801187861)) (node (lf 34638576050203) (lf 109958276907066) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 1130514566271811592) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 6124994647185017716744) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 125354795368476) (lf 855785095410728998) (lf 990895282651873428)) (node (lf 1026932878649868420) (lf 1116998269160849472) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 66527500755017) (lf 1130500273559961622) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 6124985642184786214924) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 123154362794024) (lf 828759098391920660) (lf 11074084997)) (node (lf 1400875) (lf 94564040212524) (lf 7969930293024530235454) (lf 1400875)) (node (lf 16040714443) (lf 116555346821204) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1130514568285077542) (lf 958517) (lf 958517))) (node (node (lf 1302667) (lf 116554004594699) (lf 1044917583901933590) (lf 1302667)) (node (lf 35737416605737) (lf 105561572507700) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 15033417824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 16846143558) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 1008892084880834588) (lf 127555697704992) (lf 10256777031044682629126)) (node (lf 69823216705567) (lf 123151745466426) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 1130488178260787212) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 936823494652723208) (lf 3260721) (lf 3260721))) (node (node (lf 14966841503) (lf 94565113888808) (lf 999917875672842278) (lf 14966841503)) (node (lf 48933703852103) (lf 1117002666804428872) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093896) (lf 138001058578458) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 693631313126834188) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 116553870114827) (lf 8781587009179482718228) (lf 1122313)) (node (lf 26941055131661) (lf 109962706092076) (lf 8560226109981379395658) (lf 26941055131661)) (node (lf 123709085556881) (lf 1117009263874359380) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 138003608846378) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 1106006) (lf 84667093221402) (lf 3288473609)) (node (lf 3557187603) (lf 14227767348) (lf 3557187603) (lf 3557187603)) (node (lf 1810525) (lf 137998105485324) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1130531063778312272) (lf 3244301) (lf 3244301))) (node (node (lf 118759605059720) (lf 900805693421453340) (lf 747687702794911780) (lf 118759605059720)) (node (lf 106115557171377) (lf 136347495776314) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 1103500665357533196) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 828755799051681800) (lf 3375425) (lf 3375425))) (node (node (lf 6644129827) (lf 105558888153128) (lf 1044957170749997098) (lf 6644129827)) (node (lf 14564270217) (lf 109959619362888) (lf 14564270217) (lf 14564270217)) (node (lf 15906676941) (lf 16443179040) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 7674593209172499939340) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 1044912086343794700) (lf 286739)) (node (lf 125905692565637) (lf 14227767336) (lf 999917876343930928) (lf 125905692565637)) (node (lf 113263322349706) (lf 112157300310092) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 1130500274499485732) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 7114014731) (lf 7969732112650693017622) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1116987273641639980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308438262711230546) (lf 126452293746774) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056429) (lf 16845832262) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 15435874315) (lf 7969930273233320935450) (lf 10403094675)) (node (lf 855785096216887446) (lf 136347495776308) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123160269275294) (lf 1103473177297993736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 6051198663690790535176) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 85767947468828) (lf 972867685371658276) (lf 15944730714125)) (node (lf 15369674947) (lf 12885639232) (lf 15369674947) (lf 15369674947)) (node (lf 131407143526567) (lf 1103500665894404116) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293521) (lf 999910177078067208) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 101165002129428) (lf 1597587)) (node (lf 26940786663461) (lf 15033172008) (lf 122059750834256) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 13691240524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1130534359360454692) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 109960491647048) (lf 101165136658454) (lf 385041)) (node (lf 11879702695) (lf 11543593004) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419557713788950) (lf 868442) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 1103500668712976446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537312403) (lf 954848888546983964) (lf 972870983906312224) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 1035940071326974010) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890961617) (lf 1130522262853320712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 7674521149379438624776) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1035913684658733084) (lf 972878685722574886) (lf 1302559)) (node (lf 47833655337027) (lf 8265060189303468556360) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500738601) (lf 134700241305622) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 7010429357724455305228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155205) (lf 1105960) (lf 122058139926548) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 94566456131628) (lf 8781623061066245931070) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 8412724220483030745172) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 138003608813606) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 8560199059796312801302) (lf 1433735)) (node (lf 11215908654132681310224) (lf 13422362676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 125352782151780) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 1103496271471706186) (lf 3326211) (lf 3326211))) (node (node (lf 12416376981) (lf 918820090991296540) (lf 118753161953312) (lf 12416376981)) (node (lf 12953575599) (lf 125351037190202) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 1130494775330652172) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 828752500516749320) (lf 3391797) (lf 3391797))) (node (node (lf 53328528777233) (lf 116553870114856) (lf 8560081977201117233194) (lf 53328528777233)) (node (lf 48933166964745) (lf 8412724213885960978504) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801099) (lf 1130514567479771162) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 792710503452639244) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 6040223755) (lf 693636808134836246) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 918828888023990316) (lf 1044957172897480778) (lf 11068532859376786243596)) (node (lf 941365585509941392) (lf 125351037190230) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 134702523875376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5436219409) (lf 126452897726554) (lf 828753601236353050) (lf 5436219409)) (node (lf 1387172460461703204) (lf 125351037157428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869853) (lf 138000118751274) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 1130531064315183192) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 918820091662532636) (lf 828755800930730020) (lf 50029725442067)) (node (lf 1153027620231151800) (lf 136347898544186) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273482311) (lf 1044912087619141644) (lf 57731273482311) (lf 57731273482311)) (node (lf 3547567) (lf 7674638242969750470664) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 1116998268757737512) (lf 936849889374634032) (lf 15235063971)) (node (lf 128107668906121) (lf 8265096220299510841420) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324327) (lf 16844898336) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 7969759128750899150860) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 112159246352395) (lf 8560226075896518934540) (lf 1106053)) (node (lf 125355399856260) (lf 126450683002920) (lf 972881985465417790) (lf 125355399856260)) (node (lf 59928820162573) (lf 8412724216084984234060) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 1130507971080994852) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 136348502523962) (lf 7674593214670058078230) (lf 95118293082253)) (node (lf 1433647) (lf 94565114265644) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711230484) (lf 16643981398) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2105581) (lf 134704671424600) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 868359) (lf 792723697592205344) (lf 12013723795)) (node (lf 1107989974287171734) (lf 136347898544180) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332555800657) (lf 1130500272620437512) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490077) (lf 7010429355525432049672) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 10469687324) (lf 999917875538624548) (lf 86322065875085)) (node (lf 14295834757) (lf 125357211287616) (lf 14295834757) (lf 14295834757)) (node (lf 1071984270166999206) (lf 1130534358286712852) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424597) (lf 999917873659576328) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 122055723057172) (lf 872488965)) (node (lf 57727649128487) (lf 125352782102568) (lf 127558248497256) (lf 57727649128487)) (node (lf 7449747535) (lf 1026937269984608340) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 101166210785318) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 109960491778120) (lf 1071957876451164182) (lf 647199)) (node (lf 12819226795) (lf 11543756844) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 1032282) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 1130531062570352702) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 936845484885409824) (lf 14295474325)) (node (lf 12684992669) (lf 112158642372666) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1130531058946473992) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 828747002958528520) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 10470015004) (lf 999903582021468198) (lf 2080595991)) (node (lf 56630687899719) (lf 954873078205808712) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757367775272) (lf 1103509462121775126) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440993) (lf 7969660049559096819724) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 9060728872) (lf 936830091722801172) (lf 1105927)) (node (lf 96218878664867) (lf 11543199788) (lf 972891874627551302) (lf 96218878664867)) (node (lf 101553310987325458780586000) (lf 1008922873220038740) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 1130534359494672422) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 1117009264881107028) (lf 999917874599100438) (lf 1695919)) (node (lf 105564995961004) (lf 1008918473160097844) (lf 105564995961004) (lf 105564995961004)) (node (lf 1117015867454554312) (lf 126452293779558) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178761) (lf 134705074225226) (lf 3178761) (lf 3178761))) (node (node (lf 14564139159) (lf 10469457948) (lf 972888576092618784) (lf 14564139159)) (node (lf 35738356162593) (lf 8456454202) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418583777378) (lf 134702523580428) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3522869) (lf 828753600028393480) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884652048) (lf 8456142888) (lf 7969849217236121141290) (lf 10625756950164884652048)) (node (lf 57729796874249) (lf 1008916276150272072) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288167125515646877738) (lf 1130531060154433562) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 972854491231813644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 136348502523956) (lf 7969687076654419230742) (lf 900799099506311300)) (node (lf 130304007577771) (lf 112161729380396) (lf 1044957173837004888) (lf 130304007577771)) (node (lf 1728595) (lf 8456454230) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 138000521019440) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879456905) (lf 1138778) (lf 8560054946807259938842) (lf 11879456905)) (node (lf 12819308723) (lf 123151745499188) (lf 12819308723) (lf 12819308723)) (node (lf 6241820749) (lf 138004682154094) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 138004683014254) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 8486421093999130017820) (lf 7010555471708161441828) (lf 50031738707987)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 1103472078591655956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 909828288926007304) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 13422362664) (lf 1071957878195994672) (lf 12013887651)) (node (lf 58829979623499) (lf 116561923440716) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 138002668584992) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 7674638245168773726220) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 85770967089180) (lf 7674521155976508391444) (lf 1597573)) (node (lf 10846892702916925472774) (lf 8456421416) (lf 118759604551750) (lf 10846892702916925472774)) (node (lf 114912724082829) (lf 1008918475173527628) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 1130514568150859812) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 105560230330379) (lf 7674611229068567592982) (lf 112710479093893)) (node (lf 7449485359) (lf 123156845821996) (lf 7449485359) (lf 7449485359)) (node (lf 14832836821) (lf 123152416637018) (lf 14832836821) (lf 14832836821)) (node (lf 2007261) (lf 134705745166440) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 9060728938) (lf 936838887815544864) (lf 7748434236364146507923)) (node (lf 2039993) (lf 105559156588602) (lf 2039993) (lf 2039993)) (node (lf 1585320401323098144) (lf 1130507969201946632) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277089) (lf 8559955857719852957704) (lf 3277089) (lf 3277089))) (node (node (lf 103914386137229) (lf 85769021243420) (lf 792724798580326438) (lf 103914386137229)) (node (lf 15369609349) (lf 1116998268758081600) (lf 15369609349) (lf 15369609349)) (node (lf 1908841) (lf 1130493676490096662) (lf 1908841) (lf 1908841)) (node (lf 3408215) (lf 5534689831825006821388) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 109960491499560) (lf 828753600833699860) (lf 2483134469)) (node (lf 57727112224777) (lf 1032232) (lf 1044939574134489150) (lf 57727112224777)) (node (lf 14027448523) (lf 1117009263874195540) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 1130507971215212582) (lf 2007157) (lf 2007157))) (node (node (lf 1187975) (lf 112159246434380) (lf 999903580947726358) (lf 1187975)) (node (lf 16040583343) (lf 475188) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 126458870415456) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 134704133701702) (lf 3187075) (lf 3187075))) (node (node (lf 1252017190627065862) (lf 918820090991247388) (lf 111063023042592) (lf 1252017190627065862)) (node (lf 69823350956091) (lf 116555346772026) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 792708304429383688) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 94563771711528) (lf 1044926379994955814) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 9150539933640156676168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1130493676758532122) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 7674521151578461880332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 94567329153068) (lf 7674755343157132083220) (lf 581639)) (node (lf 94569476931722) (lf 9150449846254446313516) (lf 1044953867785797702) (lf 94569476931722)) (node (lf 12396644407632368042000) (lf 1026937271729553492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040055) (lf 138000118366250) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 123154362794070) (lf 8781695096670051434518) (lf 2214731789)) (node (lf 105564995944592) (lf 116554004594740) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696388745191374874) (lf 16643981418) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449))) (node (node (lf 14564139145) (lf 9150449837458353291292) (lf 1044953867785797664) (lf 14564139145)) (node (lf 106115691421881) (lf 15301640250) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604257418583777316) (lf 137998105100300) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3522875) (lf 7674593206973476683784) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 475176) (lf 7969903260431649685546) (lf 2617548835)) (node (lf 14564335817) (lf 9150611991234194735176) (lf 14564335817) (lf 14564335817)) (node (lf 7315742765) (lf 137999849668640) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7969732107153134878732) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 112159514787898) (lf 855766396733489174) (lf 352267)) (node (lf 103915728511141) (lf 8265096202707324796972) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 15033172054) (lf 5839151171) (lf 5839151171)) (node (lf 1007723) (lf 1130517867491098672) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 1026943869403299936) (lf 936849887898239002) (lf 1204243)) (node (lf 16577454265) (lf 15033172020) (lf 16577454265) (lf 16577454265)) (node (lf 15101305037) (lf 1103463281693196296) (lf 15101305037) (lf 15101305037)) (node (lf 3293461) (lf 5682227753418909384712) (lf 3293461) (lf 3293461))) (node (node (lf 711654513434574986) (lf 954848888681562140) (lf 7969786163542802956324) (lf 711654513434574986)) (node (lf 1728707) (lf 954868681233039424) (lf 1728707) (lf 1728707)) (node (lf 65427854647335) (lf 1130496974890811412) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 1044936277747367944) (lf 3162443) (lf 3162443))) (node (node (lf 29139809902627) (lf 1008918473160097832) (lf 972874282441424944) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 1008918473160179788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 134705744511008) (lf 16040902830) (lf 16040902830)) (node (lf 3416479) (lf 101164465569804) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p39254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ec41a813f0e021afc38c81d70a2a4c52971ce572566092c1408e89046a09ec73681e305324cb497152c785924b1c10f53538fee1c9a9a8d2b304960a04349868d06a64d3e18d8374a69b1fe438752b384964d2c15892b3049a0d4a959c24b25664d2e349868f05220a5404382b7268d4d1612586930d1e02f406080c306a60b4c9a2829126930a549a3c1eb04c14d1612580c101860d4c1698e8906aa031405e82630d261a3404d80f501e2102c7748e0306ea34ec76f931b05f601640408e57053608d49845343888a144a9a0c7f70ee14cfe387933d8ff21bb2125c24b1d494cee35f93398e32075a67bc6930d1a33da99bc35301b20d54218933583aa4cbe05d930b0e314cae0428182a60b4c140c680831ae14c9e31a862900c6019418a424ba64e092c744836306a6030416a424b937239b412582651c5e099c6b8804d01060a649938e0326364ccc69d932f0312028c060818305fa0bec6ec8dbb1cae04240f1932aa65f093414c835305f60d549978e56a667013404186930d2203c410880a3005a05640d39331837e26fa997c23501d64c6c0ea871f0d921d1c1675327818603244dc8e6d04960ac474482651c5e099c6b8804d01460aec72b81e3052e034c17e93271b754cb602e821f0e4e1afc36b80e726364cac001806aa64f0134108802d137e37640db8109264e4cac0ac8d3aa657017411a813f043e4ca638387d70e594c9e3498691034d4c7e09f806b260f1c04980c7f70dad1f1e38d86f98ff21be2125d3011d4a0d8c744824b0f8e084c717822f05f6395a980c24d06a6092c3e382bb0562395c744822f042638ba959c3631d4926e6043931e906f107c205483581fe0424980483381124aca359c6cd0e5d092e125824d838e3bda125c9c7137220dc98f8e6d049609343e38aa30bb6150441988351382273498e833b260e0d4c15d82b11cae3a2410f872b0d8a1bbc35980bb264b03ac70146b38cf60fe435985d5101a1ffc3e853079d4a0d544e389b9106e4c7c736824b106620d44e0931d06c6380c744930901d63ba4987843107f24c1c77b8edf0a1e119c2055323856203cc16c53218e5e02ec36686f2a63f0adc12e42138426007410d531d9c064c6e0d781b1036637646dd9319810a4c42059c0b501664c5e0f1821ea62b143c77b53138a263bda971d2e31b754c4608a8186a61f0b24986c0bb0e824c2e3fb86eaa61303bc16487410d7e1bac05d84351d994c1e07582c90e8e1b2438f8ef70a1e14540ec8189260a060c6ec53058312062c0c68d971ae24bfe02580a290b7018497f47c790b61a3431486210f8e0c7c33a47c790b61f1c3388ea49517019415d81e90459216e42d8a8b15694bfe349868d00ee057c0608cf7818603dc555c37506a52a2e19d867b0f8e12cc2cf8ab70ca21abc534d2830cc9216e5348aab14ce216c5578a9907260e245458a7695573bec2d989c894d318c477d862919ee29a44e585ab15564bf42ca47c78f8e4bfc5338ef1260a3ba41e38ecca60b3bc476683cf1a764c0e024929ca60326fc6ec52ffa5fe16fc55a46d590121b543fdc7fb0d154bfe34686290c4219cc67bc39307122ac454d885d14f22a2e20683f71dbd1f1e97187c694d703dc16c49bf810a061a3e3d2fd1de218c4314833b1b761f1c77d8595137e129c76649bf951616a44df47c79b763bc467b867b0b3e4a1455992ff14d616ec55685430ca6199c3f486d50f8e16042538a90a5ff3bc425f8a90a50b194494252fd85f63a92971c2fd1d4907d6971875883e707cc0fa863ca5ab0cd496a46d38da61fca0c9c17103254bee32892e6a5b74b6c3ac52f98fd64bde3ff874ea5eb1afc3c48458a5e7196c1db84aca5e3035c28852ef8cbe192435b831d0ced4bb60f680328ecf1b543b352eb8a3a1e543ff87b4a5d304dc0d352e78cfa1ac2972c80925c7202c3a652e185e24ade34592b70ea14b7e32086688fc71f8c30e47978fde1e5a96ec7930f4f202c3d352db90161fa296cc7930f3b202c3ce45518aa218f238ac71525af1fbc3a84551805a00bc2a852d58a0e02640d452d3866a1aa212cc2b704b14b4615a825aa59f147423ac7ed0fde1eda235c46b018a11d2966c645096e11e424752cb803600bc1d24f87a5963e441e48f86a5970f4c7ca83cd1f094b2616592c78e4e1fdc3a052c58182031428552c386661aa21e9c3d3078e3e2a960c777257f1f5c38352bd8196034401952bb8c86157c95cc68b0f7e4ade3f7880083db07b40f7863ca56b022469992b3888a103a958c44901b14abe27f842ea55b197433c52ab805e04ea954c06107da01da953c44108e54a9603080f700ed4a8e03092a187d201da94fc2b30c09143629685270d51101e044837d080d142628680d50a114a7603080f907c601da94dc4410a1d101e20e843f080d4a6628383370d514a5e276868107ee177426e868b0f4e4a5640587faa5270ae412e52918c82199c2ac928f8fd61ef63ff87bc8c4b18cc31285eb251b13fc354528b823a069a944c46308d20362943c6410ca219f42cc859d0b3e17b4942c6670d5e4a0e3f49281901620220c0c11d030149f693e927f98a612e463f527d897a130c61e527b890612140194b8b8bbe28ea5c2c4e916e71a0423e84dc96e32dc425e84bf16e52dc65b884c717092de65c58b9309762de2332c6410cc9) (ReplayFast.packedGroup 6 0x1bcc05d541d9b924fe46d6541ba7f2371aa0cc7a30f762042a0bc7ff0f29505632382e305e1504e2078eaa94b72954559833f14b5504631a86290631503e1b18dc6a81b0cb43b3c3590ece1d62a05c2550e721f9c3959409a722501e2b685fc8d631964358540585c60bbaa01d3cb1d555006755843b1d714ffe042825f04ba00b406989bea7fb077412f53fba7da36629fcc1bd26314fde042810f032e06129fac2bf2707110c30153739016202497d4aab9b86174c6e7421b8586086c9b28aab254133de0608cf6955718c431493828437086c16186930d1a0afc9b98aaaa7e705d46ea53f18892180a9b9c21b26e54fbe22180d8a7d70a6414d8e30a7d30de400a53df8476381a9e2c2bf0c054cce087933084370b0c10d93331b414e060f48210a5ff030406392fe9aeb35d49c08d430316351a9c0c191031a35ca6bacd751b7a063c6a441f58c8e07d210dc21b26670afc55482bf25fb03543014aa986360d4a10dc21b254208743188629156e17bc2ce8aa8938f37cc0d98db284374bf410d81af152e271c52a822f02ea4ccc0a986c8a667295419d867b137e00b400d821119d229240fac2e303e94bf610d81af25420874318862905fa1b244df802d003608449ec92fc8d934f146cc81b11b351b160d78de1036206cc6e193191b45086e9f48237046a08bc95089b927d6086c68993df0d89086e9f4822f046e4fac55b92a105fa0a6c02e89b902b2086c7048d9f1af201fc0f181010d9217da10dc9b9043601fc03d93331aa1086e9f4822f046e4fac95082fd053601744dc821b1b464e0409f87070fae1bc405d843d1cbd086e023869102b24fa4117823727d62adc95082fd0536017434981e32666086c10881ad005200b40c285f70fae1c1c9f685671b714fb609f8109020235ca2fbc05d0de21cb405d85f7044d4fae06d93c901de03ac7008df726f237729f4d2a1043a18c431492fd8b3a4bf29f3c25127cb02ec99e87368e6b1fdc39a53df887a348a362c05d25420a7c03f80bb0dde1b1439581e327be348a9c1c59d27054f8e02e829f26a14b8e04382b704c2077497153e183c64f7e2be8226a7bb1f9c39553db827e368a9ecc22f046a34329e6c71d27831f9c36d538d80ba08d49e04da185fa4d949c693d91b424f340d98ddea71b01e403e807f1b8238c40df938ca7b303ac6ef53cda6ca368402d92a127aa0a7c05d86ef0d8a1c149e693d780b604fa9eac43d1c85051e02d80bb26d2051a9e6c0ff02124f329e9c5131c9d4f4607780ba83eb0bbc0fa832ca79f202c3ac53cda66237029e5c0890816357c20f8ec0a79303ac0738d08a78718c43148595278638029e3c64705de4be433353c5836606dc6de53c38ae633529e0c03900d54efe3a782eea77b391c2be8ebca7771fe4372530da61a0b2a9dccdc10afa373294ac61d0d164a543ef53b78daa1ac29dac6410daa4bea9d9c0f52763013405153af81761bbc362872b04494eb63fc8736a75701749c853a99c8e349c9c880e725914e9e37587f70dc54e96041804301454d7e34986910ee305340d346bf806e1b3403782210dae004c35f8771077d20de21f88368e4f10ec21e8ebc8da31dec05d86d10de91b36393872f0d7e1b3436b877926bd4e8e37780baa6b74d6c14f935d1b86397c689843d195a2d8c0ba93a181761bac37786bf0d8a1b5c3ba935fa6be01ba9cfc0bb077e1bbc9cec7e70ee94e6e13d825ca733017402f8e42a72f01fc14f9397086e33546568b6304920b2c3a086bf0dd61c9c05d939102ea37029cbce4b1d824e4421e872f0d9a1de41df837926863b429cac1dd04c14e4e17e8e9ca723078c1104837810620da9c7c07d00fe371472c938d937e0adc9c5c02d04c14e2602e821f262e077472c9387856e0982988c1b1036637149888da6a70b10f473b538395522abc2f78ab6a70303fc08493311b854dfe084936ea6fb28ec12489dea6f701ac001813ea6f3011c954537781de10dc9b14743811e0b2437287f90e854dd6044843f01b14d9617d936526e7071c74e5371a6d202ea9b7d36701754db63f38704a6d72e945ce85ef17314da638287e70ddd4d9e36486f0a6cb0aec349868d15554d8e05d86f3059a1d263668748a6c306dc6da535f800e0efa9aec07d00fe370a9adc0ef01ce34aa9acc04d04214d5e3fb8700a6ab081c525534580b600ec072931d80d64c6e05d930ba6161b5a980c2fb1cb5276e12489e30bde276a97ec9c7139a17bc4e252b383e20982950d2fd049520d61038c78849720d471792b3268a395c1258231046634ec77d806100864a82125d31d049509361aa92c6849720d47178e5703be01749598083268a092c9808e89056209d4736807f05424c6c126835306c6087c39587e7264e1bbc06c843101754d4605d932d8dde4c96362872b262d4c6e9598e0301ca03b469d8ee900864a72364c6c90e0e04fa980c8351c5e395c0ef92b30106092c349868f05860a3415b8261005a4cc46ec807d26024c949715301856e4acc041826100464d14218824d01b14b8e14d805d01761bbc362872b043d20d612692b304960a04349868d106a0aec1a982fb06e920d6701883525c634ea752d3010e4d20d641a81892656376475281591c06062c6cb5315836e04fa41ace032566092c1408e89263603ac9a880d70576395c02e8ea505fa)) (q (ReplayFast.packedGroup 6 0x1ccc18c833b15524a1414b82bf1b4208d49c78e5903c64c42399c323123e28ec22f81ff0ea21a4c04281830d2226fc08781ad04f603fc033942b063618843208a5b0fd61ffc3a78ac30fe21f74399826327f2016410e82fb04860b144048d9b1bc237ac03f81bb067e04fca1182529013296c3f4880b10120d5c97d4b5da85a02ea561cb21280a2b0a52dc6412785247e0ff8ce908be4fe46cf83230ea2021451d805900ce1a4c31a86290d1e1884a158ddd0ca203940d9891f06320874a208293051a4fdc16181631af212cc01c81010cd204fc3f887010fba1fdc39986d7048616cc036491f8d261a3c0df8aa9056e0ac414643238ea207fc22f8a3b00ce247c310942b06360c8c17d81bf1552381c15882351c1d0c8e9ff8e0919d24fe431a86290632385c52d8b5d1c1e090416393c316422b0c3f583230ffe4efa5aec0850d261a4415782d5018203cc0c18b0f937e043c0d6491f88be1edc108889fa7f218d4314802d03d24cc418c488f858e0d723dbc0850d261a4400d8051009a50c23b3c2c7173907fe3a886210c8228ec11f823b08be019c9e187ed0fde1dac0ff942b06362af4561875b867e0d623acc2ad04c1188622f80670c4250ac18f8b0e8c431d4422f806728560c7c18d8a3b0cf62e7c5b382ed867e1d9a0ffca3b040608fc11d81fd08be019ca15831b0c8e1d449fc80850d2618d4314868f278607fc3f682e305da1fbc5908a550ed60d6419d83192882247c14993f71afd07fe51d823f0c8e117c033942b0ea24f0c3f687ef0f6e1dac3f4880b10121fc43ee877d0fd61ffc3ad874f0ca2081c10181ff047607f418d805927f2021431086350c6218a433d868f05e204840b184b30eb2039444f8359067606d41a0833f14b60c644478b5d0ad60f94593891f171a02ec37787e70e0a51046d1810127b52e363568437087a0f6a48fc68f0d26511a44fc4b30c4218c433d868f113e2e345908b9506620cb42b582a304a206d41f2873716ea1fe4376871b017607540ed84ef089e14723acc45f27f219ec6cd835d0202227c5908331065a4fb415194248ea3117c033942b063e0c6c9fc8a3b16d22e845888ce30c8e0b8c48f875105e20bbc090823b047e058c1ae84b30eda19ac3b787f48ea3247c33d8a3b08be019ca158b6906362e84588831f19c61d9c171864727f21a4c34787570e9a1d443b7880b0fde1fd43ac876b06620d7412382c304820b1c3358a5b09660a449fb8162923f19ec51d845f00ce50ac5b4831b17422c4418f8ce30ece4fe431a862928760c6410e82e30c8e247c65980850c4218c43478357288a0bbc3ab87530ede1f743cd87330486167c2d985a90b5e2f9c66b8ccf045215ac02a8395071231a4019847b09d6043ca21848ea88b19ec51d845f00ce50ac5b4831b17422c4418f8ce30ece4fe431a862928760c6417186930d1e07f411f820314b6511440587590662511e123828d052603cc39d54458c8e1d343f482f10cd60484a21c4b302c51d9e17181f5065a08ec3b3543b8cf60cec17d81bf03ea2aa411d8231056238d2a15d3f90c6a18a40b09333062550363018e02a7db06ec97d832d1b3320346b9c7ff0eb52e1e02c80e50366075409f8b59a6da1c724a4c0c105b9117e22f8d7312924fb468249499476117c6b98b591b7a371411a8dc71b820c6c0ae814f05f636646e4894906ae2e1a9f6c1591b8d4ace348868d0a12144c231853a96b32d64a078b590c6a18a4959831b06254ace5ac845f285635ca661c0f328752e463c887650dd12d665ac845f1ae605746e34b5996b20ac41a981c71ba92d6622f8d730c6a18a46e48b590e760c440a7941096b3374c348868d01f637446de853b0a362d64661833f17212dfe6df89b381e60a0416a49499ba6129c6e6473b855e0b7222fcdc71b7a117c0da86c905fa372222fc45f1b8a1a4c3488121034e371c18d89491aea4ec46df80f3010626cc6e48b7f06020abc6cc92b305aa016c9f68dc326ba098c38382a303c21f5c39d4b7f9b8e28ec6e094110462054c68249b388be371434986910242069c6e3831b129235d49d88dbf01e60bec17e82b11b82366416a805d03be4fb413182750e0e370c9ae87d705421cee39d8250929319ec4a4895b13662554171833f2819117e34986910242069c6de8dc7063628ec33d845f1292256c4aa835703ea372411782fb1b81117e6de80eb0d261a4409081a71b8e0c6c51d86210c6635d40419443094a2dfc1ab81d10396372417d82fd1b8236640b1805d045e08dc9f68061008603c46df8dd70e0201dc05293790fee0f142088dd10f12117a5bfcb7f1585510e0908d751b7a03ac6e38a3b02ae057c6cc86c91a0a016c9f6823b046a1c046df8dc10fee013417d81e90e823724108829d06ae098c1664b7f824e2dfa9d8c08301e60a049d8544183e20ad4130543f8a2a1422a1ec73d002a1b2e3d986caa8770a0416c54398cce50de34587eb0ffe1ff2a1ac7dd0e654c2e05d930b00d950ce00d8043286306b40c2542fa65e0762a16c7d70de150ae349868d029e0dba369c6d30f314f961178e16a7871944333538f8ace4f0a988d38f262239649c28d1704a203949f25429810a061c0c186930d2200b400d810f04220a040d64da19b4238d2a13c80d0f531ffc3d4542584a204fca11d36d0e7150863f787eca83f) (q (ReplayFast.packedGroup 6 0x35406380590076078400a825106ee174ca09537d8d1a1a4c380936506e22af46c8940326fa2e3c5918b9d0492370c0bb81711cce07145c38da2a6fb2af41ab82c726fa3972a01c701157a0354069860326ca5154346869306e236440d780590d221a3ca30835728063724045818d03520a4449d5461a6ba4d8c5d28b23173a17cc6718eb8a80703541ab8eb928c210dc21d843d280551861ab8d911b921c0455e935d035e016405d86ef28ae1f9c6d687050c411c9e3938ecd08723b7aa2fceb3038a36b2a2ec6eb0175516e1ab832714a1515e1808e8aa8ab4e9c14e8e5c8e03035406986030e0150b69ae8dc303c64c82380c701038650b4a28d45105520aac71f54519cae0a9c75c542da85a3bdca288701038650b46c88e4f1d663754a2a8e67064e515ca2cc43d1d8d515ea2a8e6703c636446ea807d035e0354063805901761bb43fc873704aa174c9df8ed8a8ab36446ea807d035e035406980c700b2098401881dd03d6103c7148ed9046210ec990857d1d8d5146a16944f81ca37f2380d42d0e0236d2990d321044150b631a8629038e4cf60e283188e0318d4314813d285a1c02396c43d1bdd1c063808deb0e021cb46c88dbd267a030406982351bd22e7c6f2540d838e37aa3f0c7ff0fc2187299ec72d0e020354069933d0552503299ec059035e4cf439787b30e121882a16c33b06312e360f1832716ff098c127472d9bbe1c065c6944f0e02071c72747019b2206bca2387011b8a371c1b18b7e8e0306bca2380e500b201f40848621170e1c043838189031a1fdc3eb8b7f0dae1bc43969453285a0d8ca28545380b208c401d806aa8a335649d88e12a89f04f4a08544d81aa512e0698602a8934f043a25443821201f46aa81789c1f4c6c0384d558e1e1fe438d8ba1a87e075a5c6c35501ca36440d780c101a601647078b7f1b8201f431087010e0e1fdc3eb86e30dae1bc45c680bb1aaa381c01d806b047638d471e82d51742098ca218d4e9aab039406080c700b235540358035006e353c9d880a31c6a09ec9f54d559b22370403e835501ca030406982c51c6a4ec416a8d4f04c600dca214b8d9c9e071c71f8357171a38d25bfcd91035e0304069944716fe0b746e24b7f835e511c5bf80e500b201f431087010e0e1fdc3eb86d70de21cb40ff8d55285a00dc118806aa88f039411a829b263d51162b68606a8870634047543b9cda227c7174b7f81ca06bc06080d300b22dfc03e86210e021c1c3fb87d70dae1bc4396943b046a08c416e942d835e03540698d9f03c60a8405d8227270a15b43038e889c1f0d546c886930d2206a4a168b7f00fa1a4c3488d91035201640d78b7f0c421c043fb86d70e0e1f5c396943b046208d438287e70e2204240c480d302f2383c6cf8e83048e071c5614e0f81a62e544d98e291c12071c7078e16a87703940d780d501a6016498f806b05360a8415480050076367c1118b950ada181c7364b7f81ca36440d780d316fe4c7c14d82a11b8a2e546e14b7f9b22034c11a823116fe3712a16c13d285950c6210840aa85b18d43148e4f038e0c626c8c6350c524fe40df8d9106314e9e15182991ce5394e1518ea89b232af49d381c1037e06bc06080d3018e01647598dfd1cce039403f82a3285a02ec37586ef0fee1f9c37187190e0a394c09f835506ae03fc00181011d0606146c882d503124fdc131808f1ad550b60e080d501a63b1c21e86031ded509621c8ec6a847174c76c4d7d806e00e46a793f71af94fb61558e6ca7870d5c16753bf86fa103a9d3d3f9038236d29c7c56d04594dee1aa82dca68f0354069933f8b16181a99ec0d3018e4c5c10f93951bc14c7e02c933d0f661cbc10f800f000a4c7a99ec0590dbe1c249bd4e53835e031c02c813f03aa03fc729531186aa098c16a4e5383120612707c109036e01fc19381790c424db43884e01802a02ec99e86c08e7b1ecc39e4d9f9c1e3964043934699c7338c6ec489f83d6227a6bcc0d708e5338e1938e6c8e2706e403e871299af07ac148477b8eca1dea5d0c29701e62e5471882a31c7e2e7e1b182dc972b020c13a825c971b10c49ea8e5716eb0acc3014713869205e43b187b30e252d9e9d380ba967f07ac1084b278dda02ea566c32701764cfc0bc4ac39cb20c9c7394abd810e510248fc189031a4ec46ac489f810e09c412f4809a79a07523f6c2fb06e11e5602893808ea30c9c0bc473380b20374399474f806e00e46bc8d432762360a399c08f00da19a69e086e68c43042409f4323864e093a176c4e908fa137a121c1bf05620d4a10ec6031d1107fe06989488307019c31a86291476117c9fc81ff0ea2247c310942b06360c8c399821d063206fca148183047238d210eca3b03fe1d4422f891f113e1884033942b06360c8c39987b7042e194432093f9010a19ec10e8065048616cc3a786690966058c087803307122c9c5ba82ed15991d3e3f587ed0ffe1fbc3a787950ed62b0c1ac833f16a62af459382ef05ea0e5430d8121167e058c27584b3091d090e52d8243286a1fc2399c641048208d47298a5b1c020bec3f58eb70ffe0d5c3a78ac2864707fc3a886210c82167c52d87eb0ffe1d3c586940516c9060e22f891f0f6e227c51d80670ea20c8ca1582170c42190413193f9010a016434986910c6a18a433d8183137e50a408781ad04f6) (ReplayFast.packedGroup 6 0x8d40dc948307f2502aa41c44300b2516aa40d38302e551fe0738439282505ce76c807d00b23b8c074843302e6035c14b82b3057a0afc15c8e831c9e3acc733823503c606e4a2d417382e6180a9a8c43300b20de49a8547380b24d461e583be82e73b6477180cb1d8e0de41e594731d6605cc733935127274e4c9b05467a62e5194366535187963b641bc843300b24d44a33547d86c63a729a8ced9086603a403e80590eea1ddc3f387d70dde1c1c05d82a11c9e0c2c3108db482e73b8c074807d00b251041308e4f03ba07ac7148231007601bc36b87f70d7a00540b9816f26a151ce76383cb06f2032c21980e900fa01640dc87011cce0a8ca34c0bb0dde1f9c3ba9467877e51962b685fe8e030164a2082611c9e07ac15387011c5107260e480baa8bf08d4990545ba80e4c829f4c26728b54f2e001806ca71f01640ee801303c60efc9c78e4682ef05d40b8817727d2517c15f93cb1d65517e6da816d27963acc1a9835528872e1c6fe543d804a0362a06c26504354fa60bb817527964e4c75953519dc601f421993e91cce0a849a853e99dc610cc1f9807d02d61a4c348868f25c63a0c5ca8d6b085e06a420a892ca79701f41938e67010e510415c8e5304c2393c76c81dd03d60a9c714803b27964e0c77153cb80b203a421980bb0dda1fe436093e91d8d4d6622386029ca7021c15c82610062111c2074e09852e180a6c8c4431b130ae43014b7f8112111c9df475180b237cc7308ed101ca021ca2082b904c20f2c72381eb054e387c380c0bb046200ec0e4c6ef278201ba0b6c0d301aa36440b680dd01d207246a38dd1106e180ca39421d9ad620dc77141c982da039438081c905f637a20e4c16d01ca03746a480e91bee20dc6f98701157a3784a268e030ba637ac0e4832716a60fd46c441c982da039406e8d4901d237dc41b8df30e022af46f0944d1c06174c0738de5015e36449ae8deb064e37f40e28d9b021207246ee81e905024d620e4c05900760784a1e825482db36440b68dcd03921d44a26816d01aa08747668def0e4e10dc0c693ca843b3824380816d0392071c729821d1b222af49ae81af00b202ec37687f90e6e2dfaa01c00700d93826380816d1c114bfe55e8e5a96ff3aa41938b7e9aab380c75c9305064e098c0be800f049d1bd637a80ba99eb13bc193867b0ba6136c1fd8b6904a609541ff8cf50d5651923a8c1c5038e05b46c88701157a4d740d78def1aaa1d42729ce531c132af472f47519b62397c75481090ea136262138b3097434fb4a3f4b7f831237bc0c5818d1b12357c9d892ff16fe386a0e4cec702db51a40b68b5502da517c70481af174207240e3940d288636b20e4d45f28ce51346c88701157a4d740d7805928fa072405d4ba182de500a0b6c16d28be3824a33944d1b221c0455e935d035e01645d080bb0392071ca3fce5d054a3ae20e4c701157a36440e4947f25412e8670481af0dd61fdc38c947d17425032a3ec6ef0fce1c140d780590c4236d4a2fce09027a070ca2f416d82da500ea0181c728f951fe1528e66a8fb500c9be8700a80706247049467289a08746c88701157a4d740d780591cba3ae46f582a50316063405d8d851ab61bb49d892ff0ff2385c13186c10e6e500aa35d35d28d605f4a3bc1091b6951ae1938e669c133824a34d44d01aa031c9df94729c1336443808abd26ba519c0d78059289a4fb405d86ef0fce1c14a358e091b221c0455e935d28ce06bc02c944d27da02ec37687f90e6e1c3c10e80c101a60c9c0bc800f049e098c16c537b8822102a704d37b1b221c0455e935d28ce06bc02c944d27da02ec37687f90e6e1c3c704832702fa003c127826328ed38260c494691b221c0455e935d28ce06bc02c944d27da02ec37587f70dae08747318de1079606346a893b11c1200ec036547b879601b29bdc701157a36449ae944d27da519c0d78059017605c410e86f10fae1d849bd4b7f83c22dfaa36c05902814dee3808abd27da06bc06080d326f551a66c88701157a4d74a3381af00b251349f680bb0dde1f9c382946d289a51a4a3983271b221c0455e935d28ce06bc02c93ed01761bc43eb8761043a03040698abd27da4dee9bd8348a8f3030406982d8a8ef36443808abd26ba519c0d78059289a4fb405d86f10fae1d8410e80c101a60b541aa8348a623093c9888348a8eb007411654738e022af46c89471830651be5558dd88807174c201546d8e022af4a35cd911b8606bc02c8e67038a18846d153ed85464fb2a34c0d5018e10742055467a89a1c0455e8d91035e10f421a87271bb239b49508ef71dd220dc75c81c51ae20c9c7018dbb031a510aa30d43f08b94df617d8e9c843b1c049be821d26ca39ca10ed37d01aa034ca309385043951960f381e50bca4a521fdc2a3064e0044009817d07f60952a30cd910e022af49ae937d1cb20a8c0d7805901761bbc3f387051b224df46e281af00b23a0c0e286211b4d4df606a80d30c064df2a09c24107a24e8602c93a0a6fb4df438093651bd6504c3808abd26ca4df46c886930d1a380c6de8de106e20c9ca308b20a8c700ec11d806aa8274df470180591b221c049be9365157a51546f594131bc251862e980d5018e4efc6f95413a6ba117c6f081af064e504c39b87f90dda1cb405d541384a60b1c4ee54038e022af472e8d9126ba)))) (q (q (ReplayFast.packedGroup 6 0x15fe3a882a3037201f402c80bb0dda1fe438787370f0215fc9c781e51d794e3e2bf817319e705b45b4851299d30abc3014ce780b215b499082351ced2da62248ecc8aff05cc0b6857f0a251f461e783cb1daa14a4768457f8ea20a8c03e81b900b202ec37687f90e1e1cdc3c0857f03ca33cc3e880650dde1f9c3ba86eb0fee1e24193817301ae110476883cb271e095477a83bf08b20dec94b41e7818a035c16c41e5864e0a8c0dc807d0cf6136c26c83fb0ba60ffc12a889104a62da420885e5001e07840f381e504c61aac0bc8189011a4a546738ce9009a02aa3e8c57f0bda1d44151807d0372016405d86ed0ff21e0439b870f064e18c4314859d0fa233b69de8b628fa317b431486310b3a0c9c15181b900fa19ec26d84d907f6174c1ff825516c2094c2f281e303ce07942bd8ced252915fe0b9857f0fa23b7ca56c44928eb0af430147d182e605b4a2f94748aff52b43a882a300fa06e402c80bb0dde1f9c39586ed0ff21cdc193867b295e391c73d81e3046a095412793910bbe150c2ea857f0fa21ffc40686ad13c552b60b994b3055e51d49f88edea8eb01943a882a300fa06e402c80bb0dde1f9c3ba86ed0ff21cdc37587f70f120c9c0b9816d295a4d449cd856d08220fdc20a94751122094c2898263018a11240538d70a96705cca578edf296311245ba54af8ea20a8c03e81b900b202ec37687f90e6e1bac3fb8789064e05cca56816d27360fdc12a851303c6112472b54ad82da144ca1fc44108923ba29cdc3cb287e115a3a8c17327361d42a53c089088a4efa9cdc16d26851d460b987510e4e4e6c15581b902e601f402c80bb0dd61fdc3c494a7157a397ca54cabd295252ae0b68512a9531104731946187965182a53d39b055606e40b994a302de529c0b981b900fa390c1558059017605b4a2f808704ba098c37587f70e820aac73b82350595529e155807d0372016405d86ef0fce1cac37587f70dae518c72393bd1cf608d4110800500d5518e03e8059017605b41fa8e351a9a517e06b85129a9b021c37587f70dae016413081eb28c6381a1fac08700b202ec37787e70eea05b42be93510a26035c22082611cfe0774a2f416f810e01f402c80bb055a227c5ca825d04c2098c0ee816f1d7a1bb43fc86c10dd61fdc371807d00b2386c6af803b07e905be03e805901761bb43fc86c10dd61fdc3718d4d007652947238d4f06f205baa52c0590afa08c49904d4d8dda1fe436086eb0fee1b8c03e80591c3e35341bc803702df05bc04754a3855601f40dc805901761bbc3f387751cc238c472f94a182da15f49a88e63293f1104289539b82e61d443938e6d010e510472b833b28a206e403e805901761bac3fb86d728763a2411a8ecd1de305b49cd83cf07963bc4774949b88825266294850ea737021c0b6805900de00dc01d85131ae238bc06b939aa8771bac3fb86d71cda021ca208e5728a650eaa42d3e31d7a397c2198d911d814f8e21c84351cc236447685393853a0a9c71a49dd80b2390c72f8e77010e0ae4130823503ba08823a8c16d04391bce7308d910ea10876224851282e705cc4ee8ec70de608741a68eb3272638a677b93e3054a10f403e805903c651f42be949b26410d3610e807d03720c9c1a6421d81ba03a410e434d9dee0a94a4c8ec7087a016405d86eb0dde1fdc3f386d70eea52141a68e831c523bd65b685ef16c938a602c80bb0dde1f9c3ba86ed0ff21cdc9d083bf282608ec0098ef51c52093c0f4856700aa098c10a434da9323bdc763843d054a016405d86eb0fee1b5c37787e70eea521403286f10fae1d8437687f90e6e1e240b682af29123b8ca4f94730ada08b40ee82550bde0d32a4fc08906ee5276206841108b1521677b8ec7087a0164727857d289f500c1df46f382e63bdc4ee8ec7087a022403e8e672882393c154857d290a1bcc75981b9289d521673389dd01ce52141568e82a89f0224a208e4f29323b1ca2793a1293708d474154999d8e0f2c2038ee2a89f3b1c044816d055a1c04a4483cb1dc52776a2789dca92f393c77b86310c523b1c9f9c59d19eb15f45b04b95855a2e524eec1731dee3b6421d8cf51d661bcc73385d313ba4f8e9be8e4e93bb05cc77b86f31cce01f40b5947d1d0608d49f193f313b951f60b682b128fa0d4a379c07d00b2021ca2082b71c9e098415481dd03d638a4118821f0e5e1ecc37980bb292b06c46fe4cf582e63bdc21d807d00b206e415580bb0dda1fe438787370f02525455e8e670ba60c9c67a8255001e05e2a4ac1731dee10ec03e81b900b20aac05d86ed0ff21cdc72794951cce174c19381e304a9525672781731dee10ec03e81b900b20aac05d94951d0608d4a4b45cf8b9e4a52a4bc087055602ec37787e70e564c34131825f03ba087aa4ac0870dda1fe436086eb0fee1b8c03e8059055a2e5412e82611ad6098c0ee803707eb520c04783f502df05bc00a549384ce4deca415491a91237da6d0cda11c79523e754948d86a60d8c747548b82da521e71f948706a55226044843f01f650f6a1e840ea90f0d8c71e4eb9a5423ae2a42c08902da036c07380dd01d2399c130802301b210fc73f8b951ac9520e01b8092a903031416e540b846a4f8a0bbc2fb1d2105ce5bf817700fa016476c81730886520414b82b3057a0afc15c8e831c9e3acc73380e703c6) (q (ReplayFast.packedGroup 6 0x3a540a78449292a0ac40b6835306c63a3c0a782b102da0d4c1b18b8d1c7935661509316971b053c22382b102da0d4c1b1807d171a0a84a328e9106f24d44158816d06a60d8c0b7807d0ee61fe43c083fd082a396c5ca8d58971b016405d86ef0fce1dd43958b8d28e6004c1134b8d856251920a7cb8d02de053c5ba8ea91c373ae471f86310c52386a0a7c14f171a3ab471f816f0c6218a42218ea90b3a4e5475c4b8d82da2e34218851327354e8639384071d814e6e9cd94591ded4e6e2188b74971b2e340a794ab02de18c43148441089250fca5a8e4b1c3716749ca4b8d9c9e06e403e8059171a2dd4a2880bb28a2053c0b786310c5216747638e1b272b15f46564e1b8dda1fe439b870f037205bc03e8ee9287603ec1938d559aaa05ea5c6cb8d28a23b1c31886290b3a393c0dc807d00b202ec37787e70e56035c065816f1dee15f45a883271cce4e541134b8d829e10062218ee2829f053c2008431295510062008e3f029e05b4289816f00fa11242228ea91d723aac2be837926a24ef43b9874f8ff21e02200c401086210d421b8b751d9910060a7816d0802144a380c087055a0362205c089081510060dc814f02de01f402c8449088a514405d86eb0dda1fdc3fc87890f0210047218e471cae0de43a7939a880301f40dc805901761bb43fc87810e6e1bac3fb86e3088a035c065816f0e020f2c5b48ebd171a10041fe85d3000e386a380c07d0372016405d86ed0ff21e0439b870f0dd61fdc36b8449088a05bc9d08ebd171a1c041fe53a180fa06e402c80bb0dda1fe438786eb0fee1b5c0b7946300fa06e402c80bb0dde1f9c3ba943b294615f444f93a126a208c470f5463864e4f2e9e5817ca8c303cc06c540380b202ec37587f70dae01bc0029320a77b100c1fe8e5d082a2e546ad414f829e3b1a70dce5f172a09746af826301252e3615380c5019601f420884151abe2e540278e5f171a029a380c1b900fa016400383fb00de397c118889f1c35053e759814f16ea514421a807d00b206e438080ba8e9f100c20a8e31172a353a380cb750dde1f9c3ba86eb0fee1b5c77b83cb086a1c04a39857d1c9d1c0602c9402829f053c75941779ab62e5472e414f879610d4161807d00b206e40bb945101761bac3fb86d70e0205ac02c86930d2218d43148311029e01b40d3803b0e9d1c0603e81b900b202ec37687f90e1e035c065816f02d61c04a35457f80b24ef20bbc1b9086a01f402c817701760a9c7274177888e035c21a86ed0dde1fe43f3870f0eea05cca32947282e706e40b7807d00220de40be83270de505be0b681730afe05bc06d80e501ce03740748deb1bca35241588353010637dc1b1844102ed50c69e28eb889b318c43148e4309b239da0b7c17302da05bc28953bd80da001c1de539782d606c4364830b1bd54c0607994bc99db0ac4a48457b8112103a0bbd32701b105be2bf81730c6218a42248eb902de3aa40bb8e7726ca390c26cc59d046a104e51c8a3b0bde28fa0bbc16d01ae15fca47816f8afe05cc2248eb9088218c4314816f1d5a05dc73f93651c9616742be8235147105de0b680d70afe05cc220816f1d5a0d4c1b18e9482df15fc0b984491d721114218807d00b219ec1e5816f054a05dc67693651d5633c426c85d316ca33840ba80bb0dd61bbc3fb87e70f121dd422c9351082615ec9db4ced82e6112422081770afe3ae40b782a507961114218807d02d6016431886290b3a33b42e98ef5017605d45b24ced82da016473d8e47277a08d49cb41778afe05cc2228ced260205dc7555301a60215fc0b984491d7252bc0b7535b9be62e1c6d95301886201f42bf817308923ae40b782a500b205d405d8ef58dd61fdc3c4946099db15fc0b9816f088a035c0b68ced1dea3aac1a983631d213bd60b984490c5218c42ce857f1d72035c0b685d316c215f4a434ced8afe05cc2248eb902de0a9421880d700fa01640ba80bb0dde1f9c39593e1291505be2bf816f19da2af49b28e5c99db05cc224844102de0f2c2bf8eb9088a10c406b80cb02d618c4314859d0dca09741318b3702ea3bd45b14b37965e01f402c94631cf6391c11a930c965f0a7c1548e348dcb01640338e591c6208d42be935a82df15fc0b78abd260239720b7c57f02e6112475c8445088210c403e80590c6218a42ce86e519da2cbc0b78b951c620aa4a5086c50da105be0b781b11a912cbe348868f011610542178b31166e17bc59746e58afe05cc21880d700fa05b40ba817128621b940b78b951cba0d4c1b18e5a82df15fc0b984491d7211142188d5102de353aa18c57f02e6112475c844508623984723816f855205ba372c037082a024437287f90f164e6a2bfc57f01ca50c46f754b588823b02a18c57f01ca03746a4808301ce3794a5c832701b605b4a5a94bd286252eaa5ec065055e0362a5ac173088a52d2a5dc6310c522dd42ce8df31c06377c2e98cf4a7e73b4477485d327e552e66f08b951a9152de6b28b951cc552d62bf80e901ba039c0b98441287e3b4473f8d65172a398ca59c327295f174c5b241e58e1e1cdc3c081e4a7e718c431493f31c9515fe0b9816d268615fa9dfc089277d15fe0b9816d0afe10c4289538f86ae2c823a8c16d0862143c28a81b900b210e421a87270fa23b449c18df305660af473d8e47046a0d5c03893cd03b5) (ReplayFast.packedGroup 6 0x2774a3a8ce388923b1a4eec1c919c605b46738ce90392338c673814f00fa277471f8d8905362e8472e49dd8392338c14e8cf10392338c67385fd0ada01f402c80bb0dde1f9c395814f13b9339e0a7807d00b2035c224946b1c863aa4153823501761bbc3f3872b28ca390c02c939113b9338e0a78e769743078c1bdcce70bf907260a7816f0c6218a41bd81c926ca092c48fc59d166d07260e4816d19d20dec48f8abd174205bc0e483cb00fa016405d86eb0dda1fdc3fc87890f02338c75c8e5d080623dc22c937b1d55338e1bd891f157a2e8403e805901761bac3fb878903920f2c0b68ce319e30c9c72d4ce388ba14542878e66923f053c1bd81c902de01f402c86310c5251442ce891f19c602ea48fc6290c6216741e5816d0dd61fdc36b85131d062cdc02c8cf11cad0dee0e493c5039251d40b68ce90796053c03e805906f64e9c05d86eb0fee1b5c48f8e5b064e38fc678c23500e1247e03e8059029e4e9c05d86ed0ff21c3c37587f70dae091c0b78ac327950dee0a7837b123e4e4c14d8e3e923f0dec0e483cb00fa016405d86e51ca60ae4a22891e8dcb01f47188235280e500a1bdc14f1ce6396472982b928b107260a7816f03922af4372936506f606e4a358eb91cba111475585d3195d0dee0b7814f03922af4372936517420f2c03e80590cf602ec37586ef0fee1f9c3c487751b3e396c19383291d7233c465b8caf08ba11642e885cd0bde13cca3983c10cb20dec94a4e5b82de2d526cfce6d196e32bc2f78e6726a2111473046e583921124372946b06164d82372c44903924df422380d7029e01f402c939b088e072455e80d7029e01f402c8e5d1cb20a7472d41c982de18c431481c90b3a1b94671c1b91d722cde65b8caf0bde32b2372c14f03922cbc03e805901761b9437787e70e562cdc12593e11b412cde0a781c9165e1b94123807d00b202ec1e5816f19c62cdc77a8e4e99c718a4318859d1c6a2b0c744857d16a12cde03e805901761bb43fc870f0dd61fdc36b816f02d608d4a01806f0afa000c75c8ce302f92cbea288b2f04951b960a780d7019605ac22683cb03921b9412e826104c600c403e805901761bac3fb86d70f12367c963844b166e395c11a8ef0a58f0f2ca4e46e58c5218c42ce86e51cd9367e71a8d9f1d12077ca5241c981ae0f2c0a7816d00b211240e480b528d6393c7418353046a0d543b094671ccd1d8606b80cb04c209740ee8263258d0726224814f00fa01640e48e4f1d0608d414d80bb265a1d826d5d3eb054238d23b0c0d701960f2c0b6835306aa1d8412e8263088e016405d86ef0fce1dd43958dab0bfe4c3c2b6823526a2391a6d5c0d7019638d46cf823127111d8672c8e3105361d824ecc32713b1072622380d701960f2c0a7807d00b2515c6d5826103d6516471f8e731c2e0a6c11a803b039151660a7807d00b24e4c72d5457888e035c0a7807d00b24e6e9d38e5ba8b202ea6d5c0d7029e01f472c8e5d1c620a743b0c23528ca500a0a7c16d029e0abc3b084311b56396c30193a09cb736ac21882af087238a4a448b750e4d38a69df8ed09b5710c421a8433277e3af23b0c14f1b5638a43b08e5b272f52d476352ff9d9a3a3e2218ec09c53053c55e816d1d1e4bfc5ba85131c514bfe747814f0ec22af40b7807d00b210049508e29088211147318ed1054a02ec201874f0dd93a3e3b0814f055e2af40b7807d02da01649cb8603174202ec37687f90f023a3c97f53978ec2053c55e807d00b210045d080bb272e3ab42208eb2a72f1bb43fc87810ec210040a78abd02de01f4a3e834d08821114a1f84031da110062248400a5ff39747568eb92912100c7554761829e1d846d5c1b9272d33a6289946a8ec333a40a782af06160bec19d8761157a36ac9cd4ce98ec233a472dc16d287533a63b0814f157a05bc03e805919d22e8405d86ed0ff21e0472d8e8f8dda1fe43c0814f157a05b4289834d82de01f477b8e67069a100c76c4e5b9cba3ae420193bf1d5533a6674814e8ec3053c3b082fb25fe3a3a6d5c07d00b2396c15280bb0dde1f9c38286211b554bfe3b0814f02da0abc1a9835506764e5c55e816f00fa0164a2b92a11c52111497f82a501761bac37687f70ff21c643c085090a2a100c0ed8df288070de420152ff829e0bec97f4e299c52399aa2bc761029e0bec2248e9c8ec31d84754814f157a1d849dec16f1cbe4c461938b548ec3053c3b081b9036e515c6d64761829e2af4a318ba102de01f402c80bb0dda1fe43c087611d663ae42228eab06f24ef23b0c14f157a518c5d0807d00b202ec37887d70ec21bb43fc87370e1e0314157816f28fa0c9c0be800f262151f655e8e670dd61fdc3c494a8a8c71124a3594631d8d51ae0dc8eb2a8c7111c224814f157a01f402c946301763acc1518e66a8c7053c1579459a8ca247e37787e70eea1bb43fc870f26a251cc0b98eaa829f05b40a7891f086251645ba82b1254210f476094890e4d516621884352877144c763491f923e053c0b6851328f94e6e3018eb8923f247c0a782b102da52325c6c16d05620d4c1b18de8923f053c0b682b106a60d8c48f81b11bd1247e5c6814f25420ac40b6835306c638f40b6814f05620d4c1b1835500fa0164154857d01764ebc37582310fee37a47098719123e07525c6c16d029e0ac41a983630886))) (q (ReplayFast.packedGroup 6 0x2d44116856d171a111459b8ba1879603a421880d7019601640b787411b1601fc01c930a971b100435f8b5101a2032c0b68187005a035c116856d04c24fb41e580e90862053c02c81c91cce01fc05d86eb0dde1fdc3f386d70eea513a5a8d3f928212cde0dd8dbb1b66174c6d14a2b81764bd43754a239cda15f471846bf829e060c6ec86bf157a288a35fc14f1bb20aac1e580e90862060c6e0857d0d7e288e55584451ba91afe0a78059113e2e546df8d4704621afa4f4c14f1ba927661538e3088030acc0a7816d0d261a442008dc9010a4cac0c38021021e27642248eb293bb021499581870042043c4ecc9dd01b11006159888b0f021004301478181ca03a46fb4401829e11240e484470862032c3c082a300fe0acc02c80bb0dde1f9c38289e913b210024f4c14f02da01646e693f9030e36c407f813e93b305cc76c47819116053c0b686930d221e0455e8dc3010a4cac0c3810f13b252f44eec0f3035927662248e66923f4d0436b488b88862dd226cc14f02da372472e808509b11e065ba891f0566053c065844708921e04443874103920a9c445491f81ba03a4a5b488b88620acc0b98400910f053c0b68dcd09b2397a3c0c14f02da370426c8e308e83053c0b68dcf1cc213669c58186839306ec6da93f91ba905cea32816f80b202043689350829f053c07280e71bca05bc0a780e5171905be0a780e701ca37940a7816f01ca37aa0b7c16d02de053c07380dd01d205cc0e48741055e522426c80db064e2d4c44594bd0882508c0b6816f029e039c06e80e902e6072406d8741111652f42208ef68e8313640b7814f01ce0374074817303921d046ad8eb9106e3aac2e987519c7e3ae431886290b3a3aa42be8caa8e8305bc26c832702e618c4314859d16a205cc0b78b5316ae17bc0a780e51c0513660a780e701ca37940a780dd01ca52e20e4ce7f1d5a3ba4a5b832716a63b8c2e98ed1088a38a20b9c17308862dd40a7817b81ce03946f24173829e03a406e80e701b605bc0b68e7f1d5a3594a5b82b3064e020c443840101b1053e0b7814f02e607240bd92a126ca1bcc9ea823509b105ee0bd81c982e610c40b681c9069b144c75941c98392247c1a6814f02de1a4c346832706e22c7c1ab8dee8393072448f834d02e610e43a084071d551d060b98439029e05bc1938741294e1d423a0c2470d261a3c76c8837052235ac1338a52839307247608173039210e476894a71dc50d360b981c9029e05bc1a686f30e821d86349868d1d7239b404394411cae0dc4701823506ae27a23a0c43d27411bce9c28e88869b05cc1258e5f27c6529c733424b886236220b9c14f02de247c0b9834d25424d9412584d98c6218a45158a250bde167451143fd80b208d43b0434d82e605ee15f81c90802180a0b9c16f069a05cc9888ea882e70d340bd81c907fa01f402c891f029e05cc55e945501761bb43fc87810dd61fdc371816f09b23ab475c84031d56022441b843f2926356a26cccf1069b07240b6834d272e50ea1a6c34d02e605b455e837b8a26399a1a6c173157a07247318e5d02f60ff403e8059123e053ca2a80bb0dda1fe43c08441069905ee0e483fd00fa016448f814f02e62af4a2a80bb0dda1fe439b870f057a0dec0bd8ead0886181c2b6858b1d52504c75b417b857a07240b7807d064e222c0be817b001e040c0c4824f04c6099c13293831b1a3594711947500a20314051437b857a2af473184430c0e15b42c58e5f282639aa0b9c37b1d520dec721837b07fa01f402c817328a202ec37587f70e82247c0b78235275e3b3451585ef16a60cfc167437b83920ff403e805902e6514405d86ef0fce1cac37687f90e6e1c3c48f816f06f6136437983271c7e3ae411a857d27211bce31486310b3a05bc03e8b5316ae222c0be817b16a2003c08181890bde093c6cb826304ce014c6b880f5014513660b9945107fa247c03e805909b238fc72e8eb9046a021c2be8ce689b305cc1fe807d00b2514405d891f09b238c437994ab1c9d1bce06b8d4c89b305cc26c86290c6216740b78b370dcb52ac77b44d982de07240b9837b07fa01f402c945101761bb43fc8781123e032c06b8441069a2764130437b8c5218c42ce8e4b272a3ba20b9c1c907fa053c03e81731d1e13649d386f306f62e8471f437b80fa016405d86ed0ff21cdc38781c91d1e247c0a7816f064e222c0be817b001e0624127826304ce09941bd86e48de707241fe807d029e13649d381731d1e2e8472544d983920ff40b98e8f1b12397a1fec1b9036237aa0b9c17307fa053c9d3891f02de01f402c80bb0dda1fe4387873709b238fc193888b02fa05ec0078189049e098c13382650dcb353c9d98e0689b31bbc3f3872b0886016411a940887fb247c0e4816f1c9613647564173923e05bc03e805913ba110c6c88e091cba06e405d86e50dda0f143fc870f0f02101c0b986030de6030c1fe8ce3882211ba4eec91f0392392c7318ead054e021c15c8261037227660ee8ce2923f053c0e48e7f1d061104a5541c9839210d421b8cf31d8d136611a89d8849708d46d041c98392053c4ee891f26ca13641254ce7a61a4c8413193fc923f072448f8ea9157a07249de491f93ba07240b7891e99c701f402c80bb0dde1f9c3958235043d247e3188629123e3b324eec1c913ba338c9e249dd8392) (q (ReplayFast.packedGroup 6 0x5cc0b684d9010a061c01693870e820d340b9814f0306016403387d1254232ac21e843b27aa17c42f98e5f046a278c12493a88fa31d0421893c502e51d0626c81730f020adc3a0807f010239823a0c14f03060d340b984d90f020adc15f8cab2542016405d86eb0fee1b5c3a085d32816391a3c0c08502da061c07f802d265606249fc817300b20d4c130835519e201fc05d86eb0dde1fdc3f387190e0a075409f8d9a89b30d340b9833b029e37146e78dc109b210c421d943089b308d40a78dcf010205cc02c80bb25c61bbc9928dc2869b05cc0a7816d0c6a18a4158835306c6506c18a4173829e05b40b98dc9010a061c0178aab029e05cc0c1834d1c7e2af472e85d31d721006a568eb287eb016437280ba869b053c0b9941d069a06cc6f5434d880205cc739814f1b9202140b68187021e36140bd938d0dae1fdc375829b0102016405d8431069905ce200814f02da05cc26c8abd17421e04044814f02da0fd46e68187005e103c2228ec687eb02240b6805907ea061c0bd802f081e1034218843f088a10443e880bb00fe399a3e8c6eb0fee1e2477183cb08b11e069a181c889b305cc31a862916d20fd69df844513d105ce0a7818302e6136455e888727f22cdc0b984d9157a221c042816d030e03fc200817b27f24fb402c83f51b66398403f86e5017610c43b0c5131db11b9602c936687eb05cc26c8abd110e02140b6818701fe10040bd93f927da0fd402c80810dca02ec218843b26251b960a78183157a016437787e70e0a3b342e993da89b30fd45c693f909b206ec6d844d9880205cc1fa9451171a05ec9fc84d91a9a39da26cc17328a210041fa8b8d010a4fe40bd816d030e00b407f84d9029e060c37282470f021bcc21d83f90ec11e069ff8263010202140b6818701fe4cac0c4817b27f2016405d86eb0dde1fdc3f386e30dae1c143e887811afa023c6a7806b04f64f7a3c0c0810f011f4602c813f1b4d1b9667386e48d7f098c16543f582e610040a7818307ea2af444393f902f632ac59b8887010a05b40c3810f27da1c9c02c8d7f0d7e39846c5807f007202ec37587f70dae01b41e587d119d2143a35fc16d0a264fb402c808101761bac3fb87190dae053c0c1808502da061c087932b0312110435f85d31c06360e1ab81d49aff053c0c18ed91ab7399c679c5d31ded32ae73d8e590ba63a221fac173080251445a883f48f03098c11a80592619136606b826119550fd631486310b3a1c9c0a78dd9110e373c6e0857d07ea2d8c1a38cda87eb02040a78dc501ce0fd46ea417382e651d40b98cf309b2390c200817309b21e049fc817b2726356c11a931f1b61356e2008e768f0305b428989e889b305cca3a817309b24fe4679840102f64e4c30182b90f0239ec6a6ce471b6608d498f4cf3829e05b428981c88f030de421c8081272605b402c80bb0dd61bb437787f70ff21f9c36b86c10e561d049e9808502da061c08780ff00b2078c00a80391b0608d498b4741810a05b40c3810f1cb235fc9c68e3089b305cc0a78dcf28ea10040a78dc502da144c0a78dc1046a180c15c8dc303c610e4040829d01ce01640e4945a82e710040a7816d00b2032c06b8431088611243c081c909b24fe40c3802d01fe09845d081731d7a36c4040936e82e7100406b80cb02da13640c3802d04c22e84087814f0892072422180d102e608b42b6858b0e812e869d394551cb11d065d08ee71cc63b4473f807f28fd1afe3c080591afe398c01c947a82e7035c065816d080213640c3802d04c2043c07f93f9029e11240e484430f0210c402c93930e8201fc05d86eb0fee1b5c35f81731cf6391c9c68d8a8d7f1e047258d8d271a39fa0b9c43108024e4c0a784490392110c3c080d702e513660a784490392110c3c0843101ae37146e78dd11b9a0a740b94401829e060c0b684010d7e372475c8085030e00bc26c85d315573aac20784451d65136635f84d9055a397235fc40102da1afc5558abd055e27749df888699cf02140b6818701fe4fe40a7818300b2020421d85d31b4604fc38387d70de202ec0728de095571afc0b685130c5218d45b489e893bb1a4c34889dc910f053ca3846bf8d7e221c06b8401157a2aac9fc80cb02da061c07f932b031233a46738cf29a8f01fc0a34cf3818a035c0a7818305ba0d546788cf30ba64d6a679cdbb170e380a678cda3170e3782555c14f030605b46e88dd929122aaa443c14f0d7e33a406b80cb030605b444392ff1b9a061c01682611cbe174c75e94891d8133a606b80cb029e060c0b68441287e11146e88ed1030e174c01682611cc5221e35f80d702da221c673d4891dc5221e0a781c90802514431a8629110e2da69fc8318910f10c406b80cb029e060c6ec8dc11b9e2aac040889f172a09846df8d4703ba0374a5246bf8862032c200814f02da016407486bf110e07245b48abd27da2e349fc818701fe339a5b4c14f0d7e221c0e4840128a233a2443c0d70196053c0c18b69088a221c2e98ebc99d303a421880d7019605b402c8b8d27f2061c01680ff04c2339e72f8db100fe4dba655c431029e060c02c874100fe02ec37787e70e0a32ac2e9813f1b6532ae02c813f1b751d0621880d7019601643a0808101764da49ed4b8d829e373235fc0d701a2032c200814f030605b435f93f9030e00b4087826127da) (ReplayFast.packedGroup 6 0x1a34349837104961a440d48325064e1a3c14886e50ec2144c0f1805d064e4e4c0dc807d0862093c3fc86ed0dfa0ff2127c32700fa1cdc0f2824f04ce35c2192c6930d1e0a449c9867b1cda33bc7188de11aa201741ab818d07f2256449c894d12c2256c27484db0bbe0c9435585ce8de7019c69d8d131a12174c193938e84974e4c6558e351cb22b0c3798e89111a2d4c0f287f90e524f8473b417782ee0ae4043826103d6097413180b3272606e403e872b1c8e39ec70f8df300ba08bc1ab80eb04964c3a395c0b302ee0ae497e868f0d26021c15c825d04c207ac14a81dd0046098c9c981b900fa019c125872b0892036407887d11a2d1cae9c981b900fa3a0c3e880f101b2110c9cc8e4f0c6a18a418c807d03724e4c3a086ef0fce1caca328221045e054c70947d180ce344468493c927b201741ab930e82ef51340bb47819bbe4fa46a7417782ee087476c417782ee110c289876087f306e403e8e591aa237840c680e106ae07644ad89590e3e0fe45ae47718de202ea3b0c37b081d1d46349868f0522399c7418dfd27d235aa372cb1f14a60d5c1338d4882ef05dc10e8e4e849b10cc9e84177816609349c98177043a03c402e81b900fa399c19381e30e821bb43fc870f0e6e093c13193a50dca0624a3b81788e833b8c37ec433017603bc0768de48dcb03c434986910d931dc49d241778d261a44347842f03520874733832702ed093610e840e839314ec284418389a214ea0bbcd6b1bfa3b8c0c68415129d05b60ac81a6816718a431a8319016618d431481c50392103a059c6350c520c6405980671a0a054c6e340b38166091c0c18177113e385c01f8e3f00ba05b4a008eab00fa514404382ad04c207747548379049a36b408481b7002a1b043fc86ed0176037c6f5424d80ce093468f4183837201f431a862903060c6222fc47d252d060e314816d0e4e4e640598087055a0984011825d04c62e5444f863508be17c40e481828be303ec26cc44101b1117e126840f80ce34ca0b6c0670c6a18a40b68d05049a0c620b6c0b3081e11240b68eb2881f0ab4301416d80fa05b444580b3010e0ab412e8263172a227c1239399290a060c1bdc24d2821060e03381831a4d093631a86290393054c188418380ce34446958d0d19f60a9c01f841501c605ce5b38092816718c431480b302da0d340dc8eab1c7e397475c85d30b3a3aa43a8857d02ea2d820b6c16d1b9252c40e4416da96251aa059c6350c520c640b980b3069a05b431486310b3a060c3498691049a3aac71f8ea91d72386c2be85d316c205c43b889aa849b1d84289824c869b51bc22f416d82e602cc0c1816d02a63a420b6c629016618c49ae817303060d342ce844102da0dec71f8ea91d7215f42e9875116c205c49af89aa86f74e6421880c5064e0ff41bd8b530ba6380c07680bb0dda1fe438787371aa90ff69f98ec086f70c9c31486310b3a4e64218837b0ba607945b087f90dda02ec0768ddf0afa37ba1bdc431018a395c70181e301da02ec37687f90e1e1cdc1278263260a05e4081814d1b2d0d3676c8eb3049b3bdc19385d3292d060e03386310c52344468f8d271a760c9c2e9859d19ea348a059c0b316e905ee0338d0901da34aa0b9c17326ba0dec6f08e611cda10ec718805d02da05ec05d80ed1cc61104733417b9cda10ec718805d00ce344c37787e70eea399c72f844106f2288c73183bf078e05547324173843a399a0b6c16d05460a8471f416d93b23972059c0b3018a053e15982dc81671a34224869306de019c0a98d3280cf05b40b9817b01660aec1a983550616019c0a786c9049a11144ee414f81664d940b9406782e6019c059c17302da02cc044814f030e00bc20780d7088a0d4c1aa824c829f02cc044834d02f602b405a8173029e05b46e08dc50306370c15b835304c20d5401883fd081d060e1a6814f1b8a370411a80b31b9a05ec05b80ad016a05cc0c180590c6218a426c92a10b3a4ee44ed89c527224d2c36688370796374226cc173057e4d62059c17302da02cc0428187005a4e1c05993f902e613642f892a08d8b1f5c37e45f182f6053c0c186c50ba6271a26cc17302da0afc1a98355043a0936042816d030e03fc995818927f2510c6da40b3869a05ec05680b502e6053c0b680591b82371411a80b3010e26e415b826104c60d4c0ee824c816708d40a78dcf02f605cc4438dc3057e02cc39786030bfe1ecc221856d0ef237449a88dcc82f705cc26c817b0e824d940b984d902f61d040b682bb06160d4c1aa8abd011217c499581870dca27740c480ff088e33c415292a08be313640b9817b0be21d020bdc17302da03940748ced02f51d0626c808902da0d343a08187005e103c06b8431088e2cbc3c0474189b20d340b9814f00b218c43148dc11b9a371411a829b16fe4a842ce843d0afa50b442492e289b305cc26c806785760bec55e874100ce50aa3a0c14f110e180c2248dd48dcb02140b6818701fe4cac0c4817305760c2c1a98355157a019402c89dd19e20314218807f266e02ec3728d9a8be30bec0a78dc689b305cc31a862909b217c49fc817b0487090c1b183148be303940a78dbc89b305cc0b686350c52136414b835306aa17c404293f92656061c18a8189005a03fc1b182611b5633c22f8c17302da0a5c1a9814f1b820a6ca078dc489b3))))) (q (q (q (ReplayFast.packedGroup 6 0xac434986910c621a3c0d4840129621674950834d0ba638c46f08d511cbe06342be882b133a17c41fb842f12ed10066ea80b30562100406586031ab510066fe80b3058218a431a824d062a070c99382b101ee52540408e4f1cce35ac02e82a1031a037c99b42c18d56093605982b106c625241a940bb8fee1c32059c0b3017618d431493f90625061e03d80e104da00fc047413f802a1b2c39740bb8166019c20080bb1a3e057c758813f03823aca09fc0b302d650746f581871ce63aac0338d1f058206cc02d8abd17424cac0c4824d253a3ab205dc40100ca02cc03380bb1a4e05640af813f03823b6209fc0671a4e0b043498691265606b4078807725663b6205dc18708022af45d080b30dd605640af870f0e4e0704a128dfd03763a0c075835700b6020404280bb030a062499a40bb80b6020407f813f0e0e1f5c37880bb01d63a0a393c0b3030e1a4c55e8ba10dd60b0403280850d224cac0d680f100ee1c9c39492b31bf91c9e032843101b20af4393472981664cac0c48187157a2e84375870f0376016c040872901d60d5c99a472980ca02cc16086930d224cac0d680f100ee061c9598e828e1f02040c38abd174202cc9fc87290e1e10e46d8472980be36c2375d3f900ce345c9e48d031a1206ec1ab86eb00ce4fe4681805b01024cac0c481d50e3e1f5c37880bb0862144c69946eb838234ca126c0eb0102093428d933b0dd51c3e9fc8d9b1b4e06d4075835701761bac3fb871903aa06246da81c126551c16080813e830f10040c38e8b00ce347c07b82af0ddd061e05993f90c6a18a40c383128dfb03cc16e418788020abc0c386f381ee1bba2e7c02f0755061e20082af0166019c69385cf1a76061c07d86ef86360b72376c085038217c20c3c067157a344c21d82a327f2340c02d8d09036a02040bd80bb0dda1fe4360806727f2340c02d8081010a34cc0e081872852348c07f810f1a1a0de468081e1008200522e7c0671a1206d404082af157a0194042888b02fa173c2b68607045a035401681868d57019c68d440196a202ca160c045010a1a4c348943282db081c94840b381662af40b68dcf069a373421c837905822af49ae8dc91b7a06d46e6805f1b860a8c6e280eb01761bbc3f387050eea1bac3fb871906ae1a343498371057a019c68280650c6a18a435581e9080208b4189856d03b605541df83c30976374a355cdc5057a2af46e186930d1e36fc1468265137617fc11e858b1bad10066e6805f00ce34140ac815327f50b060b68dcf01662af41a68dcd06f210e415e8dc91b860a8c9ae888b02fa37446eb83c91b7a017c0da80ed28d1093e15782d8849700c41d5417d855e162c2ff416d82fa3aac0598abd1cba100475c85d300ce347c349869116ca32bc0b88e8b02da26c20bec68d0d26093c1b880b3157a05f473d8df31cc20d5c125417d8166093c346869306e20b04981817c87fb07a410b43f983d208520e4c43308763ba20bec0b3049e1a34349837105822af41fc804902fa07241fdc0c1018a144a0e4cabd0d1a1a4c1b8817d00ca1a4403b81c909a214220bece67064e3a0c6fe835702f90fe605982bd270602cc15e824f0d1a1a4c1b882c103722af45d0935d28ea031422487511cce0fe402187410dda1bbc3fc87e70e1e1cdc3ba83fb0bfe0fe4032856d07fa0f1403b43fd8d560efc76342c1957a019c68b840f295a1bca127c0b300ce093c1608d1e849f02cc033824f0582349a127c3fd0166093c160c0f7055e0b02127c0671a76019c55e824e87fb0ff405982af27e11b963728df701c63522372c0ed01be3592355c43908663b022e7c0671a2605ec6958d231a6e0a8c219805f06f20f249cf43fd81660abc20780f705830b0416e43f980be3b1a160c6930d1a05de18d836e816705dc0598dc91b8a1a4c34683711b7a0d5c1fe82c107f2376226dc08725250ff66ea817782ee02cc755807d1bd606c41fe94011d6639cc6f580eb1c7e017414d8eb90d1a1a4c1b884db010e173c12e826104c607ac9f2930c8b9f034ca2f44db81d6017414d80bb0dda1fe439b8e5d03c6174c128876714750ff61608eb286f70ae430342c18892512c289424fa966344a0bbc1770c6a18a499e876082fb33cc59041778d1a1a4c059837102ee4e4c0dc807d02fa391c73d8edf1be601741ab80eb049e3b64160851308620dea160ce7b1be603ac03e86930d22358c0d481e5031a035c4b0895b0a1e17cc28a942e849f39ec6f983570d1a1a4c1b88e6104970c9c591417d8d1a1a4c059837102ee4e4c0dc807d02fa093c3b0824b0582377c701851300ba1cb404380d7088209746fb826304f603bc6ee822f26190b069c983570582395c1fcc6310c5216749b542c181d60d5c0dc807d058210ec289837b80ba021c06b844104ba098c13d9377261e08bc71142c186ae06e403e82c10a250c9628a81da8583017404380d7287e0974131827b261208bc717424f80ce0dec68b424ba8be079604386930d1e4d2412e417d8d1a1a4c059837102ee4e4c0dc807d0c6218a4160824b0ec21bcc030824f010603c406c843108824e642ce8325064e0ff412686ed0ff21c3c39b83f9001e078c0be81e51cad0fe612a85d31c060d5c59143259cda37841ab936a849f02cc0bb868d0d260dc412586910d1e0a440d483250f021d84a4f80b302ee) (ReplayFast.packedGroup 6 0x4b5419a80d9010606a2682c1d51a0a023a6e2c04f014936fe02882169b7b4eec3b94dbb848236d61bc83d11b5b0efc6d5c91f00dd369e01e805b01be36843828da3a6ae1b8a6d0c191011d367e32582169b3714040d64d97923e01b26c8c0430149362e010817e9b0b15c42fc453989a214ce29c86990a6535fe15882d89afb023c68281d69aeb03dc6b8c049254535ae1ab81b50db535960dd93d69ac70b6406b846e827f04fc1104d5b81f60b626acc03b00dd355628286a8959b01fc1518acc9aa33a941104d4f85620d8c6954d4d93b60e92147c285051d34ee1b082da9a6f11ec26e4d3383be2d64a294d2f9642023a695c0fb05b9349e1b386a89a4719a40484d1f8f22117268dc4e90fbd345e15982d49a270a949d14d11864e06e40bc45f18562071c2f84cf5838e33d2686c51b08ad1bc60e180630de134260eb80911a0b4eec38d4d038442004c1df4d0188922dc267dc30d060e18f267ac2bf256133ce37d86e699e34f340eb49e9a7821bec9b689e900d933be01b806a99db0b8c1954ce983ae1c749b6870499cf03e49544cab8062085a5d0c51b03ad2e360a09329044d1b1e95f86c696ff00c41d34b7983ea04aa5bac77f26712dc615f860496d314a42394b67831204ea5b0c02304212d769e0806e96b31b5c9a9821e851f10a4053428b851e1a941454b2f965e1b8a5a8c56707512cde3d1861c937726ec0364b2fa6ae24e2590c10903622c7e373936d27ad2b0e0478aab8dce4f040354a2381ea109c053473d8e7a09424f4c12d096e05024eec68b0eda0d6a4edc38106fe18f24ecc04d051210b405349c784c6028a4e2c06b13774c1c49c49ab8dae26769ab93d68e8720043dc851c8e73038401f826d0e850c5e39c936d12710c3e187862f062d1d0e03d874282e701ec0b9495b80ba4c824acc05d275d253633e93b68bef0aa42fb480b80a64aaa403c08128fd05be21c816e8d9b017c366480583664d12191c07f0645200e14e93c28807020420147ff80be4f823fec67d27691cce03d87328ff319f494247f78b3e3e1a3f7cb7116f11c160d987048fcf06cca3647e38366511a3eec43528e51f6e03d948283eb1a0c0fa47d980a208421e9c3d507a501be02c806e80d70164035406d80b201b2038c05900e1175e33f85d68bab19fc2ea44e58d021392270c68109c1137634084dc8ab7190c2ad455d8c8615720bcc07d02f1087e02e821e812701ec049425180fe09421dfc05f077d023e03d808e87ff02041ff43bd80be0ef21e1c05f07850f0602f83c084470174111422780ba089a110c05d0441089602e82248283016c0a0414380b6050a0a2c05b0289024603d8090812b01ec04a42f38c8e0bca178c64705e10bd632382f48927191424944978c8a125a24ac64509291246322849085df191c177425580fe0952333c6410ccd1ab633e86ac86571a0c19544e38d02138a26fc68109bd0cc63418330865f1a0c197432d8d060cb2335c6410cd5123e322848e8d5f19f4357425380fe094a2afc6430abd155e32185568ab3190c2ac47d78fde1f8a3d0c7ef0f411efe3f787be8f971ffc3fe473f8ffe1cfa361c7e70d851eee3f387ca8df71f9c37d477f8fee517235ec7f70d791dbe3fb877e8edb1dbc3b6475f8ede1d7a3abc76f0ead1ee63dd87b88f5f1eec3d747a38f761e8a3ccc7bb0f311e1e3dd87868e2f1eec38b47d38fba1f4a3e4c7dd0f911e163ee87848efb1f743be47c18fba1f02367c80b0d9d1f3e40587ce8ecb1d943ed47918eca1e423d9c7b30fb11f363d987cc8e4b1ecc39247a58fae1e9238fc7d70e3d1b063fc86c08e471fe4391468b900e1a2a400c8050d151ff63fe868a8fcb200c34547df90021a2a30ec7e50c391b3e3ef861c802b1b3c00a46c78d8e0052361c6c300291b0636080148d7b1af400a46db81ca016436d4349864e06e41518348929301746ac49398212223602d93149117141497448878c8e5012176c68105d91ac633e86b09093021c9684259810e0962415c649255902ae04180aa814f020c053456b8c9615aa204c08908111036044840c845b01941164261810e098212dc08704b50976043825c84bf021c12f46738c9219ca252c64d0949029604180a48147020c05140a9810602a203bc06100ed19d632486748cf3192433c46778c9219da0c0c085030105fe042817e830b02140c2424387e6090a3acc0870eb1202621a8ec68fa3011c952478181f24de23bac0671a751d9e0338d2e8ec7019c695476180ce349a3a8c0671a451d060338d168e6f019c689472f80ce3442396c0671a191cae0338d088e53019c681472780ce3402387c06719f51c360338d048e0f019c69b46f1857e4fba375c5e70d511b6e404806a8d97098c10846c9884e11ba310c6db0fce1d149e141a581ce4e320d1c1a50d4e068a200c5eb05190e1e14e80eb06ae0b221b9c1b906d62d640ea436b83720174310434d8f12116a160c7b30ec509361b9869b06d5090e05986350c5209349fc8242849b02cc31a8629049a4c9c18a81c3058203dc1a680870eb2007403b815525663a721a6c2c10c5218d41268315070e0d343498691035205346ba89b0870f03dc3148635062a4c9c34986910d9203dc04180430d261a4431a86310502053403b81fb034e0524019838701490d3605986290c6a093418a81c3264e)) (q (ReplayFast.packedGroup 6 0x3f1a9f4c3d501a203349f453ed81a2033446983d502ba4fa628593eca77b1944356428385060b52733c2a71ccd3e6e26384bb11d5234e460806127663e22460d2d9078e0f24490866b0fd6505c46088d309e24b3447348c188a223047cd92d9078a0e6c2e44f9ba7663e6a9d7d2d909ad4e9602b936ea68b0cfc97d53398932135a79ac0cd004226fa782d2f705dd3c0699c866a9dff3bfc780818f1e693bfe0c8818b1dfd33ce0488cf30259205e030807b0102205c78284211eed4b669d293e925b24d143389401099e033c05f8065277a46a442782dd275d4ef61e280cf017e01940308025002e0f2c7ab83a9109e159c16e93bca8034fa426a88b89e3f018478f83c91e314f46a0b87b526cf13c428f4dad802600146d64f3380c6018479983c91e593d2e0308f4b07923d0a9a2c31f27a14b6619093e9099e1adc9f493a525b219d432e93b31f364d14910806526ce46c29a2c4d511654b669f484d511724d142dc93fd0242234c9f484b325b14d169f484d5004a005c1d452f38bc64d1296cc901121a239c278847925e64b6472d53fd80c2018c0b04dbd9b7a02429fdc025002e15941d453678aea48da931c65f063a4d9a7cdc0611f36498c1eb8f889f370f2c1e48f9aa7e717a435453ed80c23e5c1e5925ca7d711e424753e980c6018418f8166a2cf01940308f5b22ce08ec8cf53e580ca01841e383d51eb545a603280611ebe45a411d91a09ee308bc1188f70a7c74c9417753e1846a213a9efc2dd24114e9618f93a4a7b734ac90753d99a5648029eac06300c23e5c79884a71f114e969d293b32466488403190b3094e239a9e9d2210afa48e29e8c0cf019a0194031830f0cbe4d9c1a953cd8eda204a731c3371cc521161db8844a797141428383a4a793033c05f82dca78712bc96c848e9ea3019403093c3279245a411c8f50a79301940308233047e3d7a9e1c06500c23e548e2823123294ef67a7822f1ed54ee611a823122e94e9626a831f27664e929dbc065276b151c2cc53b381a2033428553af80c23dd49d4c23523d54e9e00b8023042d4e9691793a181a202fc23952fd8d424bf22bfc6dd0eee0f2c2bf539f8536256a366c6cd04414e6e154822096bb115c5ae878ca73344941e59126a72f1084205478387fe17e43d98782a72b06dc0848140870b0e1431e53938542089a9c8c0f100ed1d963b285f88fa7066472347ad8fa61eb29c7c06300c2058a9c6c065045a00a406c538b8fd61ef42ab52c38d724b0a9c4c483074d4e1e2a08556a61318343079308a70b140429b537d8ca219929bdc6170ab9395e2788e568f0f1e1c3e153798fca1e1420d5377866e17ac0508290a6e70e241cc80328b9f006c2e75371809e02aa95bc647256d4dae8cd91ab0ba646d29b4c65d26cf1adc33a53658d6e4d862678676a6bf020c04281a29aa33544037535da3a6401413391f4a6b71e74257534989a619da7f5c26d1fd54d16102855e9d533aa428f46c78d8e1c129a1c61d267b1e64247533b89ee3782817c507085d408e8179023031a3eb299cc7eb25ee505299bc2f1266b1d5c3fa92dea65b020c0438291051617a496a53278ab24c963e08752a6430cd4956490990a616bc48452b7a56e221a98bc7eb262b4bdc44353138a821562988c3f709b94c3e23d8490a61713cc3ef530989224c16178879b8eae1e6a97fc019005208422c2c5850c794bf66cf8292a5eb1f943e08556a5d30a44971c0c9017a0b726dac4391b694b5600c8029042d4b4634187caa54b1d5c95252c788e610ba959c2e325c14ac601b806d0cd21f6a956c083010a14040d44863824e218a7e4c19103163f223ebc7d7101d4aae06480bd05b1387e70f87dea55338d424752a58fea199a7ebc18f1fad4a8e15a81f104594a761578f86a527013c053528f8c16185c25641f783ee07e431e528580fe0a64a0f4f8783d208b277bce3f066e029277ac5111de303042384ee980ba077c35e4ee788760de42be83c29dc709048d94edf81e609d40534ed9837e05fa768c2ad05b10ca634183290fc13b362d68be09d8f169c2d08bdc9d834dcc3f44eb7a51e199a759c5410ab9365e6cb83bc9d63509c26f4dab886a0f2c6d583c09d5b00dc20a80909d5706dc08481789d531ee44004e91810e0adc06c4e8f880e3eca745c10102123e82744c6c10db13a0e2b382169cff01540194e7b8cc218f273bc0c50186180a739c2d3066617ac04d82909cdb0a640f0826504a139ae21e8571077d399e0d9937102893996278851d0f6a505c24b42df850a03cc05342d785be030c16b476ba5ae1daa731c507014206b2730cb1313a616bc5814e5f86ea17c429d4e5d8a7e156272dc479096a124272bc4791cad39663dc88109caf12d435884910f2e203a727c5010a69392e35b86a89c8f043c0bf4e43889218121d6c0f508e10e8e1d1801f075938fe07a80a69c6b1e644004e3189d2147a2ebc5db0bad38a625c8e29092138be2a580329c531e64711c7f325bd387e3cb84909c37194496f4e178a9615240194dd789d6375a704c1370949381e25c8de09c071a2c30492de9bfb50dc3324def8f0a1eb26f5c2e3066137960f5825a8baf020403f85d69bc350dc96f4ddf85da1eac6eed42125bd175e2a085d69baf11ec2714dd380ba1de49ce86b31ba34e8c00582209b93006c1084dc78a0e) (q (ReplayFast.packedGroup 6 0x206a79cc29b046a3ce40738f410fc6453a7a0c3d91e8206ec98f4f418d6a215c79b88549e73018c86190c507aa14b48604f379d82296a790c53b0947009400b84a309fe0e9278bc17f1e710ed614d81df04da05cc04983b50dce4f741104f1586ce34aa785c22f273d20660cc881901a203342894d3b8366076a40cd3d511cd205e01280170846128c1d24525884a11ba0ccce6705ee018440c81990a5214920ccc81905ee01840cc852582ba3df20ccc2f71cce20647858f170b360f1406780bf00ca018c03085250a563c540ae84cb0d563d5c7958d191e823c3c35481991e6e042440b82a1054e0a6c7b38f731ed609cc69d481780c20f140128017074a104440b80651eae3dfc5a88f4f03be03b40318f2b036610d406780bf00ae1dfc0a38719076e076c4ad8355045e0b747b54f1fa81a1cda78ec0cf017e0b6278dc0d100ca0184012857b1e33090c3b04f1585ee20640308f149e2f01841e48f1582ba3de2785c81905ee01840ae8f7496cf13ac987481980ce399c17b859b078a01940318057004a005c40c85290a4a14ac78580e502ba132c1d48f0f0c961aa40cc8b67243a42c487f91ad07a201f4084923116a2461401d81df28a61b5c9ab86bd075e1f9a5b3c017078a0394032806300420f2c1eb90af244646a40d98b512306514c36e871f16ce075a789d33528293c3e01280170752179c1d24f0b82ba45041e5913c903320640ae9144903320640ae922090330f141e58f0b0a5e14c426580e500ce018c012801707520e9432585e70822109c354815d033244048599003021206dc40c4f0b82ba48ba733c59b120123fe30782f0903701948dd93e523711c9e39383d507ae497a393d25707b2496a17bc59b078a01940308025002e0bdc8208f191e1e415c1eb905d0e4e206c1d385671ccd206e2cd82f700c23c64787905707ae417482583d520b219c43938905103603a4032904100ae3c2c1cd88df1e2623fa785c0611e320f5c82e806520820f145a88e679cce40ea393c2f700c23c64787905707ae41741ea905901d2361c82d8063203a019482087270b360f1401280170a4a14ac81881b309962d449fd83a91e1640ea789c6550cca1fac3f487bd0f3a4a3c256855b08fe120401d81df1d12514a788c4cb07493c3e03082f720b6018c786ccfd10770f149d042f7878a034405f82f707960f441e7883b20d241945b4906a90770bdc2cd83c510764e841e58f0d201a40f2786c0652086399e118884690770f1417b93a7079e0f2c03087270b3601940318025002e20ec733901f20864184292852b206603940d984cb16a24fec1d4903d1e171aa42a9803b03be08c4a2986d90dba1c8c38f820b03ae076c131818906aa0ce2733c06300c233f629481629077018c8319021206e26cc41d8f35205526ce06880bf08dd20ee08481b301ca10442138fb9103306344d942f780c23c3403080651e223c740318f0b078a009400b816309663e4429484d309963c6c78f83c90752158417b8f210afa20ec330859c85ef018403181630a523c6c26583c51e3e2d447878025002e0ea42b080ed079210d426984b31e163c540108819076e20ec24382f6903317b403080651e22018c7858cfd00ae20644758e670ff223b241dc913119e239425484ab09261b4c33242f780c201947888cff0e4e033c05f85890c7a0c6c17b82dd1e2e3c4c1ab822f10753e4603093b31e39166e1e280d1017e018428a86c50b363e442398f1a9f371ddc9ce92bf274600240a04f918a2a4b647cd86c50b360f1406880bf00c23e442398f789f2305742cd806101a202fc1e286c508e63e429f6c5470ad5464e41781d1114d399606780bf0b9217a416c48c1876a08822cdc59b1182057473248c19182167c2cd86c5078a008c9f683cf280219ac3f987b90a46147427a8dbf23254f7e153931ea327034406780bf00ca018c23990d12382464c0d9803b04621b6c1aa93df00ca470403194038fc64342a00d3ed079e23042cd86c5078a4b6406880bf00ca008c23991c11b7e464c11888549b7f159c6df53eda5b23e6c36283c501a202fca0048c18b36399436283c501a202fc46093ed07b20574a00c47324ad4fb696c8f9b02ba497a460c3cf07a2166c73286c5078a034405f815d08e649d22cdc6c5078a034405f88c10b360f442399064a7d34bdc17a459b8d8a0f1406880bf27d1165e2cd862b0b2d230636283c501a202fc46093e988e6415a460c6c5078a0f3c9d088c127d24b642e453e980ca410c2cf92d90736159c81e823110aa210433584f3259d23061e783c5274201948218b51207a08c446053a7804a005c326864b075148060d98f9e9ccb1b141e280d1017e3994239904c9ccb018c0308167078a4b649d34b51804a005c5a848c19cca210a0ccc021002e066409d46c5878a4b6403088c10d8a3dd41ea921f2402412c9d3c4a109ad48063629108a32304b424484d6a213018c03090e782420582806c567274d1b1646080d1019a018c362850b21891b1646093ed01a20334362850b20b526ce01b8b1f01211b161e292d908aa114446088d327d2135c24480cd004200e408093b322a206cc679900d0d8a06240c5817f22111b1603291bd0072033c09686fb0d8a1c7436e81d528a606941aa919113664802679c19119e53f1e7e390e7031e3f4a7e3c1910316) (ReplayFast.packedGroup 6 0xf6e0329125046a0f140678025002e008c1eb915316a20ea488e855303be082c131826504b644b21b9c19907ba00e41e2806500c603941ed882d06e61df405a80b70366425486090a50d8a069411a86d70db21b849a986f90f2226cc244812d001e087a4d9c025002e0e94208845a8efb0f740cc80e500720f1403280630efa46e486091fd0202069411a86d7102e4d5c28a87e7136627a492b477d87ba06640728039078a019403183d70d8a075c38e93c10df601ac3be8ce3034a42545c391be99c7018c90190a5170f2d440808825891204b21b9c37310351b1628a86c486e70f140cc83dd105a2e1c1eb837307aa2094030875100c6009400b8daf2186431c33893cb0b352e1e41683db07ba066403190c1104b04049e48355170d0dce41683db07ba0664072812100ca018c030816102c6338c41291b92182441c693835506c60dcc91e4d2780c6430401c80571a4e362e36b8d2fa6ae1c12693c063218201948dc80e5019e02fca29918d05aa0a041318d2f20152096412882899c703346c549e98366040407280390db21b7437c871f025a075c2448515275d20b61ed8199019a00840c4818b105a05fc883482d80420624066819907ba05fc41648c1893e0e92416c18b031203940308751017e01940318057002e372c7e390f121fa41cc05281b30856108421691050a5a020421990f9034a0a6c98d48258966132c2698825104e20bc23c8655095a1e8c71148298d8a20a2141c3690505206e884819890330334010819b02fd0f6e1ed81b300c643140cc806102423c321edc3c501a202fc1ed84728507033c05f82828efb206c8b3823122f10f6e1ee819901ca00e409080bf002e3c5c38e93c100d60f6c693877d1dee20b406780bf002e008c73182d904223d023becd272782039401c80610ea20f1403280630efa4254720810113d220648dd477d81ca01843a88121078a018ca29877d02c6206629788c08efb005c0118d9f1c310f6e1ee819901ca00e438e93c100d61134090806300c220646cd8f1502c612cc2698827105e19542d986650fe21df41ed481987ba066407280390e3a4f0438d93bb078a034405f8f211032338c0484f419036459ca29917896c3005c5b04f2d819e02fc1b482d490331a9c35086a500c21d4406780651ffe3f940d288191fe93c8606680210312399a78bc51507ba03940eb8f15819a062401081991a4e399e0bf8fc69a4f062405f8017084e0292674c19101be0242251c025002e128a1eec19900c2349c28a8f4307ba3e14076806100c63cb40d9805719d2033403080210312062c78b4dbf832234221eecd27033204841ee938f09a601847c589210b66213a1eec19900c2018c09083dd02c533ce01e80df19e50f762cf8061089a3dd4259867107ba1df43f8866b1241349e1e280d1017e11cc0308f8519e31b1448049b3897612fc96c8904918314c435480d1017e10a4237481986d234aa40bccf100d51f6613680928fa71fc433546d380ca01847af80ed1e79166e732852da7920da61b48d268a4f1b4c33544a389fe13f41d243b58caa4b7a1b3c66725f20bc217bc06300c2059a16dc3cf07960f4493a4199878a0bdc733819910320ed425182db0a760f1425193a7076a019c03180610a4a1aa40b380cf1e290b6e40c82f71cce06641da82db0a750ce60f1895a85b7066440c82db079e0f4403280630672457c8e490d90fc6484219cc2f71cce066440c82db079e0d9c032806300460ce484290a9213236fc11a829b211e018c1e780652132077c07280cd00ae1f4c83b807d0362514c36b935311821dfa19cc2f70332206416d83cf0b360f140668065004a005c0118527234644e46df80e5036645fc01d823103be514c36c86dd0e461c7c0eb81db06aa0ce4131820b0fa6154c87d83a7031a109c7fc452785ee066440c82db079e019401180e70a4e36fc8b5803b0476033403287d3138a43d2293d3e110310f661e289b286cf0f149d383b50a76019c1e285250d510b6e17b8e67033220641da82db078a3c8216dc2f71cce066440c852d076a019c1e2806500c6149c1ec921f218646ec8a78ec301ca3d0492f85250d52205c01183670fb2463c01d8065237608e406780bf00d61b5c36c93530e460b6c0ef826304e6082c8ec85a31ee70a849d547d984fe1f627a0c19900c60f6486182f71032453c0d980e500ca46ec2cd80cf004636fc8c794530dba1c7c0ed83551a56205e3f191fe87b30664031806102ce20641ec88171e82454a292c0d1017e14927a0c063218e01948df87e32406033c05f86ee9e7308c46994817817e0f14068846f0822399c17b8199103214b429383b500464e9c6df8425084e205c40d884e955709b455587da90370b0c11a9166902f019c35480cd00ca018c40b83670fa6467c85291351fea45e487c80e5006e08c44e2481780ca4f248cf91351fea45e4072803728a61b649dd87db0122098c19cc189067114b61da83c524ba0f5492c88170a690ed606786b9076a206c79c852d27b13ce69e491fd07aa47fa40dc6b9019e0f2c1e7881b0a5a4f24904481ba7b649ca1dac3c501a202fc032806300ae008c073881b07960f441e78f39046a3d0493990d724ee36fc237919722ba1044213803b03660ed480c4f4180c614b4a0191589e73471c29691c09037019479c91bd0a5a)))) (q (q (ReplayFast.packedGroup 6 0xf149d3806500c200543698f5d1e063d9404088410ce204fc2cd8f54827f0f14420806100ca3cf49d380d1019e03347b1813f053a3d6428884cb0a563c3c354835f06a504fe0d98101274900560cc83731036211c0d2852f050614941e293a70202018402b82df0996128c787845b1e8a3d2c00a808106f22d4429683b71e763cfc02081df045e0a6c09f445b86e60664423881b034a14bc14182df078a009400b84cb074a015c22d870b0e09116e1b980ed0822145421a879108b500561e2843502020344067806100ae3d147a5808106f22d4479d804103be00543bd8ee7078651147a642df86e6066440d8847034a14bc6788283878a009400b82830752132c16f80d1019a01842858f9285bf0f141418025002e0ea426582df01a2033403086c90a163c2216fc017078a00941d3841101a202fc030872508e63d1a141c101078a018402b8025002e0a0c01e82df1e8e06443928411074a12240968d2f0ded0b7e14183c50d8210441cd83c500c21c947a48529275d0a0e1e280d1019a018414186c929323c22141c3c500c23d1c78385311ede21040308525274e005c7c9828325b2135c1cd82df0a590a0e42093a7099614ac78782830d5114c60d980611f1a10e404080651ebe040402b80eb0a6114be01280d10af50f7629783dc8a630a6c9b74525819e033455480b287bb14c435443b181be34121d7cf1b01a2033c05f86711a56399423985c905b214bc32592c2834b0f141d786c907ba0ebc1b983d1033200e40338847078a01940d2912b1f9a403436080dd222a1044416912104762aaa0d2c3af108e206c0d28067078a4e9c29286c1084614b20d2c3dd075e211c1b98199034a03740738fce834b0f14360841101a202fc1d881a516d23f62360c0d1017e009400b8f1108d906960d286d9277600e4360809287630f4401c810100ae3f3c89d83b1201a445a360c2630202069436b93571aca1b649dd83d10072015c0108023076202441338189031e1b04806914b04b244c2360d11b1db243821eec3af06e60f440cc884710360f1406880bf00ae0f745c384730366039401c8101004a005c28a852909961b241d284111b7e1b046b290091a9e3fea360c0e5019e02fc9b692bf0e3a1b740ed945306aa0b747fe8b511fb50f7607283af033200e442383c52742132c36488470a5214540d98199078a01940128017074a10446df8fe8875f0dcc0cc88471036205c4e389e9163e0ebc1e5806501a2033428591c2875f03941e283cb274e015c5c389d90d8219c41d7806728a62d821d7c057170e0f141e593a70072019c08086d70db24d5c37c87e707ba0ebc21684210a5a48148be80811dd11b0607283d1079600e408083c500ae3d448ca806b03be1b5c36c86ff26ae10843f39267075e020436049d980ae2e1c1e283cb274e0f4403380bf201a276490582811e592e1e0d980e50202069411a829b0dae4f049ab93530fce0edc1d98dd0963f0f2c1e88b1f170e403480b4b878322039401c8057002e008c382870327761b2c0474b1f81ca0f441e580390202019402b8b87163e47141d89194970f0f2c06880cd0a22405258fc67101ca0f141e593a70072019c0808191163e2e1c03586d90df246425c3c59b22d12c7e33880e5078a0f2c9d3803900ce040402b83b1163e06945b0c59b22f92c7e02b8d8a876301ec1d849e9878a0f2c9d383d1007204040328057224e456c4f48fd500f60374806911f0763077c1d89453075e3a224f4c9e9201a447a4f4c065224e00e403380570462077c37f842d084214b48aa913701020de474481a48763077c118807b01ba514c36b935726a63ba40a083b1016a08824e3c19906e6206c4238817108e0f1424f93ae9033505c2474817878a128c2658515078a0f2c1e8881906364f2401c80bf00ca009400b91372416468407281b307522d442a9917d0462514c0ef88170db206240c887231fee271c105481989960f441e583c510320b0c0328235238a2d448b4481987a20f2c0328819238a1f8c8ad4819899640341e293a701ce00e403586d9277614541e58067078a01940128017074a3c3c20889e92732470c0d9881719d214ac0c58fe70d52206487949e981ce0f2c14d87e31a66447a4d9c4870c7923060c8818b1f95211e0cc8121271d1c9601e810103662c7c67446c981a202fc36446ff817e009400b83a7014e0f742a982630dfe1c941054841804a005c21588c0905b14949d380d1019e02fc695846f08e60b6421192c2904b1074237477da472489c2e991d08d7f0cec18743dd817e009400b80a5074a062441243db84da023a1b9c3dd033201941b9913d224a0f6c89a86bf1e3a0a143be8281223a08c405f8017014a37b40308751078a034429688410a0211b4423845122991df678e82851bda01843a8842b0a591afe0319081020201948928039078a009400b8fd301ba3c8435f86e7011e0244131841116c24474a2986d90df204b4362c48907491afe7908fd301ba018c840810100ca449401c83c527821bec0359453025a08e488e848916a2454a1edc19906e60f74066802107b60624733819907ba0dcc1ed818900ca44940d286df0e920a6c11a80e7017e005c35f80a287b7018c840810100ca44940d286d90e461be49dd80e700720f14096848907b645340128017074a104421380911fa5) (q (ReplayFast.packedGroup 6 0xea27aec5ef0cae1ab27acc47b07093d5630782ee9ea313ac27b84f118153d3625c8c829e97187c31185929e934c1424b4f47840e27322c0c3b70b4e12fc2c04ecd88f23b322c0d2df0fe21f242c04dfb8a8617bc6fd4e2f8ad60e7c7174f159e2a313a7a2d32505e93cd633e86511e6930863cc93ea870b1914954438387060e12550c4b9098631e2539c5db14e5290e2ef85dd148529d655085e30bc229d2550caa10bca3082539c5df0bba29ca7a1c4c3024e3b624c1cf431e8a25b427989829e8b13d427d8bee9e8713dc27884f912e53cfe3e187c50eae1e6479f82f29e83130c76cd3091db13cfe30d84949e7b17742ed8c169e771d543ab87990d16184c24a43738bc20dca6bec1271afa125279ac6471bc13cce9e88a689c6b38d424b4f119e2232f2798c67f0a82176c95c85589e5f12f46384f2d87a64b7a794c659129911d628f84750cc93c9e017857a9bbb19446ee4e29866638a2792c6410c862c1263ec4c7097e31f2791c015117922ee00a88ba9e431904323887696bb19545ae4f1d837e0d4a78dc0f900ed37ae0b58dea9e2f192435a86a89e2b12f461b4f11896a3222787c12102d606aa786c47918e53c2e3418f098c8e4aca783c33f14b64b6c6764f038f321f0a77fd41525f2296a0fcc1f903d615aa6e5cdcb101d3bde25c84c517853bd625c84c517893ba62628bd29db34b7c6c2c7eb25ee505c6c24ecd8f3612426e0c67d1b8123fe3e587df0fd64b5c47f86669d6716e42a38eb29d8f38d424a4eb38cba164a744c5ef17c1399e2f78cbe9ccb17bc6304e5b8bde2c225dac4bd098e2ed21e9d3e90fd50b6e16d83d29c97015410b416d8b5e05b200fc01f042d373e23c8dce9c5319247254e239d824b7a6fdc3b70b01376619f8b489ba31ac472c93669b9f19547144dcd8eae0bc26e5d42114b5370e4da812718d537063e587eb14b514ae2ba852a9b7f0c6c18741f5867e07d26ddc67d0f961fac9be4daf82ca0f9c0b04dad8b3a17026d5c1d117452f1e26084c3096a2f1a6d0c5db19753646775851b1bf5362e2ed8c5a9b0b12446bec61b05e1359633e86511bc134cea1b866a9a5f24642ed89069a4f130c25a8af2962319f433f8b1096bb12f46f0478381d22d7221dc43b0f05341621c8dba99e3037c6be4acd83722b322fec0e90bf90dce2d08372833303ac0cc41a581be0692674c69d25f915fe074857e859f03bc1674ce381ca075a66ec4411de92f7e0748daa97b310f46c2416f81d205ba3ecc03f0fb12e1e2ed938696d316847664b61807a3682272c47d09c90c8e1518322900703ac40144038872100a3ffc2a50ffd1cce01b87328ff319043fc452f80aa14ba251c1c109452d460e0817e87b703cc1ed4b1f807a33a2561c5db1d652aae1909364955303dc1274a6989e2396a4f4c0f51ded0a3e07a828e8e0b016c38247db81ba1f6a4ecc0672569212603e80811b9e373403f8dc3157a37047298dd90c6218a44244185830a00bc99580d50af606fc05949c7819a01840688513081d143e0e0850e91bf010c9c848d381ae1022465c57d0d99231603e807f1bd5230622482b901b121262be859d121d211e3168676908b00b400d8216908318ec18a483ba60e01b2416c047270120a6223837a8d9b36b4366481b8892205e0e385108fef078c9c9472589d61c92393c727199a178461447278bba176c611472589f213dc4b8472391823f5c87546ff89fa129237bc65b0caa196466e46d381f614ca364c6610a8e164a16dc2db0fed1b0607b82dc87a70b6c7ca83d31f310b6e16d87268bff2f7c7638bd88a4b00dc29245fd87aa146c22e459b83be0a9c10f453181e23642297c2710ace08560f58214832713bc0c9452d8a9e00ca295c65114d21ab213ec1f1109109e62b38055042a172413c827d0cda0f74354842308d5149606e8ac28a1f04744df44a3888a143a24fc5fd01ae17fa22dc2af04590f6e13a804f01450ebe2f0855686e7194c29f938b0ccd082e10588cb097a2312105c4c30972237a012c57d273500564238025002a0dcc10583c501a202fc23983cb00c60344066850f21a50d3628381ac8417018400a8063004a20ec6788f2e833306441ed4025802a206c1b98199004a082c1e88529078a0194031834d016a02b486e909b075e40348559091046a34ca1a6c52900c60d3484343d98dae01aa1a6c529078a0d3403186c91f810d3607280390a2a36fc20883d88417018c0308015004a14a4798402580c60054030820b1e5e206c1b98f33078a128c9d3851500c601843948025002e132c79183a51e1e2d442088f25069a14b4794434d80c2018c0328f2703be10d414d822f08b603b41a6445ba6a62114110420b878a0dcc00a84a3274e018c0308729103606640678065004a005c011803907960f4486a90970ce2420c07284cb07522d442a9908d0462077ca2986d90e46082c131859b214e099412d909e86bf13ac23d848e85bf13ac23d881885071ab494192de834b00f46df413f83be3c2a00ac8470332206c1b983c500c2009400b81a50a5e0a0c00a808b027e128c24f83a51e6a141c77f8828827f06641b98847103606942978283002a022c22683c5027e009400b83a51e1e10ba09fc19906e6206c42381a50a5e0a0c26588d3120100561b981991036211c0d2852f05060f2421a844d0a4a) (ReplayFast.packedGroup 6 0x132c29a81a30a1e1292387d189200a09a48e9421b8e82086c38751cd85c64bf2197c24702d60cba8dcc20324952d5e340868316ad2d368dc8b4d09da2cb28dcc4e909e62caa8b8c60f25cd45be34d81ac9ff30cfc5e34feba3963fac8b74c1fa372315c27b8c1e9fdf02249704bc188f22f027efcfdf239a3fe4134917e9fbf3f7c132826d1fdd3f7e7ef826722e14bf619f832c9e3f1d040598f1f0e592c3e58781a8843726e410d82670e6d37260168dc8a5f3271c0d481ad010a4b1c087933300a602cc970c37d006536ee3208dbaa5b704040a04f1f93723c7a128c5d304a14b1e018802d137e4cc406a92bb8af602ca95acf7b23e208d48d752b3857608b2957c33f06b54aa69728886a4972f1c3b5888698eb45749258357241d312e2338c7518954a4633091c50c794a0e01c806c9ed73dac7a793b922c949de1018886a4b3030c0608352a4af0f241eb8f74a42f135c0b451c585d24712511c04f144546860a481629ed746847b551c585d600ca8e1c0151079470615e822c8d5f194435742838ca20a0a8ded1b11efa47cc85987e3228946ee19f92e71b320cba8dcc4f109e62fea8d0c23b045e3d5a8cacf7f23ea08d48d941338a0a49ec019813309492d165a2888715d54646050902ea31f18ec188518da42e47c41ab914286570cfc1954f6ba33a4ee47b551858a023c5a088c111022618f28add15b233a08e47b5501b9f321ccc80d517d863e0c428b4d31714b5459e2768f28991f194c647515b846e09047ab4f658c8212e499d4dcb9b964ef2626cf651899452e57884bf159d450664c84bf17d53f4e3288eb69def08247e94c3b98ca12e46484405a55e4efc202883297cf2f9c25f8c9497773bdc5dd84bf18752ede5db84c509722f025dbcc33097e2eda89dc6510caa326280bc209202d14961368524a26f168c66c51358b5a16bc4fb4f0d88f63c32898c6610b2944b662484ed17ed44ae2d789eca24f2ad41048b12a1eb43d43fd51258cb244843564c13982613ac2768bf89827312c27b8c129f8332d42758c6a830711940c1409f813e014c1a6446788f63f02230c46708c203625e7cc79097e0e445e74b5d8c822d72389c2ab02061c4a60cc4ed1831403680685588a5b15342965121a83212ba88fc61b09bd447688282ec9c4719447114ddd8d623774407506b897a131c8358391178129f625e84c314f93ffe9ad87e895874f8c56147bf8c8608243ef87bf25ae3ffc1774ddf897a377a88dc0ef08b11f4e3e087d2a22f03bc14f930ca22b1e6c24a5109a1ea1d32758c65908fa3ac49734a21994213ac62949ff93fe13b45105107811250f2733ce67198d3d1e1048f4695571414555510582d6069a555caab0c5a43fa7a3cf47149d408681085df0bb62a8a87fc137099e129287ec31f0ced3e1633f8f84a15713c485550fb89820d7a653d3e3262529d6340867f194d1eb63b582f08bab1eb42ea4a7394e629d2798c6431e611abe96f92830d5d377e32a8dde9acb19046b250f9888a102a87ac7a709bd43ce26092eb259943c606f93bb16c1438626084b51789434e18f8674a15f0c7c33c50ab89d231227a8c02d0062121a568c4f309e22b4273dc7cb101a1ab2703c44508112fbe32a8e0695b33d445f74a6da59e4b7a524ca490bca17745404a4997ea177c5364a4394862b645244e03803a00c41d24c438d0219fc64f4bef97de13cc2748bec97df2fbc2768c429773192c2a38e7a97532ea42798bb8996719fc6594de19c061d5c17786150c1e3782854c47b09bd2a7654e85dd0bbe29c254ecc190bca2a72774c61505dd2f5663285df1505149e340867f188d124e2938492978f0b1c1ac4bbf8106022405e80cb258d2ed65ea8bc7176a2efa62ac6030b392f5662a8ee917a9315661a8c55097e2ee25eacbd5096e32025dfcc3f09762efa564c4bd159142964e985b3159d42663208d3295b3179456c509789e613a456a48b9802a22e284ac085010606aa848c64725c132c6340867f1961380e3fa8e028f8f04b43e381d6a11f33842ef8ab6979312f42638bc8a05740ac2ee85df14ed423602d937ea103337c2ef8ab4985730ac2ee85df14f130ae55885e5185541de2dc8678a0d712f45fe5063826e06b282cc20305dd412e1148598a08713b45ff503d8c8e40f2659c67d0d0232ca820c4d510553d663408f58a07b1f2c81dc76906b93cce25a8f32a06f082495d502b985217945575021999a178c557501d86fa103280bca5b202b4a443f586191e09403630793e28147012c051500989e613a46074fff8c3215725e1c4bd098e2f0a7fdc4f309d230327fbc07702cd270e10482071385328e65184ed09d23072651cca309e6304a7fac6610a9e18f27ecc209040e272a57bcad709da2bda652c6370c5a3f624a3cca5128e13bc57b4ca589d213d44a24c15994a13a42798c149fd319046f04ca5983e13b46524fe788a214727f2cc1709da327263bc6510caa31da7ecc2290b3937f63208dfc87a74b7c0fe83d29faf12fc63c4fd3a64e0bd209fc0eb027d3f3e2ee8c009f9b3f3456b84fb128d3f3627984f5127d313662684ed17f53f2e967937c9d6f176c75b93869f8311f461f4f958bc61f2a7c9d3871f234cf43e14c7588f231d27c6c4eb09ee30327c2d2b9270d3d563ab8f549edf13042474f6589d613dc60a4f5f80aa))) (q (ReplayFast.packedGroup 6 0x29a200bc0e700dd00564398057002e04a447381d3096624041da87eb25ee03441058857122a0c6c00a88bd019e03341a9889b26de221c2dd82071215082e25983b5002a0a0c2f6820a81a3005c09488e703a612cc06880cd0a2205741b993a506790dce2598901076a1faca0b8015117a133446c834189e24faa19ec01500ca018c0308283067a426c8948f63058a411219ec0630afa22fc8a890c520b60b160728705007220ea105c655096601947c4820b107a22cc2ce85470a7a22d445885db02d9082e03284cd1086233c2ce85470a7a23444668d8b02d9074e25983b50fd6505c00a81d310e222f20e9c3b50fd24a040328063041504a63c980171202019403181290242057496c892b10ee0c3c19d86b11cae225c40688d71ae604dc5ae882f02e223e2094c01712024ff496c84b3125622ec26688d709e204a419e831b0366229c0e988a71176133446b847909e2196440e84b310aa0d043588e59101a203c40994170f421db41ac82c506e612b41ddc4351f350d06453833f112d0cf623c86592785082e35f86b0802f005c9c7412989e2147c9c887b4802f249c09080d1019a1444480806500c6008400b8023025204ec0c488e727aa4b6448291c721ae00548ae80e504160a9c3f18f39241e465c108826305021ccc80c420b9c46395c46b417989e23d02094c0d1019a144402b890125b204a447588db09d205e41058885067e0c6c44e420b802a22ac03092fb1e6e20442cf87b907e204dc18d844d104e22740e8852082f30194031922123620c3c9cd833b1e6e4a1c2ba88e482530344066851102520344066851102f204dc105417980c605e4859420ba5b20344066851112020c6c8c9833d22b905e691984a7244104a609493d50cb2240409080cd00ca018c01084bd238e435c0bc818902fe444449c87090d66388c79682310b3505e632c8901097a018c86b812902420334010813702fe44440db810912721c0c9a68f1302f104a696c890110ee12f40948137103d04a643680cd004206240bf911102e2218202bc65f1202015c09484bd04164e7a094c0570a5618b448083410252464a1dcd2e528290d0602b833d91d6034406680630a22421c2539150825304a447542ffa79a4aba094c4b31c12241202bc869067a4b64480864f00ae228446b84f1024b11e425693910f3d015e295833d10d2206496c88bb099a21a496c833d0a561c5406880cd0a22015c330891307760194031909b103224ac43b881d1202018446b812906760d041a1830f02ba44a482281d3024a3e6a094ce57236e048417f816080af21a496c833d125621dc79089011142235c23c84f10cfa207432780570cc2244c1dc857d0af21ab4892880d1022505c3f087b914d20dcc172851f02521b1a450c52b067a4b6443488bb099a206606880cd0a224b6449589010e2a18b4032881924ba471c46b93a110221ee49b28e09105d21a619e8793a5b223aa38ad2d9114d148e27987ca867b240429580d1019a239c28888a10c9e4b7c3fa876d00ca018c0308869067a0d6c1ac82c3237a0bfc8db8f830fc642fa19ec64f25be1fcc3dc93650a461fa43ce88fd08fa377c25781b712721e4c381833d0e2921a632792df0a4619843f492811c460d0c1a0879311de3d744784793a5be1fcc3dc87e90f3a1fac3d484e908fa377c5c2851d095e01f4219908c8a471fd43b687f30f72074c29180ef06b915be0808481095d14ae873852b257226ec3278661063636fc19d8cb31c46190447688d9122a226c23c886905c61e4c3cc861d0f3a1fcc947856f0cc926ee06880cd0a2218b405f806300c2008400b8f23078a13341c890d71f2e3824052817f2032444401b80dd13753c8e7918e23067636fa9cfc66111c9439e95c8901097a239a704c5051c113e2627893929b7f01940318dbe91c705c417648bf80c23e242be8f9c86e7042c080849084170054455820b072222fc00a88ab072a0dcc4714b5d85c60cb243cc4f30bc22d72438c4cd10d32404031806111b2439c534452b81a20334288852b06364882295c90110d221e406880cd0a224ae425e852b06364e7a295c52b0cc221c29d2c5ed050514ae2be852a903311e42788065238e49749d0881910194e8632786ad0afa198448952b98cbe24821d7d2b9075d125e27c8496a73f01948d8539b80ca018c31c862b06291b3e34182e30d9d4e667ab857d1ee94e4e3f59391a82e4faa9b7c06500c6198499386390631241610588d7096a24120ccc03d03310b3e14f82cea1ff141487f53498d724e123ecc0e10fb12d8606f8b60a5c317a49704f258c8e3c9296dc65f0d6a0c7c9a4427987c209e27cdc05b26dd365e02d8f9a8fcf06cc96d457f8afe0f2c95f87e70022000c6cb4f958c863e5272cc51d1cb24b9a71ac6451c694e2e16982d101b14e1e27687dea703049ca0a537f89ee4b32755c05307491c569a68eaa8327064c38a94148dff132c37f5367899614d23d6c7ad255d4d960e884f50a3d4d6e66f85dd18593b06760937ca67b0a5414982d104c143ce27890f2a677052418a53358c5a18bc08f509781e2029a57bd09715ed15262b5854907493d662758f58a6670cd46cd4ba9975213c427b8baea64f19842cc531389e62d72982c485137d4b862a5820d0ad507e60fc8260991f035420580b28def1bdc647524b826e) (q (ReplayFast.packedGroup 6 0xde4843c4111f66381c7dc50719f5a416e0a981571dfa0f3c7db504593b600ca2c4c1531f5907661c38357036a07622c2c5890b0940d65e3876b20b1408e2528e091c8d29ee2f185e114f522c64589022a06303940ea50099c4a367470c90091aed1e1e69489650a3620d43c350298c960ff2812c1b3094e051280bc4350a360f1c22e501582023e6a7c4c07f1f11403677c8ec90afa3942804c4a708353f6e02a83aa9d9703749584cbd809e192c3268cbc9c47014c09d4cbd86fa388a125c64b0c9a0074125479b81d20f543cd4c4f88362596324864d12ca313c25a84bd15d1313e4b286491fb6313a4b2c64b0c92259462784b9197a081c51849658c96192432684b5097a259272ace550ae615d47654e559caa15c47204fdb89722c025c8cb9108b13f46951929d05253d3e0a38d9700220ef2119c233231246cc1188f7e84673f4411c82331e9d3f468b2823f1ead3f1e8ad91949f8b197c8694fc3863e0c3a7cec0f71e43012403b4bf38752086601882189223007401883a8921313e427d8bf285ab0b54484859f1e4224427c7c6030d91244616a88530b5224427b2c6551ec922fe341867f11211c8e12480890106021c042808d1fda3f0c1fb81711121175639188be89bb0fdc2ee85d509b93e261518f9a9ed317ac94c491b8c5e18e42c947ad85c61eb216ac91b019202f44928f891f1e0b5416e932c85ab214c7c480bd01920b5411f824100b2022404180790032021c014808504223da48ba917b21da45e47ed916d045a0c0417d843906f20f4406e856d211245dc1df81b705461b427c7c65f0b3e1a6c8694f69819202f400c802905aa08447b44f898b3e498a7b4c239048208fc8b14f219f121b22441cfc71105246e48d859f124a197c05e801900ee1354857491b9e4202247c4891b1f1e3da42e98f9c9ed3021c7b44f89819603243014f85831a075a7c1c4a107513d8e9ce83be9e831dec4684f2d818e1442790c0cb018e144a782c2dd051538be2f38e2e9bbb19fc2ee84fb0f9537365c38eb70f8a183c6e64dd98d122e862d78ba09a3f04dc731495389e613ec4a94c9f888e102260cd0091832327a655c29301e6029261acd35186a3b923edc6690fb530d61e58ec895bf1ef450ccf050c32156a3c3c6490c9a1e1c56f49fb81d2039c73e49c3a97a16524ccc1010285088e0ef82310445259662e820714211e6e0368d1f0dc11e1e6938aec8837106c578463f80aa32ac1d4441b9e42049c6ec869f0d2a106c49889991bba1314261820712ca30d40c1879a88373c84324841b0986325a20dc12109663c842468dd90c96106c3c38c871e4212346ec863f040e27ec2f08f85143120d641a8a128f0f1a8434f81ad0c96398c3c389c318f11e1e34f8695084e14ea20dc6a10d3e06b404584b30d2a3cb429d84270c96321c259869f0d2a14ec226864908361e6c603441b8bc2106c3c3855e8f371e6c2f08c049e5b192c3248c7919021e6c2f185e1150e398c5ff4f238c320bba790c64d18793b6632586490b9139663258047042e07ac10986a10d3a237c3e88290989f192c3268c4f1416081c5714d338bc634ca6fac29b044136462598d911bea146c7704e2388420eaa6dfc3f11b7e36f62138dc4960b038c09484151b7926a63258649160a049c4d449998c9226626eec64b1bba2bba61fc5db1f09266657986490c9a30fc09389989bbb049c4c94dd99436192464b864b0b5e321a6dfc0f501e20fc2234c69f0d2a11a429d4c358c9a264457681271869368e10391689aab193419b8d549b1704440194d3384121e6a686c63d060a16725bfc01d16fd2e86103879a937717a42b5492b836e437248ac6930d1e0a3478f473986ae0a7439c488590e208ec44249138ca2178c80b490b8cb24484973490588f2196435884b522411f1e08081b30f8d240635186a7052123f6021909691f3013471f48f1a5760df405948ef8f3a12b2473c47d262122ee22493c49163239c45888ba91db09b407092c891d71a8434f81a691cf064445d48e58c5a463a46dc07f00fa43da465c43d1195236625387e691af037403748d1836a03b437a48cf85720982466c64509f21f2a45ecb891bb23262441c8bd1f61218e4318882917f3edc814818d206922f6818818d204922ee7e8818b1f8922c60c790e28b4316844588a3c916b28d44ea8209139522ce1018205160916864598a330b4228e2459c5a90b5e332a458ccd10b4a3362455c5b119a121c601d8870914f09040384747807601b20ecc1d90e3e1d1a450c037011d227619a81a8913707c42c5822c912f159c10c4885a8920b2243bc1b520e121c611d806a90db061438644c9894e1322434c37908720efa430c03700d9215e06080d508dd2156265831b02d1210e27e84cb0a7520f6981853a90771ad429d482f81da2e82413c5470b7215aa40fc0f70e7520766e983bf10330034009895a901f0acca40929e8fc30f1c68647d78bbe17e23d0c4370a391e6e3cd860b20191e6e80a86668f27049c27c8ed88433015410c4715897a3772363c7d725cd1afe1a8824c8af30c6c126453d8c8213ec699441f80aa3fba1d6c41f075914ae25c93931c3513662be85732445133651d83738bba280a19ec19702fd082e07c8061038e13620e9c087056a0362094c43906f20ef2068cda30e090336a0a80578f36) (ReplayFast.packedGroup 6 0x44a690791291f79497692e8140a41f46dc907525da58204a2907c1c30a263ee28e3c2970042009c0e18fa705523ef48e38e7701b1471e7d382a9237b3ef48dbc4491f71465e1748ca51fe9465621e8fb08db706cc07f80031d16431436d517b83764f0402d859b13d63ea436b9341001200443bf82a7053a3e9c7d590f71dfa45ec95142cd8376016c2cd918f232a1b5c9e0934126ae4f5c0088fb1086a1f744f5856d059946562cd919380da0f2c7d8518f8376001c001803b27ae3e94385929d0ef645ee2b687dd1f6145e621b82ab2745458e02e8fa900fe1b5c3bf8d419a823eba8a8c2b327dd449611782371f4a1e047dd50e781ca01b2128c2a504a13f462b690e71f4e0abc16e82d906663f442f485c1063a3eb2873c56d0afa3ef4224929e9b2f365c1de494983860a5c14f90e31f55227e35987f68387070c7d845f78f22115a2cdc0ed1f45070e0e1915086d701b400383be858315b43028fbc83870b047da843503863e9c0d78fa301da3ee40e381c11f5e3e8474582a721cd0d2e2c48efc858344948b1915103863e9c160836b113d0b060e18fa7054e06bc06a80d30e124afc16086b30b3608c411a8fa51f56356c695827106aa3e8c7d4834b01ca01fc0f187f70bee15b494f8fbc8b37070c7d381af01a64f7c2cd894901ce3e947d48fab04e2356a8bbc0e51f45458e8b18faea2db07dc1305163838e3ee28adc0e710e1070e8ad8f9f0b12070a8add15b03854576385877b0781456e7d18fad02be3edc9818fb122223ed20e1c1c322a33e7c0e28fb883873ee40e381c31f4544a61559120a24b4c0c77e41c383863eec77e80e51f5e4d1c7de8fb1035e0aac21e8fb903823e8474590e780fa3e6a0e1c1c3289a3ef20e1cefd01ca070c44fcfa103823ee2165c27105b1070e0e18efd1f6210f4084807d035e0fd20e1cefd015e0a94155829f1f523ebc7d581c3037e3e7c7d0889f1f4a00ec11f89c4804707c47d481e91f4a00a401182a51f7a0b2c67a8fb885970a947de82991f560b2c873512197b23eba88dc1bb13d544460769025202e1e4438550f781ee0abc377c6ef1f59425e03283090c7a276c08c927b090d2e361bc83be844f0d5c0ed400b8376016c00593a3028e4f740078226801700240058b8c93cf0aec1678fa6900b0a5c1578fa703c6089c994939486930d5c3bf8719283e0b0418083491f3e3e847cd903101fe43123a5c1b321ed0b2e03f8fb100be162c7dd80db018a030406180bd100a3bf407c90e31f6a3e8c7d584350532099411e930d05961d2c3c89096900b3ec42c58fbb01b600ec1e8823f00de1b5c36f88050e923eac14c82650595201607d8fb513ce3e8c07d8fb501b64d5c9a0856d00fe3ec43ee8011100a02d41518faf06164f5c7cf480580b220143bf90f79f3e06d4876c30b1f5d3a96752806ea1cf03ec7da89e71f623e8c07b8efd036601fc02c80fb1f6a036c1e587471f721b5c9e0877f13d60a947d78d011f79438e03080f701b143767d490d784e20b5a869c3cb079e3ed42948fb6a18b06240bf50bf836a0a743bf49eb80fe0a8c9d1420b841627ac0ab8fac8417055410542259d4a08924f2c4432931082e4f38fb513ca3ebc7d8843d04160afc7de49eb82d20bf47d789e51f6a279e21a8fb093cb3e8c0a580631f6e42fc05e80c301f603e47d58efd02d20d5c180831b063e3e9c11a89ef13ce12f425f89eb2512279285fc14b00c63edc2c48efd02d20c047d38fb1016202e421883cf087210f47d98fbd0112036415c82b31f523eac0f18235043f087c859cea500e141167d683011f4d39fe4ed8e7e806b01946a18d3f10e201ac7d2803503d2411284dc1bb0da1425e0d98f9f202e423244dc29705320a6c14f8fa91f4e226c7de508d82aa3eda844cfab047603bc14f92a3059609947d4508786c63eb2105c20b1f713e56074806e9aa303bc22e4d41836a3e8a69ec3011f592f6617d8fac867301fc19c4a2b835e526c7dc43d9844a25649a9800107b11f5e0758fa28b6b08dc11782351f763e9477e82cf0f023ed2167c57d087a03bc3e78efd1f5a057c7db8fa3202e0f1c3c6939d077e16d416747d59f6e057c7d647cf81de0aa411a87cd8796232a105c439086a3ecc7da808904151eee0d88fa28bf749f451e45d78002002c6a845b7a63e3e7a2dac1af036606c47cf83f9a6323e82167c3791f66003414f80ef086a017c515841121f23ee2166d2a31f51004e14f80ef086a017c1e4908900260b3c11b8fad1f4e0bec7d18faf036a0b347358377001a0de48438a2a859b422400982cf1f5a3e8c11b8fa705f63ebc0da80ef053e0b34131843500be4e749d1807f2119004e00982371f5a3e9c17d8fa306ae3eba009d0890ae20f2414f80ef086a017c69e8d410596004c1df8779273a1f343d9878d0b6a16dc5ec85fb0fae446c22e84f31f2a1fec40687cf0bae4e8c1a192fa80270a7c0779089059615c41e4843500be003400983c10ef24e743e687b30f1a4e8c2db85fb0fae446c22e834309e61ff2009c00d053e03bc84482cb0ae20f2421a805f1a7a004c3c687d52746446c22e85fb0fae13cc32c83431299004e0098007053e03bc84482cb04c615c41e493c127ba1eec03782210b6a3bf47d3855300920fe47d28265211b09f47d45089879210d43a2874b273a1e44735911b06ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c03081c3057a4a8c7c3874b1f523e942c280d9064e46f22c2c07f1f62017c1a48fbb01b603dc07c8fab1f6a0a64132823d086a4c322bfc047167d0fe69ee874510050c9e1a48fbb064e15c47d84327864e4c0c7da42cb855a0b2a1e1c29f27450c9e3ea83c3121e3ec41a48fbb0792166c21e805f05aa3e8c80b878d0f224e741df83c106f2129c7d98fb91f3e0c9c22289490de90f0e7d885ed0692165c1a4862087770a6c21a83c90aea35443c6939d27ba340a1a4cfb11aea3eac44d85891f3e0d247da8fa30b361f54113c43503660f1c2538227001a3d3a113c3c7044d0d260248ce6864f3e8c0e181b107f10b3e7d1851b2119089e0d984a71b2d00d67d88fa7059e46f2013c1c3077652f2012cfad004a3eac157874b01ca019418082271f3e3ed40138f891d161bb47dc402781f6070c218802729790096151824700fe1d2c072806500b2002c0e182c3006a08ec7d68fa5069207a402a8fef004900d63a58fab0fae002c0e18bd91f5e0d5c1938fad06020c0c17c8f9f006a1b6c4d543279f5e3ea40428fa1064e20e21ddc0fb1f6a0b367d6822786020bec7cf82cd1f5d08967cf81bb0b6d088611380f91dfa0eec7d58fbb08863eb42bf8fa7046a0a6c3eb85850ada08947db83eb0ce217242b38fa503be08849a986d710e108967dd856d044e03e477e83bb1f56110c2bf8fa7046a0a6c3eb83c3044a01c22c2cfbb1f5a0f8418f85c68aff030c99f42279f76110c1138fb707d611cc2948fb8844f3eec1dd8fab0afe35c477e8fa30fae0f0c03886dd0e3e0f843eb8443038611cc41f91c30a2a036415f8faf036a089a2bfc44303860fd47d38235224a3bf21fac2bd0b164e321e1c3cf1f610eee7dd84431a8634fc07d82b307c211bc1928fad01f634ac1b485eb05b10c9623784ff08e5047e1e88e6a815b03ec8a84027811200967d984391f61008621881c30a2204f467e400b805e3ec400584312591002e7d1800b00423ef41e18fb90b0a0fd40128f9f238e03fc0d9814680433ee4005858507ea047c7d08fb1004a3e7c8e380ff0042009c0e180ad1f561bb47da8fa3036615fc77e90e3088a3ecc0408146815b3ec41928fa70afa3ee4005858507ea00947cf91c70b6a09541dd400b87ea0c947d38fb1004a3e7c8e380ad0bae3ef42be800b1f5e0ac415b8fab1f5216d44f38f731f6a1cc43bd8ee71d1d02b61fa83251f4e3ec40128f9f01fe02b43eb8fab05660ab40a08fbd1f521c242be889e8baf0fd40128f9f238e03fc15f82b91f5e3ea40dd8d4687eb3ee47d880251f3e070c2538fb707ea166c2c28fb501ae52621fac0251f3e09540128f9f238e03fc7cd8fb9005e02044198fb2864b3ee41fa82b51f5201fc8e382af1f561f5c0128f9f00b60aec7d781bb0efe1c6406b81c31f460d5c0dd83250a150fd62eb8fb90b0a00947cf91c701fe0fd477e8fa303661eec7de83c31f351eee08f8fa1023a3ec4017801b0042009c0168d431a7e08b494885870c433eec87b80131f550fd60128f9f0bae3ee42c291c701fe18841fa81bb224118867d883cb1f7200bc0e1808100023ecc036844508121b8428584110f22145422b45d79f7216147d880251f3e070c7da84411f4606cc2eb84a729323eda2ebc0251f3e471c07f814701023a3a2c2c021004e070c06d859b01b211047da43c3805e02047d984470af50eee6e988190785047e08f85851f7a00947cf81b700fa3ec48e380ff0042009c0e182b32562175c06c80fb07763ed22ebc5852379047e08f8faa869734047dc411f8bae1f5c08f8fa706963ec40128f9f0042009c0e18431086a03647da80f91dfa1f8c7d145d78fae3ec401780d725920d2a2c2c5d71f561f5c2c245d78bae035c7d8811f1f4e15f40128f9f03860ab47d48805094e16147dc8fb70b3652647da4005800a4c722c2c5851f61175e7d8843d004a3e7c0db807d238e03fc7cd8021004e070c94f411f805a047c2eb87d708b63eaa2ebc34b1f62008401381c3086210f47de8fb9057a0fec06c411f823e3eec2eb87d71f5635d430345d7823e3eec2c58fb11f7a161621e834b804a3e7c03e81b701fe471c7cd411f804a05ac2cf920f266a246c2c98637023d09560d98fa2822f08e42eb8958804b3ec408b80251f7a0acc7d582bd1f4e095415f8faf0fae471c7d681531dfa416c03886211f45095611a834a804b095408b80251f560abc7d3805d022a3e842c2807d238e465459385890c0f45dc77e4255822a3e8408b80251f560ac47d782ad1f520c9c1578fa703c6035c8e3802f275a09542e992c0804b411401285b51f6100968ca805d0fae161408b81151f4201f48e3941f0e921acc0128faf10063e8a012c2b71f52078c0128fb08b0b04543dd8fa08673353c7d64117822e0c8e7d782fd1f59045e19191b706464ac408a8fa11a7a3e9c08c8117004e00b46a18d3f0c0e15b42c28fb11f764ae494381b9238e00bc19c92c988724b062bd8fb2a573070c11b82391f56438c77e46078c0e0c8a958c021004e070c06d859b01b2110c7da43238042009c0e18323253f036c2cd80d925333ed42208fb8a50f09847d443239f7a34f47d383230afa3ec2191c1151f4206e469e8fa700ba471c01682611f52078c94383231f5a098c0a98efd232a0ce41188dc91f494a1e03e91c7275a465459351c7a38e) (ReplayFast.packedGroup 6 0x260098f9f1f5e06ec00280db017e003477e800b004e3e9c05b807f010200247d48fb303e2107c7d281171f6a03ec07e4117801601fc7d481f101023ecc00280bf083e3e9400480131f3e06ec06d800d1dfa0b3407ecfab27ae4c1c43840b780263e7c0dd800501b6003477e80590efe4e8c38c936d016e004c7cf81bb000a003477e800b03863ed407d8fa31f5624e41ab8fa1218a40c205bc00d000a113416680fc80c707a473f402780263e7c7d781bb000a036c0068efd00b24f7c79c8239046a3e947dd8fab01f63ed4011877f1f361b5c0019192804701fc2978fa8802741140098fb1000a0034011806301f9008e0098fab0536003477e82351f62082c00280db20e21b32009c323000a3ec410580c5018634f47d380130afa0b02009c00501b6003477e82a71e723e947d181b501f63ed41e58059022e3eec29783271f5100167d88013016e082c002401380263e9c0138fb500c6003477e8023046a0a6c0e987d70d9a0f3c5158fb683a7004c7d380271f6a018c011829b001a3bf411a87d707b1018e2be857504423ef2002c0271f6a008c0098fa70536003477e82350fae3e7c002856d00c63ef411083bb004300847dc4063801a3bf401180131f4e009c7da829b046a1f5c46583c5079e3edc7dc80358a524a9a002c02300263e9c14d800d1dfa08d43eb8059006a3ef42be843d121e00144ad4035804e3ed401180131f4e0a6c0068efd046a1f5c110857507a2201c7d988291f5242cc7b940278046004c7d3829b001a3bf411a87d703861f3c01a83cb086a3ef4366856d004e3ea404382b901b2018c7cf81e3102a074a0f1c1bb06963eba0e9c0591c1d009e0098fa703c6003477e83cb0046004c7d3829b046a1f5c10f402580660e2410b4013801a3bf400982b51f520aec7d780251f45004e03280230fae003477e80590386350c69f80131f6a4dd47d980811f62009c21c8379048208ec7dd82211f4a3eb47de8f8705f60c0417c8303053e15b42c38faf1f3e18f40dd93a3273a0efc1e283cf1f723edc86986712671009e0098fb500ca070c7dc844103a603647d482d50442009a009c0650046070c1128fbb05aa03647d8801323790896011800d1dfa070c7d882250ada162c7de829f1f5a0bec1808faf1f3e06ec7dc816f1f66111488342259f62008c161800d1dfa070c7c38fa5007608ec11186df0e9242248de938c8047008c7d540279f7a174c425402380463eec1fc802704aa0f842378325084a089212ac58900463eec01383f904aa3ecc1f0882484ab003477e91770102008c01382211f7a0aa47d8843d001a3bf402c833905ba0b5c15682631a823ea4a0f85d303c61cf2013c3f91f62009c0e18fb505963ecc1fa8fa9010e1c04a5e8fa70b0a018c7cf800d1dfa09540b782a706910fd67d88027001a3bf47da82cb1f664d443bc86b307ea1fdc7d343f59f62009c0068efd1f6a0b2c7d993510ee61d3c1fc80231f76070c1fa94bd1f7a021415285d308063e840b781751121162639d8fa685973ec47da8435001a3bf42cd83f900b2070c04494bd1f4e0b2c2c28fa905ba053c1588fbd1f5e35044f593dd0ffd16160e193c90e010b2e1fc81c3011252f47d38fb1004e0b2c7de85851b123ea22c2c435001a3bf42cd80591f5a0d8c7d78d41064f27ac9ee87f6859710d40068efd0796166c013805905520c9c1188fa51f5a0d8c7d18faf036a0b2c7d4916313d64e741b543f981ae1bba1a4d0871f5d0c9e0068efd0b361f32166c00d059a3bf2112cd431a7e0da47d6422387963e52013c0231f763ec47e88fb88047003477e82d50046088c7d380271f6215c48de4223804615d47d840cf844600ec75240239f5a008c11280cf173d08960068efd00ca3e9c11c806322ee3ebc153822480470b540068efd0016350c69f8327047208fc7d38fa51f5a07a41818022864f0c9c2cf83490b2e0d2419382d50b3e070ca5e8fb112364a6416a800b1a8634fc2cd85851f4a07a43308e7e86930b540068efd07f23e9c013929d1f4a0d242c28fb083e707cc1164585801a3bf401d8db51f6611147dc43f9864e3ef40068efd0552181c7d8843d07770f443664349801a181a193c2d50b6d003600683270bae3eaa193c00d064e3ef41a48fbb05aa01840e183f9057a1622167c3791ec500362c283271f7a0d247dd82d500c2002c6a18d3f01ee3eac1dd8fa70b22003411e8fa51f5a07a4011c2f91cfd00361dd8fa706923eec07b8fab01f23ed47d883c9086a3e8c0068f9f059e35443c78749100643b2006c3bb1f4e0d247dd80f71f5603e47da8fb1079210d406d85850ada017c7d18061001606cc2da8d510f1a1e3c3c4939d0e920efc401800d06f23ebc3bf8fb30092008c7f745b5818a070c28a85111f710eee7d883491f7603e47da83c9086a03dc7d580db018a030c2c2856d05aa3e8c95c829b0c420eea2c2cfb106923eec16a8fa30b0a3e9c2ba85b50186031406d80f701f24ae47d58fb507760a6c21a83c90c430b3c900881c8b6b0d247dd8585064e3ef416a806103860fe42da8faa87f33e9c1938fbd06923eec16a806103860fe406c8443006a3ed21fcc3491f7608dc7d88575064e3ef47d182b9057e3ea47d783f91ee5175e1938fbd06923eec16a80610b6f070c2dac2b30b1346dc06c4585864e3ef41a48fbb05aa)) (q (ReplayFast.packedGroup 6 0x25492f910b0a3620bc3ea8189201e03c405280b98726085a04ac0ff03664f5c385877b01da043c175804703d210d404a856d0782129c7778112812b4a8c46d87ce80f301840f4841f1bc237441f39303078a011c012808501923e1c2b6807924b6499c21c8b2080f3025403c808502b237846e883e701da0424911409581923e1c2b68083010a37846e883e726060f1405c8b2124b60254131882c964302bc3bb92bf204a24e488940af87822e34253926a812b02bc8079253221610540c68b21012904260d98435044e3e6c08491129ba7374c901411382262ee410b4de1829a056485a4dd3a416089c9084dd182b2451a6e0c6c907f936f602382169b57129c92e4da3a0aa41a4832905d20920a7411343fd808e0ff26cccd2b01ae3502032c0650165365e02682169b1749f46628c97096a31aa43bccc719ca2c543f18c6c836f21dc0db81b30376439243bc877036206e483f487790ee41ba6c4ce67198135ae4f3897b09ea306a6a8c5bb0d91230604388c081ab030406a8472949f01840228d8a93af3d1c4eb8205040e293a26cd23b09b246ca6a7d3f90345351e99881a29a8701fc14c93a29a8303ec23945b58b6a339269fc1c1088a3c9c4df4d3d888e102a68bc3930b8d34160f08584987f190c61f48ff8c8223fa681c33f058133f62dd93ec99df31942ee8bf699cf08f43ad4ca781060a2a15fc2bf06a530862ee8ada97df2d942ee8b3297b34b849b94b9f82e24424a0a42c182e213bc1604b83a596388a5b4c0dd19dd2cb69a28d9923992afe19f917125f928ae59684f5129d279e27984fb134927960e892ae8acb18e42b2483385c6081c41949c789f2049c78449c585d64dca3d6cb13136a26745d18ce516d631ac09387ac93572d04153c957024e2afa151c2a70546466a4ceccc51b5626d21dcc3b9268907d60fe81f48c77062c957462f8c5e189c31a863b22d9258631c862f0c6a18ec0fb8abd119e16524add26924e640647cb8959882a3b2a09cc47d095904c6098813900651f560d887d48e9712dc3a54949838e2792113c0ed044d246e0769016921f13c47b746ad8cb21ab2473c4ed11cd23b62d78da2914f039c45348d7846a3b8a3ddc3d70f75232e07d859a8c431ae431048a18d72393a105c31f0415227e07d8d1684374d2c10d489b81064c02430c0dd10c111a601b88d6887f134423443ad887e0eb2438c31b0d7d1bde33186f6909726fc0878693030a1a444e38085005e4aec0d682b128c1211e07a8dbc84f307ac13c48418c8a2fba41fc645268520e6199933c9067176c65348298c8e3782412c437222d20763228f3a9033176c7c945818caa160240ac69325f1201e280924a900b039c68246f78ca21bda0c1c4ff03051ffe27590a88fef0ba47fa47e389f23d0a3ebc05125d91f5606f8f848f9f08b414b8f9a8f9b099c45047bb807608fc7ca4365837e3a421b0c36106ca1aa215cc2b91bc918b631688408f67133c87e478f83d6233a3bcc5bd26d117fe18f85fe8e9713c46104745866a05da39ec547276a52b42c941fb845207ea39dc659067e1d6c9e692e681fb1ae428083351cbe03f239cc13702d11cc67ff86648e13132c70446f589de05c487a46ef8a0214ea376c47b261e137c36dc12122091b363208dc08d67192c9f945f98f6617e2310c4fd26cd181e27b852a8bff16f482045d78b72498a24bc127092d16de29d930302c516d666c85ef19bd166e22184728b2f08bc47645919706049c4b0458984060814581458580fe4f9a2c1c0531f0515fe7a28e5c8acb0c4c18a82bb03e5156e2b285c28a5f191470f443b91fa0582201c64128710fe628d903a87eb081c1dd43d9a1fe133c42343c3896a37421ddc6470fca1a2c3e087571e4615621a5d3171c35009e0138594869312f41da433d867e1ac219cd30503450cb61f383a2864f13cc7f3432587d611aa191c1b303ad0b36263844f1f950b2e32d928f0b050b0697d880d1ae61ea488f832c856b022c1338fea854300b40188e031c5e0ea2138c2710afd095611d8d6a844b035477842218352012c0d3421f8fbe18442ab40a580960292002c005043e16b42d38cca843f44dc66841e3840e078c17a420b89aa197c33c41f1866e069a0f1d3250ab5002e0058ffd1fc209947f841d38d2e1a941b641c39822178465441178c5a18ec18940fd8d720cd41b740bf8bd611ba032c8bb2541018e0328062816f0de421d40b5825e398a035c5eb2321009e31c862b0621008e210901c8043043c19e401381d60f0a006c1910e71002e00591cf04d24602005c26d04ce45ca004c69922dd00162ff8b6917d1000e004800b1f4e448400280fb1f6a002c7d3802100263e7c0068efd000602e405a80db231e01ac36b917b1339002e7d680131f3e003477e800501b6008c7d2803b0042002c0e189c5137e3e82011c003054e3ebc14d8fab06c60a8486e40218006003477e80211f4e0a6c15382a104623eac7d78fa91f4a3eb41b190d6804344a400140099f56000c14e8faf0536008a001c0031f62004c7cf800d086a00847da40038012000c011cbd91f4d000e00180131f3e001406d800d1dfa3e8c0d9931e8007004c7cf800501b6031406180bd001a3bf402c8235257208c47d58fbb1f4a03ec7da8fa30366008c3bf86d7004e000c7cd4027800a036c00691931df9) (q (ReplayFast.packedGroup 6 0x163c8148303083f107c348881503090c0e030804703d20fa403c82d5059e0ff41c48393193e47149b986610ada02e403a83e726060f14368831302ca33d408988090dca20b4469841508b21e349ce936d171a0c0c6d848d39be636cc76a91111d7920b66a28d491ad244446af46d183d20fa41fe86d1008e0b3c108822b0ad2056413088d30521042608493d68ee712e45c046d1a606011c0f4806107ce0fa403c82d50cc20b3c1fe838904220ccc105869b0d4e0cdc2c790290d26293c29d83950726107c65982870bf119ce25c84c3142517e64c18d8b0f5a175489d8fe9076326c42ee897a815f02e498180af203d0c0e49c8dd4859f07a4364821684e301fc04091de849f10d421b843324a905160a2916122ae452489c914f210a10dc0408b8d01de017c84d4145828a10dc12790cb217a430c0408b8d00be3d02127c43701da016c0d9824f23fe49448ec92850ba617e2127c1b300b603b412791fb2486475c1678d42849f016c1278b2123bd093e0d9805b01da01fc4f588d1273a1e445c6845d24d21454288414581da493c86d91e524c249b40da805b00fe10d43688b8c81730fa403c82d503d2011c03080b88287144c29c40b9842e05249b940af83d20fa40908025028602bc9818047017241d485390bb036e420c0a2810303160d5c07588fd04f6075484f871b269a3442057d303061602ba0a1c3e900f20b5498183c503d2011c03080f7253a093c1d8856d042e1b24131838907264dcc64f8149219243047df8439171a1dcc9dd8b61210502c604a804703d2009405c83e726060f1408082170d920e2464f81b722b245346d59154812b011c0f48025017201d42b683e726060f140db821d0ce6068c7e48095105a09c405881d50606050c3f38931200e47e438182c721e109c608083c503d2093c10b826307121b246d38c9f201636ac8084095a60600947e48047028a41d48608fbf217609c4081805f01be025484f8acd08724322339c04726060f9c0128075043a07a405c88fd0a620a1c0d386990a0214143398d8a816302c407591fd094e457446c41438202011c98183e7004a01d410e81b70ada0f141ab830323fa050c46d925d240908760db924721a2443c0c5821d20260ec4904835701d60754416c71d26da1c1210ec18b03d2037c01e821d165e023c1ab8263049e4822181c82d094e0d5c8fe414583d241d48538fbf210606c410e8357217602be17d90b0804b0f149818079015e009480f905707ce418425381451b1a011c81481e900c2085c2b1841e828b07a495991c120a6419c0dd8571023710f48ae8144815f07a4030807905aa011c10b9373023604742b180af004a0f9c9819029060520b685d84a724790c0e6fb8165060618f2057c82d004a01e416a83e7008e0184057833b125740a40f4821702ca158c1c989c526e60c0c08e863d0f9f407405940af804a4c0c05786cb04c642ec8fc8da70502401a057c02507ce4c0c1e280af11b61b2c85d923d248e490408081b31b5502be98180af24921b2e17d8dae815f4c0c161807905aa0f9c0f48061053e0ff4364937325464acc07f80ae8287429c90491fd241a23642538142828f2e5c8958ba2815f42ec8fc923d2492475492381b301d610f403f84a7028d009603c82d503d2011c030802480f34c0c05780790d964352012c11500491b2e981815324610ec6140824e843b062c01e86cb076101e602381e9042e2af461d8079019651d203cc389187607a48e0858f00f2266405787cf008e40a40309373043a0c2c08c80b3252108768e0858f0ada10d402f83c51b72433c85690a1083e02045c680ef053241e49ce93a3035e08744954c3b933202bc1f3804703d201846e092a3045a032410b820b072a4dcc0a490d9219e437c85085d31876337a590c0811e822e324ccc8db133110261be840893330df40f480471b8208b406b821708130e4c20448db9a7a0e4c1fe407980f24a746e088d3808e07a410b8389055e1b0418d8daf02924af430147cfa18e054c91146f3886e11720a1c43d22b902be03c83e726060f1402381e9015e419493a925b094e266410b870b07120e4c3bd812924ce34f436488d3045902be1f383c503d2011c03080af08b64a8c11692b32382032406b821707120e4c9b9840901fe050c932920323b648fc21b80ef03763e220a1c6f302864f5c25381bb24991bce21a805b0e164db43bd87cf094e04a48f092070de649123e7c05b2422478c92686f381de446a057c0af07ce0f142b686f3086a1f3c385877b0782129c8af47cf9b82163c03c83e7008e40a40f480611272085c3e78999094e3bbc20f91128f9f365420f902c8de702bc8a9441f871202149b9811d252102be55e80ae8213129c8ae40af87ce04f403c841f015e1bcc0b240af878a4c0c1f38109083e3e1c2b680ed036604f403c804702ca0bec6d181010e0a1c2c3bd8095015e476c91f925308663e22057c435015d107e98183e7021203b40d98079008e0a5c15e82bb055e374c6d18095083e0404935925f23c6493421c8f88883f03b40d9805b0a36089c8ed923f24ca01fc1ab8437265e34ea084d303078a496c1f39275094e01e483288d90e161dec0949267008e02560f482170726407203cd30300f20564918407980f2043c07f8dd11bc206cc1f383c503d2011c9eb936d0e3a) (ReplayFast.packedGroup 6 0x86a17ec16305fa05a26a3c64d117224e2681d3911019125e24b89d0971b281c25e8a0a93e702cc1cec2fb0d550e2e281839d094a0e2c098439d873a22e24f8c28d1b2e0a424c0c9f3097227c22d7c5b30b5d21e600d809d1a8d16be2d68a36872f37742c789808583071c06c41478cc6168416088790b5e198c0a28a1b028e1ae42d781831406289c2f0847d13be1a0c6a489350c821bd20a3c6630582051c0a288790b5e286c1cb8935144e28fc68189de872f16bc32082d50b3e2e345078709072218dc2428483144e280c1cb86810bc213b401987cb0e0620342f693bd147d2e362d784b9171a2e7e2758a26971b4e4c1da48798cc6051416085af145e286c16084bd0caa4b7c3f594170b5e2e345078391144e280c3408878971b12f41a043b988fa13bc5cf42c19aaa2e3418d8b5f190e0ee44d3866319a6051435c8183184632a423e867d0c821bd416085e506762a8c199836e9aab0ee44d38cd3172e32a46818b5e91a7234c29d410989de0422013c66105620acc0134b2d85d64cea3b5c8870ed61d6a1dccb8d0cc605146a48a3319a62e5c5c6850116062d7c19f83b9165a46e4090816b03e22a8a673cce70695352618d84d101f92e365c68cba9a8b08a49934b8d960628cc5c68c870caa12f41a48b5f0fd60b8c78992f7024241645518b5f0d06398c611872726251abe19f86ae857f513415f4d4386a203625d2c4bd05052e3665d89a716be321c5d28ca892c72e344b189669a7b2ec427d89689a772f8c2a0816d13ed11ee275847b222a5052697c4ff0a75344619b8cf58142141c0d44c9f899630ea63ac6b906e903f699080fd114130ee2808d9b034e237c9fc816297b30a440f68d96975b07dc12f4ba582e2377a5c6c4ef09f62eb24b1c4ed12c52c8628281ac959b35fc1b74ab7a146422c11d8f2a950f26fc44e4a7f8242398a53ec91906291ece19b87b2900f18dc2ce45f98a0a201c3848137099614ec29a804f084e143c2fc43038caa100a054c0f30151005600a8302918300544604131802a04c2532c01517b1271600a89c486cb00541b240fd802a03f2150c015054114b600a852c949f00549ba4999802a39fa056c015015924e600a92909257005470b4927802a4e2a490c0151fdd04ce00a813288c300542304919802a4712486c0151c5d241e00a93728e0300543804901802a3a4246dc0151b8d236600a8cf48be300542f840d9802a0362469c015251100ce00a80329173005493d48ab8bb62f8a439c1270199213e42b9384905b0d6412382c326ed20762f58e289013134c41d47d78bc6176c53247b38bd6028414942df85be1faa3d6c33306e91c462e3856a8e171a045e64703845244c2376c0fb29791b9623c852e8da31ae419a83748d9708bc687462f89e21bb2301c5e91aa917e60d389e9034500562fc8015109e243449385a91b9617bc48c4015802a0c7c49045f9917219842fc85bb276d17e600a831f109e21cc6978907174224822c7c681270d14c619b80a10bd60a521d7c3370bd2461217bc5e10a7e0eba00ac8b905ee134400a445b84763d82218c2b70c5d107e40e82f10c2a186c76343fd8cbe1eca181c64d022212743eb42cf8a9607a42b5427194fa2a1c25c8a7e831f09c40c7818d206509c6001818b1fa9093e2e991ec843b051474f41b7836e40040778ff2836f038407191ee828b051489a8bdd0b6628ca0a2cbe9115628f20a1c2651fb90096023802500ee050c06294748287011c012807703d2030c7c38e83059d046e253811a821305c475840bb897231b205ccab7058e2e92058cccd190e32a44738c22815f0b1c55a40958da2262203cc50103e101863478abd052100960f4806107d201e416a802504164c0c8e0845b0b424dcc02392b3045a035c9518395072615a4204829701a602e403a83e7012a02bc05880bb0286362a05dd159043a4182058c1590286362c91640af87d2082c98183e7078a02bc0ac812f049a050c3d68d8b028a46342d489ec815f4c0c1f380ff07d2082c1e280471b5e0844659831b015e14c414889010d3614ec2fc40af84c6093c0db818903e214042858d8b015e09c40a2805f0ae2484c927916101de0d5c9b14095821e24aa012c0b907d201e416a83e7078a07a4023806104160b3c1fe838907260e549b98c9f042202c4140827b0a6204bc01280950d9624aa04ac12f031203fc02382cf045615b404a81f10a0206dc9f88603086202bc02f80bb0e221c74181841f021244bc8a48d1121d5107e83e907b01de350a05dd39d26da21a49eb90cc815f06dc05783030e3a1c649b693d72172427483980bb1a210c0e07681d5105e31d2057cd8b229d00960f4806107d201e416a83fd26e60e4c0588531025e0f9c05c8025012b0bec0b2402583d201841f4807905aa0ff49b9804707120e4c0588531025e02e401280af03124c0c33082cf042209ec07f8c9f0ada0f140db93d70e061c2c9a6877b060621a48a6809520ad0c0e88692411a224772058c1e900c20fa403c82d507fa4dcc07f8047059e0e241c98c9f0b1e19842b680b907ce4c0c1e29029060620240ac82fb083e02bc0db80b10dca4182404c30303d20fa403c82d507fa011c16783890b1e198405c83e7260640a474a8a4f02c91b9682b905f08720422368c72509f62fda181c04703d201841f482cf07fa)))) (q (q (ReplayFast.packedGroup 6 0x2b6484c4ccf80a60eaa65cc46f05b530ce31e89db093a3aaa4bfc97f09de30ca04cc099069931ee27484f513352cc633f8527097232524cfcb31133e13b44bc4b3189de13ec60749558d0619fc4ad8d6f12aa02345984c518a024ccc087889c98831a8c347863d02224a2a61cc1370a0a07c2613c6970d360a32295c4eb0a552fb609b86b90dde27ce98188548deb11f437a498589a226124bac97509f627ca4c2c6b90a75060e35c818292ef13bc5f6497389d225ca484c985121225da4c3cc27130e13dc4bc4c2789f213ec5fa4c2189f6269a606ca2f097a286a4c0cf0d1301301662d84b9190d2fee57f84c315cd281e5038c0497e3247c4344be182d204340b34ae39882130c7a64ad79e7a32e2568cf8d17e213b46224aa195423c524c2c909130926365688ae309ee2b5a4becbe1131a13dc4be4be189f213ec5fd4b8b8bbe333a496cb8b09f224b25edc4f9024e3d225e0c6631769298e25e8bc48faf1f5c53185df17b52ea65d4897b09da26825d4c4fb09de3042530d2571ef20f4490e4a5587ee09240468fec92eb266c276897493e713bc60649c586be2bea4adc6830cfe295236ac3370d65181e9518a608b6726ac17a40958e4a02522d4c119062515a66108b0c80a3013402881ac88bf33542ee8c2687a70e3c6c642f989e61b5435642cf8a021ae4969425b879204920a3c5e92585044e0a3811304b60e5417c425b828e044c12d82cf0ad2256a167c2d50b3e0e3c1d082cf026322e4098411384b6044c2d483d318c2336c2d48b0905f2323425c83b50f261fd44d6876d1a922e646738b6287a7051c1e985e7022615a40a386610b66096c2cf8a13177a2f145f5860717650f4e0a381130b660f4c5678ae7162a2bc41c9860715b50f4e0a3913b04b619041e9839309a227144f98c3d17ee319422f8c4893e7051c2cf93ed072607f425c8c05193213dc33e89f3140f177464849f3a56e2d224e2c2d5028e167c2a393ed00aa0e243308c570726192c32092df0ece508449c8477138a2fdc677858f1891271696f87eb282e26061af848f0a5713dc60843d38226051c2cf854727da44ec2d98bbd178a2fac5d484b90a561e4c1e984f712d604847318bb287a70f4c2b5411382260be40a3839314760dcc5c689f28e7b0ba44e24113940e051c2b482d51302051c1c48a0700aa24642cf825b17824b8453284d10cc2315c02a91a102261a34348873c9783281c0a38ba98b3e30e24c0ca0713020d2e0fe834a940f051c2cf866104b6281c509c4d114252e3650784b914352e2e4fc84fb125d24b627b892c93e727cc4e94a13a7da1a8c34b873d8e7a14d2503ca07130326042628a0e940f051c2cf93ed0bce176485289f3940628fc50784f71e69096e12d814705f20e5412d89f31716051c12d82f90726281c4f98a3b0cfe0dcc5094b8b8b52336c630852b19190d2e4e98a3f0696277a554c0c31b89298611682af0519284e6b28a1293e727cc2d48c6109e232fa4f9ca2f09e2283a364cb8b1391169e06180d708e10be617c89f70b522f8217cc5b30b4e28e212dc14705f20e540a382f924fa0b541cc83890726151c330864b0b3e1b241f38c57276a15ac4dd822904562aa42ec868f04b623f449c8fdf15b232cc23b8385150519ce3398b8c8d93051c364859f0cc24ed2364c14705f20e4c2a3864b07320b541c485090b3e1b2420785ed127211dc4f989bb03fa0a0c56c8cb314c220a41c28ae694c333842ee8c2e93e7051c17c8399045208440a382f90a8e167c1c98ad90ad617646598703a2763fa217cc1470a8e198416a859f0e064b844dd82f9071e0e6c2cc8d8d004a10344f942f98cc6135c5da8703028e167c2a389bb041e4b84330864b05aa29841c693b5004a1d9c6a6909705f2059a530c66309ae2ed40a3859f0a8e1c0c4dd820f25c2198432582d50b3200cc0128767022246824adc5470cc20b542cf856b0d1e0e841c7904b1a8d1c0e38181470ad23142381c14718a2179c2ec87030cc6167c63d80d7018a0b64790929312b600c41c7825b176a135c65982db1fbe29845d48bc092b7051c62885e70b3e31ec06292931e42035c16c868f0e06151c330866305aa1664114827d1b1a2ed426b8fdf1b2e111c22482db12b5365e0a3859f0d9136362a383a11a8d31ee0a3859f0a8e19842cc822b1f1d0b3e33082cf276931460a3859f27da30e62a380550cc230e41084703828e198c2cf8c510e064c0c63d859f0a8e26ec10792e118a2192c16a80d508d63504239842707360e3401980c30cc236341a992bb0222135c8d04d8d8292030c739831b03ca04440b047038b3e051c628870318f70e4c2388e770d91314622186c88e07167c23585e727da151c02a82110e0639dc2cd413182621bfa61cc2cf0b312f061c28f591781284e7f4860d0ca60e146314a0b85aa241a503ca13140e12f45054a13898612e463d85a91425282e62885a91415281e61c85a9140d2cf60a4892a96732ce425e8b3c98af00949da4c4198ae12f46204a9d953a130c52446398c7218ac6c64a17a1e6285a6c6c31506260b3c9594c37986e13ac6374d7f867e3ca24bbc4f712ed14be093852e921711e44858e57024204f40b04d698036029a6afc33520c5045e08b81f284430884053889c97a305940b380451e352f0e5e18bd09aab013c0d6421b9e32) (q (ReplayFast.packedGroup 6 0x15e612782e90af2141419a813726be06b447e86bf8a8e192c80e8f1f07a6136c0fd4579849e0ba42a3864b06360cd433086bf049a0dd434686990af24a4c0278e77074a0dfc6864579a5962a1a174c24f0a8e0ba42f48333051a0a5424bcdc5157a198473b859c85d3044c65982e920562bb2174c9e72056044c6598c2517060c6c35c887104be15e435382e91e424c0c0628e7e85d305841858113092d07ee17481fa89b7198413e84db100e2eb2127c31b1526198c12785c718a21a5c31c833527f2222a628ca93153f0cd49a74a938cc62a4c47dc5e9066623ec1464a93849e279c521c6f72056044c6598e2893cf21c4310949f1085278e325856b0c621aa22a4c5c7009e1522127c31b0cc6093c26b81131b8d23ee2e392e111f518e631c856a8f5b14046288a86849f093c1cbc33504bd093e35c824f06361eb2127c24f0d4a097e18d8c74849f044c331901d19660e5c701825f26e2171c2a4800b00920c6c2bc92b3093e27341278ab2872f19449be87eb282e0e5a3fec9e715910da66b587fc86c312fc641431186c20da4188498d931a080c8b4492d970605a224bcf6b125a19ac4f187eb282e125a291cb1114862bfc2918ada942716ec5094a71934613342014a6f94e213cc2748a6e938b1faca0b89c494ef290c57d858f15b5256e4ad902b0c822a7c9858a7694e32a4c2c78a708a9717a42a5892b013a20e26c2c5dd19c127164e28ae69973049c5f0d3091b0a19925d5c3e907ca05a45f08e2295db35ac84c4a63898e298a565cd631085278e36690990d06278a564cad5097e258a4b3c967097e263a554d4210fd619042c78ddd179612fc63849bd937a131c56449f99756179455447db8fb62da24decaed097e2b2a24bc689137a4fac24b8930937b26f42f289f895532a7c2638a66952f0f9426b4a4998c230f41db8bbc91f720e455482608d5f1abc5c04397872e23ec524835f14de177454b4a2b898a0d7a4a9c9531455317662e8a568b6f14d40e285b698f708e48d140af815e28f2398c6550e61285e50b8a3a93ff032c05e80771972208a064c087010602f40648f049397169c6954937926e281404689ca815f02bc5d149a3934627fa62ec5e51665303e6078a3298373c4462e4c0f8bc2280a504d27d1fd127f64e485e51405268e27484f313f924be49784ef09f2282248ec8b90dfd1c4637f83950c6e1c4247dca490bca177c1af8c0e918731ec4d1489999be176c6684831936a13d46624723923a20c444c885d11861c8c47d498b950a2fe4046898a8e4b32ec2f08c1a872f19046fe8665130e1c943f59421072d088e01d82229367276c4d948e1897e131c4704c259306426253dca7b184931a664a84b918d12d1e77a8df2817702ec64c46af98da39943578b4095c32b8427c84eb13412ce659c84b909862d1a752cb3309ee2d02510d0ab1441309661285e5154d39ce7398ab49d2312dc4c54e8f89d613e44c74e6598da39946324e899d123342745c7e5070a1f049bd4e7b8cfa39ea744c5e1185932ae655828c9d071ad433b4e7f8a2614da739c5e319a1093e127936a9ccf079c6a04e299ad637f26f2c1b103661c349fc8728992714ec29a8c6781f628b6220846e942f176c519402f805e0ea2454c8a91ead28367148be2916f13f496148af8a1248ca2b8c5710ae615d49124571a35215c48da48a9a3520f2c8d6445b88b63dc47a9823522fd116e8d1845b22d521f602983a890b328b450b8a0c904722dc454887d10b2208c39188ae97e7159c5f94be5a2ca3f8c134919a849f093c11a8de4849f472c12791f697772eec6498c67096e2f9272fd3eb1519393e22085349ac703ec6b14e3fa4f2479c2e9926e94c329847bf92310796488a717c5b926d138a67448bea9817114461646178c8a1f943e085570c2e0e12570cc4909de2622295c52b22592b565fe84ef12dd25de9498e3f12e30fec299496d93ce1a245d589711b6613bc6054397872e25dc4b6493f927e13ec56a494f929e13ec2768950929f2cac277894e928b195463b84ef09da25ba4a0cae1128a13ac4a04ae189f213bc570492f926613ac4974dd3826e374a70fc655208631da31dd1cd0c76505210fc6670fd650843de821e9c2f021c04192e89c1f237c14a4df78c2e125262fc08701060a4a1cbc5dd072d2ffe62f84b91915268e64e84ef13452ebe50384bf17652eae5d584c7097e2ffa5d5cbab097a2eba6f9cc3d097e2ef26f2cf771f02174c7b3453d8bba14f26f0c8df1aea0a5249fc93f09da25126efc3f70831375634d85f89ba7140419b81ad013a398c9c487089ba30b1c5464dc78b8e48d26e0c3eb0b9136e61498759052936ce27a909894bb177c52e49739f9a1f2a4b8c97312e12fb62658bec9b63191c6ee4027855e009a367c6470d9d1ce626587388de703bc37941398cb204e24b0c62712c11f3606e87cc854300a415047e181da1f82486c38d12191bbe35c86ee90871ae442148098a022022030c69300c120563488814808b1a4c3488043008a06b22cbc29b0b2d087e321821e9b57016498e46c78cfa1b1a12ac03b04a90ad616182b4854300741504da381d642fa067c231019d076607581d89b2f4c1481144dd89da1372442c0e711091f8621a87e09b1b1a0c95b4ad589de2b526b7c5e70ad5353660c8b8719cf3fec7f24cd59966) (ReplayFast.packedGroup 6 0x13c4458cab051a025c16e814f0456167205dc66b0fd6505c099868919de4fac0fc40a981760e5404a86630176044c320902b0152125c06381f104c20d844de87ef169a296c7839421049229ba0f8c4b303e204dc2fc869b187507c6564894506d2199a063c6410fbe100c36692d70c1e195450f8a9120b22bd2054c1130012151c05d902b19664264273866b0fd64bdca10864b07420e3c05484cb018e1a3441e8766818f132c26d81fb1a8e02f406380cb08de144c29940bb8012152c0f8902b0cc2044c509849b183e194405d449b8d9a2b8a138ce77100d07c60898548801300241ca849a8153190484c8b4d15ee29bc93b89a28013198c04a80a9001207c435d82710a0a17a419b85c713c509c600481130dee199c3f58641196640ac13887ca83e300240898ad9178219ac3f59417196607c2004c0a90cc6126c1ca81370e12132c1d0800912ee17a438840098a020ce400488570a75126e2b58095049e044c37b86670fd24a04659849b080507c60f890988ad7044c04a86af0cd61faca0b89808acb04d46aa454b82262d1c2a4ccb3205614ac84c452f966613b45aa45239c9e14ea24dcea5189a4bec9a287731179125e33e867f17cd117e340867f1e5e310a1b4c64128422aa42c78966815302a41ca836886db2ea4201436981520da424b81130dee0db422f867f1592100a1b6c6f70cce1fc43e487eb0c82126c33f8ddd08060db48a0449b97ce1b3469e84fb097e265224bc395087710ec5d7445f980612fc5d8443b8bba281c25f8be2872f17745f1832719810da6054839506d230bc1cb8ba91ac90e5e1b4845f1852150c2f78a070b022eca1b4c1130cd61fac320836919c237744db43698dee044c33587e90f3a1fc43e483691aca13ec1b6c9b112c6265c6fd89ac86d3117c2ee8be3140e0edc09c8cae86c331f45e143118cfa19fc64a41f9862217745698cb912dd02a608986f70cce1fac3f4928103f20d8467780a9130e24247ae897c86c307e437b81130cce1fac25c824f015213dc27c896e86232c3465c899484bf164456340a98c821f2c3668b30812b02a404a833504be151c2dd839919fa19844dd86a3062226e40fd8361010a020c44e43618712192c48c8c41120d0c4634b874484bf02a41ca825e84e3508497b86411346256c29192771699097e04a80a91a9249f437b81130cca1faca0b8113012a02a46a48ad919661bdc6fe81f199de4fac50340bb996640ac5718b3904e219cc4c68a08812b025405480bb072a260c67e85d91966151c2dd89bb0e06044c12f40bb81520e5437b80951306044c05d898303e10b4631b86310ac9097e4c18ae3153a1b320e9c3e90ad50256054839503a6044c04a80bb849e1b3405d424f99de12e450341d381520e540e985e9015233f40fcc113196607e4329845f05d107e604a81f1996637f467785690936049c1d841d38152044c659902b012a36ec6fe860d0c9e194c5098c63161614bc4d7413399660ba2054c0a90966198c0e981f1066a093c12f8bb507420e3c0fc808304ea04cc01682d084bf02a425981d303e2093c12f8bc0849f1bbc63388a083e3074c054866303e20ccc1698dc5049e07e45da424f815212cc0e981f105a63c8418d8549125907c605481f104c227e4089831083e307c40e984fd0d7202a42598d630a7507c65a380a883a702a4259824f03a60d842828871026e365c0f84361815212cc12fc31b026e188447e816883a7198c0e985e906660a3414a88fb0a8e125a0e9c0a90966093c4f386630636192c0e986a50d26097a188c7fd0d9909865e4836117ad074e054824f13ce0c6c0e9833b13720c441308547137207ec35f83d319ee3c82188c66313f2044c24f85c726e2002c2848369203a38fc55941d3815212cc12789e70cc60c6c32581d306da1a3412fc3a1071e097c2a384db03f6351c130c8e11045097e2e3856b0c7227fc59e424f8152198c12783971769093e33180a9176a02a425986b90636097c353853b17a20524711930302d102a6054824f04c210ec1698f210e190b462a58033137607ec2e341f98bd20b4c79082d105260c442e381f88e1b0c6c09b8c3927f2058221dc0a908760982310c5051abd10ee2828335063604dc0d381ad27f210ea2bccd690f590c5e05983630d550986331824f04c202a470182d31e424b2c18b81130af20c6c90b457999662b640909099093733bc5f08568862f17a413183350c961ae428082cf13c61cb440a875900461cdc05987611e320784998817d06161c343ba8729062e0942130d02b0226335405486b902261d1419d8ec1189a15e2110c501066a0882054c24f015218841698dc51e420984188c5e906660a4c04386610c960e841c7891910722af480e8f1903ee126c18842618c4217a4199824f05a6371414982d11c060982467c1111c451886815811319662bb43108549049d1886659902b02260ba22bcccb320561c0a054c24f0cc602a42f4833305a60b442e38dc50af102a612780a9148615263108c67108502a61278663015217a419982d10a92171c2bcc1f9052502a6815824f0152044c33185c712aa0ba604a9098849f093c2a3866105d20cd42bc85e9051a222c55e88ce827f1d0439687610e561cbc3b180811bca10cc09f48cf8a0a0c6c4388137165a26fc0f8488b8cc2380c55e88cf0b39))) (q (ReplayFast.packedGroup 6 0x215e3058a4c9027084c715862f8c5e22d2028c051042118be31788b31fb22932385d47906e118be51a88b315490f0e5c58aa68683197483b414b87862fac0a58be910ae2b3c0a58be914b61fac97b834103fa221c5944341959e0d044b5814b17d2296c3f592f700122ca477f81211cc6299c93b89f686830d04567435b841a083c09843418786052c5f481890682053c0fe89630c821c2c1ad85a98d163d54201435b86822ecc2ee8be28683052c5f4834106b50f0e0a5811317d10d061a0839b17b90d6e089814b17d22ef427c8b4719710d060a58be917d6044c3288eb717c5052e567834102962f745f589f7040e2f1459492a90d610d06594833b17d60cfc5bb8acf0d6e4b6c5e987450a9221c45e2414ba5b62f4c0a5833b178a0d045bb86b70e8a1524567896b177a049c0668b2886832fac0a5833f1651052e5f592db17a62f14358880d282e052c5bb92ef0a9212cc1a08bbc82972fac96d8bd3178a1ac4409876d0cbe0c7c0a5867707fa27dc2598bbd178e0f0c2d48e571216369c46f85092005052e5f592db17a62f1435888110f7220343d494170d321a6c0a58bbd096a4d944b5862f1799052e1aa8beb25b62f4c5e286b110261db4439865f063e133c33c89f706b62f1c0e88a67029625aa439d2db063e142490c46758cba19d2438cbbd10e625aa17fc2ff0679215e5f5865117ba2b3c4558d3a90ab505c97b84f91af9213e0fe93149047044c48948079ade00221a9c353172d1ff654c82c7144d1fe63b687570ebe18ea3e1c20f041a00ca2cbc5970f863e2c11b8f5a8f87090411a91be8b2f480c7b68239233d077e0ef8597045e37d22b9c573046e28e2380c69b0d2e0b5c0ff870105251dce02a804f1b711d6627687108e87020c044842e8e23044c32884028dd71ae432586ea851304dc6ea8d9a809b01344f488f905121432386ca1b1ba22e22381c0d7290100be00d802e8dd7179c94646db8cbe3a0a369c43d2441181622186048aa30bac2a846bfa54a0bd235dc1130ff119d62dc867486a728cc1638aa2856f13e4092414b8bd20cdc2b38de102960ac42378352829717a419b8295051a027415b814b06a502d61c680b50d75063e0c790e9031e3f2481346bba5c200cc107890c8b532f145e9890517d50e861d088b8871f16a431e4131871e04c2357c39b00111a9e32a8aee8d4716fc105466594ba2e72329c04702aa29f231cc5070dd518de35b836e8c430e341cf89188c2719143238ae48c1b2484217460b950a049c49e4603840e3cc22b5c6430ad517e62fc9355139117e6102820913a517662f189c8822f197c3248117061d0e0e1c1840c8b6f1a5c35283748b230cd41a8836e85ef190c27b82f68b0319642758e7a813f0cd404f45798cfa1d0a2abcd030d59126624c85568ad73a2c30886131f22157224cc61309321f0a2afc45121e5152e5808d2715d1152626792ee8a2733146058be889fb375495642ed83160bb226dc5e3206d126e72d8b0c89331e64487414b8182052c7fb4497803200ac1d4446f8296059a234c087194d116e02483a88877037c68443fb8722374a1edc66908d10e5e7bf87db20090da6a2680ad26b201aa139cd2d0e66359a00fc031003d09c6a0a86db16b9095e0e0884e844308842bc89be849337644974243848613a427789a48487328427a89a083f70fdc51d41f981ce01c414d8b58829f00240a78c230193053c0048c2103f6044c064830303f107ee0a7800914e907e608980c90d9a053c0048c8a82db1fac3fa92f71ae61db431d414f829e044c0048727027e25140b684ef1d6e25e20f8c65515e105b60898c771d6e267a0a7c5e102da2e840a784fb09da24ca0b6c93f029f1784089813f8c82087c305860925e902c60588b02826723fc304861506cd03f61f48c568163178456d40a99a66272204ac1130162025405480bb174228fa05dc5e1185d02c604a800919a5025604a80a900121c9c05886510cfa02ec2a0816d14e102ee52d87eb0f7a02ec51d40b194b61fac3d480b08193002439340958d7202541998f37067605da054cb150012198c73080a91fa62c32063c5c91d3d02a60048b02812b002404a80a9018e29ec0898d3317422732063cb150153025400480a914e6044c48989c914b61fac3de80bb840e157a054c09513a6292c0898a5b012f1fac3de92f2812b002466981130ca219f40048097015229cc04a8ce7080502a600481130ca219f453989750805025e089800914e62b443664095899604dc07e885511fa056499940098cc6025400480a90a8e17a467e8097203a26ec2b680bb066e3784063846b0d76180c05986ab0ec20bec121813e818f04dc64f40bb812a002405480970c96151c1d0838f196617a467e8113017625b4063826108761b32063c095001202a40648097022619ac3f987b90c96151c1d0838f196617a480e8cfd13761984235896d21320e5c063869307a624e40fd8229093209cc1388f2108b60dcc50040c7819219842b68de119562af409983db1b8a04fc0634133957a03243308db9052a095c16e8f19018f39dc40389388177032448c866109fa132c09881fb04ae02ec06381e5052a24e4619869b0b6e14d41fd88c11949031e6e2884712e102ee16e83fb0da5025e0048547015217a467e80950226025c19b8b470175025e70186611b72) (q (ReplayFast.packedGroup 6 0x72e8d691a9086a448c1238515031203b40ad91af078e072a0f7c411084207bc22b41ed8312088c7ab912304ce46b445481ed2361099e13d90ef2246088c7ab82470532099c8d74299810a03740c48515000246a41e788610db21b749dd871f03ae06d48d891a708820d942f8919b0f9a467213dd12304463d5c01b80dd0116091c28081890a2a00040b587d503521c7438d869b27824eec4308091078a10444548279145a14d213cc24704cf14a48d84223a246088c8d6824704ce056c8d781890a2a46a41e384350397072c0d98323094e050438c42238002056c1f1814d0445099e06f91228467218406e8d2284332fec2a54141a6824d5c1de80110281001e07680010106028c0528411084246ac040843308ae1e343c593c10e9e439c3a3800722ca0ffc9d8827b26d6467446c8219234d07b6076803710c21b649dd80911d5a10440f640138002004c14e91b511b2469a038d1b31eae4e749e0886100da01c47f180071f8e08cc3ee85710566330a123c5092361088e79081668333381c8d840d184da1f6a04dc3d70295024e0718b910121008620a837d235500560da81b3234e0c1c8494001813646bc0cc8f5701a23f8c8918015235a146c079919d00b2024c06d80c1235210d473b91b5053e1bcc3cd8789000200e43bf903f03620084877421980b2368c12340d181a2448a0f7c433235503460cc8f57006e46c40498015235a439c36c93bb03de03420ccd1a901e23f8c8d88015235a07bc00a91ad086a448c0788fe3013646bc04987e10f1a1e2c9ce93bb163e40fc0cc8007077a085625381cb829a424a0ccc0f11fc60344891409b81360f9c049814a813746c404d91a91fc63d5c00a91ad086a024c06d81cb0f1a066422b81ef882210540f6d0f92355066628a92c481a3036c0608b1f01a2024204dd1a9012600548d680db01e203cc7ab919d009e07b40cc806d114e00e48d9903f07ca1284439809b17e507b600a91ad236246a4078912301e6467421a809301b6031436f86e10e921e4422e851503da3f1c4018817234d07b604983e50295072e04993c110c106667ab8f6b04464592049c015235a024c0c6d1af078e46a2068c18d207d024e1e28015235a036c45491a901ee03c402f8435079246747f19123236601ec06893bb012646d414f8b270366055484940d180920344208841523560df40cc83a5094240fa068cb1f02b640fa049c04901e23f8c89180f7233a024c8d5837d02b6055481f909301a2066615281990ace4592049c015235a10d402f80f11fc600548d6841500f6448c07b919d012645943ec86e31b46469c45d91b08127159c2e484cf0c7d005606d8e391c7a03ec07a80f9233a3f8c8918f5700f600dc02c8015236a024c8ad806d16d245941e281cb0572235c95a91a9043209e49dd919b080e0a648d58439164d024e00a91b501f23d5c89180f51fc603ec8ce80db0db24eec0f781ed207e46c47ab82b9235e00dc29491a907a2014c8d9832508221f64049916504c6099c2b382152335072e0e591af05730f3c8d441ef880e07ba0c6c189031a391c87741efa35646a436b9341002a46d407c8f5700b203d47f1807b224603ec8ce843910d2368c2b691a71a0246c20f6c6d9277606440cc8b610f9a459413182b92335072e0da91a7129246c200ac0fb233a0a7c07c8f5700b203d47f1803700f6448c06d8e391c7a46a421e8369235e0f3c87386d70db21b7c6d1877f27761d248d381b1036643bc849801522ca061c13681cb1ed60b2200ac0f902d2045405e8307061a26644ed81ef03da00547a8421980aa00dc46b8567054a0864131809316c2104481f84a110e50da6060949b23610a961d3858308222c7c81f42478f1217f2117c43501d2115c3c6939d27820daa10dcd951b261aa2044c2c704061a243f587f50e7e4bdc044826e83cb192c31c41ab8356091c6f541e19b9a2e1c24687d2839350543a693cf05c60cdc3d98247066205ac67a417d82263cda0bdc65f22f905d697085bf1c05032e0e2929a816b02d41598368816b14c43c793768113416417a82e70eda2f1c44781b519e613c40d2405d9b862c4a011c39f0bd2008c1c6839300ba109c46f87630e0e052c1e4875080bb1a4c02e80771f3a030c0f2829080bb18c4314870700ba10742bd87510ec6111c1e48593141a1dd202ec0b3073a086a011c56701122af4035818510921a4c2f48393071a3784436872d00460a544ec8f1880472af4397805d010e098c011809b084e09d405987630e8208bc05a877511b2103a05ac825144e05d44ef40898d2617a413185670526100401184271aea02cc78c87370ec21cb40bd808906760c2c0be81e103923ae439485d3054a016c2c240899bca1caa035ce63066e33d408780850112398c19b8cf5021e01ac29881ff137d02261c687c280d701ac2b38088813f1ae43a2406b811201ac283864b01420cdc3d98531055a0da47318cf5021e027c1c9838d102a00cc40e91970b8d022605a806b811202f4065932100d60e4c239475b9cc60484a0a874d25ee4f3c3b4882d19d907d619f80a103ea1da497b8d73282a3c3c5ae41f58eb60b0c67a853102d607d220fc645083d0bce1798f3f0eaa1574455c7991bed222e27488010f5e4472439c567074508762e4821c8583110416046138c86184a438c07f1a25) (ReplayFast.packedGroup 6 0xa7415193bb0e3e4674460801100963f8c28d8275144646b2010c015236a003c8d380132362001c000804300e20084151803d118101c602f91a8808746c4009800701da037c07591ad1fc6467404180ad007b07140b24021a36200548da8449001e469c0da8013235e01ec8d58081000e40fc0008b270efe4eec38c80111fc6020c0218021031643bc0e080d9056646741ab81db0a3601dc1f191ac804306d403d91ab01021dfc38c8b75014620bc28a919d235a0f8c4654011836a001c81f819100222d8405181d504c646741aa889e802b003c8d381b500f646ac0408007207e0aac00a8fe3007a037c008802103ae00d602c80708043004c8d7802105723d5a010c0151fc60044003903f01be003c8d382ab036a004c8d7807b235602048d4805f079a2c9c8d993bb0f0200845b04015802646c40008e391c7a00541e2818d235a11045118847084e00d200ac00f234e0aac0da807b23560204003903f002a3d5c02c803901ca01c698d90e6802b003c8d382ab002646bc8d880011c7238f48d4805f002a46b42208a23108e109c1f18035866e02fc286846c802b06d403d91ab01020004076851b11a22dd43c8818903de3712007c01503ae004c8d782b901ca001c81f80392362071c0008015088224048cd90e70db24eec0078fe30322023c3e68263233a0ac46ad400f8db21be436b873527820394003903f007201640e38001088224048cd833b00f646ac0418a23108e236416085f104c606248da936b052e4674128887104a639b400781b116f1005600991af000e40fc8d6851b002a3d5c01c879a802b004c8d791ad000246c40088fe3010623648da818d235201ec8d58379006a46cc1f48014806b00d473540158022005201ad39d0f1a246a009d1b100e2004c01a8011002a22a201ad1b100e2000401a401591be3f8a009d1b100e2001c81f800101263d5c01c80e500da1b649dd8013088214a42368411084e0292009c007207e46c40498f570072039403686d726ae04a48d880111fc6013c04191ad00e22f148d4807b235610e41bc8007207e024c7ab803901ca01b436b9341077e196c37087912782017c2598081000238e471b8e3b1c7a071400981b1002a06d487791a7022a236418691b513b615dc01981dd0d7a04140838b370add004e041807b235610e402f808100021dfc14b801301b2467422491b510e2466c0488458812701c40008f208023001c81f8191002101c61e2807b235646a41bc843900be001c81f800107be0f9c1f291ad1eae46cc076803900da0b5403886d726824d5c1df857111b2469c0da89eb233623040e081c521de424c08193d68123104476f407ba36201ec7f18445272d01ee8918007207e0644203801080b70e8c5bf891c8043098c8b2826d233a022c5f282ad00020b62008c011115200447ab8007207e46b401e82330822105403d91aa802346b4000801100aa001c81f8077235210d41f391af078a00f4087802101250046045800122ca00441318be504da3b448ce4011a35a038c003903f007a023c373939d021a46cc048804900b6040c87780850022000403b83c507ce448c8d791a90a3633c421a83bf036a15c48d388d92361043604880011ae102460488f5711521cca048c263011600040868ed117c9016e8d691a900b646bc048837d021d024602d91af235a038c003903f007a00048d5841501221b9c37d812d02823d5c0cb83c51e41065e003903f007a46b48d791ab082a038c04886e90f2210cc22b84b5160a46a20a0c3d50465016e8d68007207e00f402d8f57028246ac20a88a90465050602d8f57000e40fc01e88a90466104403dc37d0331016e25991ad01c6001c81f8e3b00920f9c8918155212646a402d91ab06fa01ec0d9803d034a1f1c20886c480f746b407185152362128c877807b025711440a5407b800e40fc01e8b2f0121016e21a81b300b6038c01e807b082a0de40488cf3034a1b9c37185190df64db4361876f02561f9c17283ff095212ac2a2883e82531c14849410f886a001c81f803d078e024c20a91ab08220662086cf5722ca46747b58524814b2c7c7f140a381d6360a026c42d0745012e003903f038a0704849912321de062c1914007800e46b48d4804d235e4c0c7ab83cf009a001c8d693031eae012c4238fe32352014c8d788610dae1b749ab871f0f4a028c244813b021a043c84990ef094e4e52051c04d235e012c12385150992424c08680a2800f46a402691af0096000421a83c702521e343c493c1000e46ac0528fe310c23d5c0a690932246129c0d98140814b10840524129a35201348d7891b2245001e02691af078e012c1238515273a4f04094821523623d5c4309123000e3f8a051d1b116a243bc3ea9122809b0004123804b02b63d5c28a8e3d2352013413c91ad115210d407484a1032e104411784570ada1e349e0807110c21d1c7f19165014610b427f8567050e3c5c2e2419781d2012c1238515000237147558fe306fa21848d586e1082a17da026c4d1048d012e0f68fe32246065c87781b1033e012c0c48247039601340ebd3031ead01368d485151c7238f407281d70e3a4f0402691650e8e456c1e7919d235e0a3c1ee404d884e38e471e804d2361072e0f68fe32246065c87781b10312091c28a91ad01da075c3908791235210d40e588a908b9))))) (q (q (q (ReplayFast.packedGroup 6 0x4844e98091145e15240fd41cb832a27244e981db126a024451784f50246048451e8179141e044c0998d33039627f20caca1b147e024451781db126a06540e781cd13a613d4091812110a2213432c81d5147a0d2438a8ba5097a29b43f49179266e1e749b6861b05ce4f5c25741d5812228bc0ed893503260ccc27a86b706420dbc513833b1d6205c44ef419593a6048c0908195282a277a0cac1230242024451787550f32065410a8a0e832b048c09081db126a024451784f50eaa1c5c0ca87b903aa280c10884170a41084650192d713a6191c2c78a2683ab274c0ed8935012228bc27a8123024228fc33e81d50736285a0c9c1db13a627b40488a2f126a0744091812113be064c51341db812228bc4e98123024204dc50781db13bd07ee50781db819a286a0e5c39b1465048e0488a2f0396076c51e82110246280c26781fb029611ac228850924e50846108814b03f7048c0e58395181e28cc51380911346280c4ef868313a6191c6c687e50bf21e141118935066e2c8404581fb0831088e09181cb072a303c04889a313be1a0c4e98647145e1fec3d388e3143508460488a2f0976286a0edc12313be088c04889a313a6044c34190990cd6303c3f5884f0011048e4ef86830396274c0488a2f10a221341088a3d0226088c3358f010fd61fa43f992f71ae61ee444381fd00820e6c51982010bf2023c51f89350ca213d46d981230aaa0e443678a1b0296076c23f8ba50a3e1c5422a82cd05560734700422381223032108c1cb0a92072c1cd8a331436277c0488a2f13da0844731893503a20bfc51f4211812228bc4e989df0bb217e46c684e9144d072e0e58a3d0122283c33981130cd61faca0b835f144d072e10881cb043f135497741cb8122283c4e98a2f13da087c49a81d1024e072a10fc211043e17fc51c421f8422087c3518a32843f274c51f867d012208445108a0f0446398c2ec85f9043e0eea111ca0305ee087e2cf820a842b29a450d4211941e286c23c814b012228844e98647145e28fc33e86590e9620443568a3b13be200417185cb0c39028e0da80a2840b03f467e41f189ee125209ec62b027907be32688b683db13ac69b41e18a9e35120c2c093162504a60c286930d221a34963805105022c3c0df87b7042e04a464741dd809e25da0edc4bb259d075e3528c4083070fa46f041658d021bd20a0c67d05f104f631182d0812328fc0488935144e13bc0c189ed13be05c419f8eb11435024651f81d725b628f4328809113a6048408983670c3604840898a0f171a124a048c09125b628f4089814109a2075c507816514362e3409e84790e61050696d8a3d144e052c0eb8a0f147e19440a041d78122075c39c88df0511075e0ed8a3d03ae289a0edc0910d6a0f620ebca3f0cfa0e541c88c0f0eb2280a0a0c4c505be4b7a048c1db03ae05045078a271966286c364809083b70c7c51e41d78282283c18f8a3d0226075c0358a03147e13dc26686cc83af0c7c51e81130282274c5198a3d141e28ec0f08c3e82830c7c0eb8a3d0226214c51e814114660fec513913b1406303c276821e828301ac00481410e11075e0c1831f0a02008414484cb1baa0e6c2b289768307060c0ed8bed141d060e96d8a3d0306052c0ed8a0f0996286c25f81d7029e0e6c2e48145063648d20ebc1830296286c25f834a8307274c0eb89350306280c0a784fb03fa36344ef41db83b64b6c51e41db83ae044c51f8b9f0d99075e50b81db03ae02bc36441db89fe13320ebca3b0d92008c1b941d5a1220b8c4ef41cb9e66286a0dcc6410b5106ae44381fd0d5d06960898a5a833f0fdc0b894150e9a1e9c2704199906226746588ba3207a2c4a05cc0b9147d065e2f48292831b41343389060828f339419f8ba2819310440644141841a0e82096c02900324cb4108412984fe008c3594115a3ee462c11d8f80821f13ec2f287de821b296455c833f14bd041e2b884d8820b21644fa410393ae28dc5538203160d03ae3178e1081c713e465c40df8cb211e425a867d0c8a3aa43728579100239ec4a681b501da1e8c21b82ab202a12ba05fc1130ccd02c61c98008815f192c0a3409395e2024c57384b9138a0ed204bc1830295024e0898b15012602bc581809715fe2b6c52d87f30f722bc425e8327072a052a04bc097160602be89d80a9961a02960898eb6812f025c1ca914a812f2bec0498adb0d0213b458a8651012e02c47f44097962a386ca1080930012190443a835b14ed024e58a81130ca22c341cd8eb7160502462758840811f141c19b80a103561eca03dcf81046a47da038d3991f01012e2e68043867e1aea01ec113060500e672e87c50eae0bbc30a83ba806b27441028a448043008400a821305ae00d41a98aa3172e28cc58182031c1a2a8c8108c8719521954333840309da022201ac021002a17e401a8a4b00722b7c3f540398cce19545464035802a008401a8039012e07c43334039802a008469940358152274a010c113002b18bc0578b13174633943b58b6a802706e44f5401185aa020c04392ab00162172007c6a50d2e2b342db400781860acc4e14001a24601ec8d58001087246a2000c0130002001c0c691ac800f004c8d780010572075a000c015236a003c8d381b5002646bc8d8807b23560204003903f000200847ab803901ca439c01a86d90dba) (q (ReplayFast.packedGroup 6 0x15b44348777273a4afc0f8873d12c20c1404291d32436004c88141f1872a16ec75085470c9619845dc89b301ff03fc08c811d216a22348814133840e178409986190c36157478181f08697170410f85c28693008c3e743279862301c5fc8e5718390c9633a8697104d0c8e308868509310c463fe8b8e861b1f8c624430783fa02c215ac2b507360c1a15ac6670fd64bdc4438951056a2cea183c1130cce1fac97b888712a22d4c6d88b2a856b049c17a8c77254909a67f582b504d245d2181c303046a09048e4430398f64842039d2231e4203e49188073246a0be61e3814a80e73c84039914701ee237c802815502b642d48288da723ea4014131826d26ba2cfc8c442f7855a36f2179cd170b810bb6766827a80af015c17a42cd8cbe42ba12bc8a1066a14045f684d118d6061464b814b04ae32d47e08c4b0242069c0b584df25ba4b3212bcb6b282a1d543cc93490d72249464b8bed0e8a35246358351069e052c230937f1859065e1998196834b140435c889d04ae1eb2047c0a126650236090808e81032b744a5808d149901fe5868add12962bf45608a55149901f603f807d010224a40d287eb0f520b3447a42e78406072a16fc113007a19aa166c4e511d101fe166807d00fe24a445188932376196447442cd859a248c168c4d325dd0b364818923059a21bc97784cf1192135445688dd0e961d744628888859b4bbc26784d505be4bbc26a84cf059a1ec43af88c505a10b7e16687ab0f2e21ac432886708fa243a168c2cd0f561e5c44090fb10f50b3603e80811bae2e1446341b183624402143c113050d0b262328d2e858b0d3c6a1427b84f62bfa15ccbd905190ab666b8294854732cc39382a2854b1aac67b807685472bfc5ad941505c61d4c84887c11a990a662fc8aa2851f0b146db425184a22bfa13fca291422278423d89d484f322649ad806b210109863f68374849f030c6bc42498406081c551413f840e16942bf413389ee081c2f082f2806b04cc01a8aee8267081c14c40a9896e052a052c42508d5016e2d1814a807b029402d8113007a0c4405486af03fa0e6c50386cd03722bd2054c0a91922176c64340a980b6044c3668c95187e322a01ec05b015232cc01e40a9897e02940a58391072a1c9a052c0a90972319405280a90972149c02d85db0079029605484b90a4e029402d8c59026600f2054c0a500b6044c64880a90d9a04ce2ed8c04815330fc5ff40a58152029404940a9968e0e4c12740a5968e029402d81130152016c08986cd18d102a633f84030372193c37b81fd1425029693e8113014a048409b80a90266324409f81fd0722053a099c05b022630fc124867f014a048402d81130266321c25e8da08267100c09986a684930e54054413f897a195435f8afe81530294090805b02260d844de81330bb602a435781fd05ea1d5c3fa86670caa2f142638c7e814b117c02d8113014a04fc26384bd178a0e440a781fd072a09240dc828f1e623f3a124cb0d1e622bba09fc0a508be016c0898aff16b604fc0a781fd0372221c3ab87f50cce1954503413f80b6044c1c8839b06c230fc13f40a588be016c089826104f20294539839106c21f5c61f84c704910296089803d027e02945778a150533080c544427984c2117c02d81130c82398c19b8b21011609e43f2803d027e1e146428c6f1bbe300213cc05b022609e425e872484f309e4147cc850bc2300a13ccc3f1f9d09862598e090a0a117c02d81130d5e0e541cd81fd137a06e44fc8337212a0982124c05b179e092463c4261890a120c3e186ae84932b5c01e40a98296131c13f40a583721a9c201405b82260a3c276805b0492029432a8eb70152376450040a5980602943288c08849309e425982610492139c14bc2891baa1c2409b8427034e143c299405b84f2016c1c8839b029612fc643405b84f2092413084e709660a5c1448dd509fa1c2409b85651172016c357820d03b90a5e13c8395051e13b4611428f851e044c63b8eb701523764512428f84f212cc1308249051e0a2427e87090906121465486af0f860772147c27907220e6c0a584bf18dd09e61478279176e14ac1c98c370972311213cc4ed09d62fdc1478279168d0a3e12482610226198c1478bbb161a34cc14b84eb09da2a045fa85eb014211942028538852f31c425c8c46851f044c14784eb18ee3ada147c29718790a1e699809284930a1c147824912810a3e143828f0caa12fc14c80a5133e0e444b44299897e13bc14b899f07222f2a14bc65501490a3e14784ef18e50a3e14389431bb224c2143c287051e0a5c4c7899309da0e6c56a4297851e13ec2778bfd073631ba147ce8f12fd0a1e25c828709de31242778ba9073632a2143c98917520e6c4d3427987263012130c27904c109fe7eb814a84f3288413c8a2107220e5460c8e1f014a3f9213dd41516b509e627984e920d509861218a2109660d841308e0908ee298c32880a51442044c320827904f61abc0fe8aff22d22d6a13dcc9d252e305a13cc39b179d09d628281ad01164de2133c23b230502b60ff80ac84a3221c5ad424796ba062ca0a4233897615e2117c38d003d088e1768e30842b0c743554211824e078e10382f503c622ac3aa41fb840e048a0eac5db0e21073e2f084f307e907363de82071431064e28086d48247064c0e589df0246) (ReplayFast.packedGroup 6 0x25941038aa11911001e1e28157000e031407b80fb01e610fc1f884b301d64efc00a41958b321682075c64d144203cc07d80f7018a0304325864905a60d7c739862f06ba342c6a58ceb1c32388463585a110c210d42b686d726820efc1e0847f0709001e003815d000e055c1e2869f0c96188c30f86490b4239842b685991e9603ac22184470892261476b8ec51dc221a43bd86e1032a389c147c0552051065632586490c9a1eec69883e71dd6306c10385fa81d7001c0ab80ea800f001c0abc3c50d3e1a8434a869d02263a7c1b3815f02ad03ae3508695063603ac16982c506dd057618d8e9e82af05740ab8dff1a6a0a3c10d40158d3e192c324869d085e3a2432686490c960054131835b1cc231ac324864b002a1934510819519a2362c103856a86b734d47728edb12b235b2003c70303fe192c311861f0c92036400385a106b50d9e01e836582263bb21b0c20913510d7e32592d5124e084a075c64b0c92084c075435d8c961924409435b8c92127c2da8ef886b319242d042db8c920614103819484e733342f78cd2826b04d4157881f03121a7c32586950c9219341318d2b0dfa40a41ac815d0a760b6c139835b04321ccc2848d4b1b22259441a435b8c96341c3c38d0a85b70f1476c82da86b3187c31383131a323a4c6ab81510e660f5474b4351899e0b321a4c2e30d8d064e35c8349032507d619b81f4869f0b5c8ba4323840e3ba41fa40a38f961a1433f80a31619037e26280de860740843e542f3a4ee048a174c1ed16e630f2173c7eb05bd01ce0af807285cb15a44438bee84d313fc24b84650e85050e7f5826902863fca13ec66300120bcc4dd422385020252102c07314c107e697b8683110e25ca0dcc15f0ca503f62f481828147044c13e40898d02346a042c1b5053a028c38f808480c30f3c0a54011807a024c16f87eb25ee198c044888705ce03f40088061037201ac0fc84eb150507e607e801100d62a620dcc01101260b7c3f592f70112221c07e806b00c2505c0dc8e5f1505022600880fd00d6295c04480930373198c1734089812603f4008806103722d0416f87eb25ee0bd40908a210a0e01ac2f3864b01120cd402886eb0636384a0dcc06116820b7c3f592f70126505c177861b091d047652b85df16c9004604982df0fd64bdc008800903fa221c599401181260b7c3f592f7001207f444380610022505c5a08b4926fe052a07ec06101260b7c3f592f701fa00240fe80b081fb01840088b4705be1fac049806101fa1fd43b68d7325ee04740dc81f91682283c1018a8300462e0431d8c6c804713fc01180ae83f3018408e8b41023a018462981b901260b7c3f592f70fe61ee43d49415187a088c62441b980c2262408ec1130126038c16f87eb282e0d7c4d040fd80c2024c16f87eb25ee02c644385b280c3024c357806101fa0e6c16f87eb25ee07f4443811318ba02c207ec09305be1fac97b86af03fa221c03080fd02260e6c45f889110fe208401e853c81fb1abc106806103fa024c1e9867b00460b7c3f592f7110e253c5f78067822606e2030c01101fa1abc106809305be1fac97b81fd110e19843f89435022622541e9806700c20b0c122819480c30cdc2f48547023a4d2c14880610166394c2ce411d91be159c38340fd873600f404982df0fd64bdc35781fd110e317429788288163253c13e4011872a047407e80b100220e4c04982df0fd64bdc0fe831b110e294458d8b19163a0bbc2f286151ec9047608e809281fb024c07e811d872a07e451084d10d1219842f4820504c60b7c3f592f7016207f417a812105de0b8430a88870b760f14089803d023a020c431901a823b16ec08986610bd208143838bb9072a0e4c532811d00f20ba20fcc09301620e5416f87eb25ee07f4177861b0c2a0e4ca0b86410f9600f42478cee81fb0e54049803d06aa02c46e492ff0b760e4c16f87eb25ee07f417782e505c20f143258661022640ac16b827d14421344777921101fa018c7cc91c9060607e2182c2df0fd6044c32087cb0d9a2d5a13fd25911e109be26083230c2d02fe344835d06b209bc0da843a8113221c17a812109ee02247318ea48113221c4ef82ef0c1e02fc4438b23110e022452b4051866a0b3c0d392c700a109f60dc86090c2a4f1a0f8c64b119d037e2638c5280fb01f406f41d780fa368a0cfc07d1b55044603e917881ff01f446840e980fa3802055c07d1f35021603e877080ff01f4593401380fa1dfa008c38900220b541cc89190cc2192c2a385bb03c2004c07e86ab1772282c08c81111b5d004e00882d519fa1a3c1c4864b0a8e0e6448c85bb13760e541928113072619840f09327120e09f408881d70706304c055807f002629e4558893d10ae2a6c0cf8a588027017481c820304fd00462dd83930a8e192c3308ea1010a07849938013064a33f41cc839513760e2413e8011120e246408881d720a202ac1c1807f0e1e182a009c5bb0a8e4c9c9118d5107260f142b680251efe004c221840b245221a43bd86e101d2020c430900481d316ec91183c50ada354400984430726102c91488690eee4afc1cc83890a8e0784750864b120e03fc49c40138a8e16ec99380252446354400983f0810b35442a380b10b764c9c911803d246a004e2dd80251efe0f7c91880132452111c204401381d210d42dd805f078a))) (q (ReplayFast.packedGroup 6 0x342a006c241019d001e0708007009e01640068ed280b300147408e250d421a7465e841d026a0a546b3814f02e50036070804f1a5a001474080071c4a00ec761800d100a15b4068404f800a046c0278059023e03946f14059800e0204006859f019203846df804f023601bc07582d500b200ec05a818901ea37b412a8ea705823b1202cc0e7031203d402c80eb05aa386421c8ddb010a38541608e2681030204027811b000e003406480dd023e055c70c8d4b006e02d20abc69d000a1a8414a864b0c9a173c1e286490076005c36c93bb016a357413681870312388c0a788571b0d02d63258649016a201208fc007001a001432586491cea382c11f803b016a36d2040c0c90c9219342328d8a809f046c06483c5000e00140278411083a109c70e8e7902ce3582027c11b000e0034064806f01d60f1407082d50b3e0014325864d010203d46df8cbd009e062475d8e1d1cf20eac01d801706ee1b5c36e93410e3e047c76e844308e2036428a81af19c637c2040c64b0c9a173c08d8007001a03241e280050d42192434e829502ae388c0a781771c16354c6c0898b01020d8442b4177800e053c34e80050d420a54325864902ee18bc6a54177801a0904003814f0c9224da0b9c64904da2ad20abc0dd000a062409a8e1d1cf2358411e8d590cd2061a09ac69f0c961a84326837d199e06b208dc007001a01bc075869f0c961a84326811b1a4a0df465e841d199e06b409a40eb8b3e188c30f82bd0b2603aa08dc11b001a001468a80071a1608f406480e102ae0b542cf869f0d2a05cc07a8dbf144611c406c818904c61454683853503b2071c68e41738236032469080071a16001468a83c5001a192c3248cf9026a06240c386e7273a02d443441359a16001468a8cf904da1a7435082950c9619342e786491c46053c42b8cfe82370324690837902ae001c68580051a2a01bc1e2800d0822109c67c87d90dce4e7473588691a7215b415e86008193032400640e1801a192c32483df02890346075800c80df00342cf864b007f188c30f86490329003601f83df007e001c006844108c601bc00a8e2680df038401f400d807e0384068803f000e00341f0806e802f08ec00b406f878a00147428e2b1d9208ec073803b00de1b5c9a08869080e3b6a006c03f026a001c715856d001a0054232824b25662dc408d41358ada04d20abc4411a6103460ab803f800e192c324803f0b9238ac0028e850476192c32683a3084e10440688d6c807f192c32485c91a690036006803f1a6a0fac76c403f801a0f7c01f8ed9000a3a1475a829d0c961a8434a864906e237fc010835704c6221201fc00d000e192c3248dc11c550036003803f001a0f84715400d807e00340abc3e11a69003601f83c5000a192c35086950c9200ec0068e751d4e08ec073806f0dbe1d241b881571bd9003601f83e1001a3ad2070c3e11dd900fe003864b0c92052c0bb803f0b923bb201fc0050c9619340cc8d151a3a348414e805f0746107421384111a4a33e421c803f01c209b40b981b51a0d06660a580050c9619341e78e750746109c11d841101a235720bbcd0b1c320f3c712416784760f6c3ec40dd800a039c06e8d5282bb1a8400284690c961924326869d04d24ab40a7872282af0e1c1318020826b192c32485c0801b34d401d80051d0a08ec14e869f0c961a8434a864d0d3a37fc0da813508723b6c65e837d083a35b4667800d043504d669a80051d0a039c0cf411b9caa4032088c005047208dc68a40fb8aea3362075c64b06b102d62b685a0815b27c4109401991b20c62003c055000a192c350864d0d3a084c00f8d9f0756109c156400581d6001c32586490b92001c0028111003234d43e888df02ba02b405a40058222001c325864901f617140028f9d1a6903ee07d8f4a8223001c0a5864b0c92044408d8ebf07ae1724764411b8222001c0a5864b0c920f2c1e885c91dc90446003814b0c92193476c80eb1d920f3c77684d70a523bca07dc0071db103ae00380c98c9619240a240b58d3e192c326869d1a6a0e8c01782a100921832003c007003300640438029010633a4955400781920c6c6f380b50d421a541b7830b1b5206cc00383c50c960d2c2b6858b1d463a3408d83e51d2d033e32481ca816b02d406480070c960d2a05ac0c9000e1a7c311861f0d421a5409a836f016a0fb42ce898510363a6a05ac1350ada03241e280b50182031406d835f000234640678e10816b03ec09a811101d6001c2cf864b0c46187c32682d90b3a055c0b481211756379c7498e97016a146c15140fb8d42032434a813506de001c32586230c3e192407d83eb1b5a1bc40b3413586360322088c0c90d421a54158817681d71a7c34a84d108de234a064c69f0d2a07fc07582af0192134446940c9800e03ac1578d2b0c920f1432586c10b820b7437e858b01b603241478110819319243258021055e1bf4360864d002a032454b8eaf05f63a5a064c263056607f432482c30c960cec09a80c91d120662159c6490c9a104415940c98c92193406482b3952e359c7658d2c826b1a7c3508135035904466ed8e111a1638846a58e2d06020bec02c88611b3a38549e081b30221055e324864d152d03ae0758649000e192c2e087030c46187c62a40eb8566187c31180070c9619246d640158c96192432682190bf6) (q (ReplayFast.packedGroup 6 0x140a7820f041a23dc09840158736053c0fe82df0fd6508497b82ef0c2a190454c810f1821001e42a8c48800b32845aa8005171e26840e88cb705fe31ca002ccaf000e32d465b800505be1fa4940867d1eba328457d8cad002232a40488dd903a900160038cb505be1fa49408cb70a2a00547ae8005195a00446544015800e32d40898cb71b9605f4155801504c6145416f87f30f721fac6b9865115f62d544d088f318e6090c1718eff22d20d1c25e8fcb08ea1e840c580ed1a0a0cc200ac515000e32d400c8015060a288400b8946802b006401f8017002900fe58685df148d00660038cb5196e006401f8a9514a623b44e0403f8a2a001c65a82df0fe61ee43f58d73196e044c41188c3169e266c637830505c63bfc8b484bd0a3e062c13583308033291c1438af8802f001c65a8cb70ca2044c15a81fd0736053a00ac007196a0c344d0400795f64b6c650800718e62d5406681271341003631286fe800f152462440058cfa32bc12181d48007000c25980070d3e1a54324864d107a362a001c64b0c9200340018005028a3bb2002ced90007001c1f4800d0c923bb432585a1000600147408eed000e188c30f8595004a389411e8122801b00340018f4b000e192c324815f0b423a7a006c00707de3b62001c00700060fa400680151de500362cf8007001a192c012803e802b001c00b869d0d4200343258213008e367c00282ad02a603c496a80250c3e189c00c400d802e001c0af804f002a0034001800707d23bb2006c00d002e0014324859f00b23a04712806f047a0bec18d808513dd016602780158242005c003869f0d2a20f400a81532011013e00b804f00b101be7268eed0c46187c3248ec30b3203ea02cc00702be01ba027c4b3002e001c34f869502b235dc41e80148007001c00286a10d3a013c7078002809f39640034003800e237c003801702b2057c0a5800d0d3e1a84324864d035a013c00180591bb6352c71281911d22106a02cc00d0c9619243174003800a35dc6c0826d0005013e0a586490c9a2a1442b8d8f096e2a3a006c04f08920014350800d025a0574796400d809e0164090808105be1fac97b80170636001c03a815302be17b40898dcb0892193430f86270d2a236418c8025057a03640e088eb029e097c1648085001a313c5a24085800a3abc74083571bf1020602c85ed0c96052c0408085050616ba042c0590296020400b8007000a192c324815f1d023bb42e288df1cb215b42c58d671c4a077c7264081897e106a02cc017000e1a7c32586a10d2a192434e80590296057c0ac8d8f098a02042e4821a8103192c32685ad18b501660898059002e02546c7864d0bda001c34f86a10d2a1a7410d8dcb07da14ec571405980b2005a037c1591b1d013e003806f009e0fb40898ef2809f005c003815f00de013c0408d91010902560ac8006810b193493f4081800e0fa41b2406f809e193400b814b01be3bac02cc15f000d013e00b80070d3e1a540af8534802f005c0278e9f000a39bc003864b0c46187c32485a10246166411e80251c21013e1f48006802f005c003804f000e1a7c325864d0d3a01241d183a906fa237c217404f81f2166a00bc0171d26013c0a5805907923a3202cc04f0c961924063404f800e0f9c00b869f0d2a14ea00bc00707c6192c324821c801b12e420d40078c92072c02c80170ada003400380050c961a84324869d009e084c148808100de34a468781111a6a17241e28d350c96007c32683e5197a3f6c6908d2d1a4a1044434939d0f1a1f84683406f8d3a0014350864b042627c400e8291003e211432489fb048208d47248e510b920f142b6864b0c9a32f47ed8e411c8a02849a8813b0ef601bc6bd408180b21a7400286a10c960034027821313e20074148801f108a005c2b680070c92193473e8d151c6627ec0888e850b920f1473a8cbd1fb639e4050935102761dec6c0806f8dc24a0a02cc05903d601546cf4059801a19240e5804f809e016468582351c09016611d86ca809f001468a8e0b046238ca00bc00d000a192c32485c10b4234d47428e51046a072a006c0050c961a84324869d001a17042d092a31a6a3a1400b804f1c560a3411d89c8809f001432586a10d3a07a405640178c96098c10980051d0a38ac1328e68801b192c324801704260034685803b830a0924091400d801a016400b804f000e00ea02cc0070c9619241e285c9186900ee324864b0042084c2b680590bda162c7728ec906ba38ac21a8095047600ec081841117be2e943c140598296192432580210426188c30f859307ca048c11d8e250d3e192432689851b15005e006864b0c92005c69a85c9051e0f946858d2d05b600f46684017809e005c091823b051e386200bc04f001a15b400380050d421a7402c858b1dca30d414782951c5632f401d801700de3b6a02cc04f0ada001c32586230c3e19242c985c9078a0014350869d051e0a5465e80591c423b3c01d8bf1002d016602c8e2d1dba00ec00b806f923e4d4202cc29f024608ec70e8e1102de0bec1808e1503763672027c00d0ada001c0028e851cfa34542c58e751d0e01646a98e6f05f60c047388da5055606ec0b7804e80b30014147864b0d421a54324869d01160a541308020801b0a3c002800d1a2a1924705823f0395013e65e8e78801b0034091823d051e) (ReplayFast.packedGroup 6 0x61416f87f50eda1fac6b992f7008603ec08d863b035631b2021c00b0cc60614244804300960a9c0bc8b5a808721dc4db40178cc6048c0348017030a199408e82df0fea1db40898ff900863c1c2e68aae802f198c0c2800d022601a400586cd002e00240fe91691699005e0058017144101a600582df0fd64bdc00681230c82423c03481110f96020e1cd8a2080d3423c16f87eb0c8200240fe8c150145019e062827e80170034033839300ce00341cf810f01c2037400681130cc600442e380bf00d2021c04192ff26424b8c005885e817f038400680670bce198c00885c7093e00f4087839b01ba423c0898dc9100e32cc31880ad21320b5c05c921501ce3992034c6630246044c00680dd01c2004416f87f1030a019c2e3838d0fea1db4a1a87eb25ee1cfc2f384ff0dee127c0a5810f0312423c2088515121a00cc0fe81e905ea0bbc090861500060b5c05c84032406469412292150afa01a455680bf1735043e033800d07360374070908f0246190408782df0fd64bdc3e581118c2a19fc55990591621043e1738687211e26dc4668c6c81c3019c06e800d00d60e6c01e866318da26dc3c9818480cf003400481fd01ba198c6178185000a361465984ed00cd0376089867d0ca2038406e810f20560db2087c00d0726003400280dd01c2044c52d87eb282e052c1cd8a2b02262f5457086cc81f7043c04940dd801a03ec01180dc81f7038404980fb0d12044402582a71b9e2d22025c11314b61fac6b992f727020b8c4d8804b12b90446006809301c2044c52d87f50eda1fac6b992f7021e044408dc00d02362fba07dc00d012603840898a5b0fea1db43f58d7325ee194433e840301f6043c27d81111666046e1cd8b40822306ac31d8b80821f255c0d5898881f7194433e81130806296c3f58d730c8223344d8895d12ae3bfc8e680431e0e122c2e8832881c3038400680dd801207f4089809322d2296c3f592f70ca219f417280dc81c300341c9800d00d6024c002839b01f60382076c14b0246080c07640fb8296044c52d87eb282e4bdc091927701db28ac54140e1823a03845a040dd8a5e100a00bc39b001b037400b89a7001a001416f942101ba29d432084ef01da0f0c3ef40ed82264084366400d821e037466680dd16be005c07680fb01ba044c52d87eb25ee198c32089a7030a04446ee9381282a1ae46118c5b0242003207dc11314b60ccc07d811181ba198c4d3818502da2e5a076c01701da037433189a702221f8c0c2411181da005c06e89a709ea044c52d87f50eda1fcc3dc87eb0cc6190462d8b5f13ca4b4401e8b970e4e14741c8844d0296172418d8204802f005c091810f0226296c3f592f701ba03ec58192771545043e06e8cd2802f005c16f87eb1ae64bdc06e8b0300a203ea00bc72705be508400280dd0c82005a07dc0dd16bd012e025832a81db037465d40eb89d2001206ec0dd0125039e275800481cb14142658289052e0772070c4eb060902be3468a9f01ca0cd407380a1015e0cd407280e701421a3c31888df03a61c9c346869101d6069c0ac836f0676087c0ad8c390242005451082231d32334407083270bf604cc10c40eb866a039407380a127ee4fe405788df063636ba057c0af081d039e348868f1b724b1c0d440e58d220cd4072868d153d03961408129035103865a18f0b15d102be87c8316802b02bc6a48bed002a0e8a057cd490a0202bc03581a50326027418d82a4812f12dc04b40df8c8e1fea06ec2df0fd6044c0e6812280eb17ac27f807481b3127443e40d18b0e1634027408d9496049c5414051910e50540fe808c8007000c02840cf80060ae2064c003071d031e0018550816b000c0f940ad80060b3a04ac00319f50246001916c80c7000c031408f80063432042c0031ed1020600187f680eb000c961406f800607da02cc00313b5014e00186a8809f000c31e4027804e34aa022cbd50f95005e2c78c22802b000c35c83330bd6023c7b480a11a22014c96382171b71001600a8005002e2aac0028015009e005c02283350d6e01bc0f2831d0b22016403a8c1080b30cd435b81e50da21eb41d7805880eb3284027814b1892157c639406f80de15b400a804f002e170c931406f802a005c931859f00de32bc6548afb16aa20cc091406f802a16e46564045863a1adc9778335042a011442d836e80b303cc1104017802e2e3a027c017002a087c5c7403f83520cbc148401795f6005496d8017196e19f4650803f0416167c09181cf18220e445108603195d00fe00a92db063e005c0a5803f000600540238ca1196e19f42a980050a1231cc74e84bb2466133c3368a211892136c1378a991ed2070a023c509246d00fe00a92db194232dc2cf8351059a28846248c73096643cc32c825a803346e40914017802a4b6c6548015002e1a8c0a54017800a005c54c806b182200642ee8cae8033001400b8a9900d63284608845109e632dc323823318e5005e65b826306aa0c4409182030ed62d5200ac019196a001400b806b001207f416f87eb25ee005457d4019996a0b7c3f587bd022632bc5c38ca8802f2bec54c8005002e080c0ed4017996a0b7c3f592f7002b221c5aa400794fe0722002c007196a4b6c002400795f60b7c00a89a1000e1faa00acb55002a0b7c3f58afb25ee07ec443401595f62684654839b002a)))) (q (q (ReplayFast.packedGroup 6 0x200478587990116032200cc0a30eb6006400b403d814600f4022811102f2012c0838184808b047c2ef8179002e00f40228131014600140af804b08f21a240b8811d01f5041e0d280cc820b0bcc00b40c9809605e46c593ea81330cd404c40b38d1a19749b086910c6619c425281590ce21d9c31885bd0cba1d4417c8763080e02cc17d93f50b39002e281881d0bd6014c70b866d001602041c5400b8bd6140c029866d0cde16e42de80d90016060c0b4400b8b7a16e406c85b90bd616f40058168813727c40f48c2680c748bc7be81d32441009e18f86ab25b6197c93183511f8a1a5c34c809b1efe488c0a081d308d610445df8427004e36648fa815d231205ac3108563093e018c0838fc70209018e0318a8b01910576802817d1efd009e18f809b1efe488c0a092db08d6109c802841106a2498c0ae816b2312009c8fa817d847609b41cb416b845e3d7a0aec65f1d6605749da409b863e05ac0a08f75063e026c90e416ba5b60c7c06a929b24424b6c18f80d52536072c7be415d84564e0a0a0c1410396076c7bc414183ba3dfa07ac0f5243a04fe0e18f7481eb0be40308f788117001420881210a0213b408f803d01ea0fdc6ea82890e12069c045847702d610646f784e2824b06fc09240f5826a047c01e804b09ee191465987fb026a0fdc3d381ec808704c4049815f01f6191c33f80a30ff20e6c021868a81e7021c0a980bf03ca3632053c4ed0269027e2f18643041200fc8b3816e80b3016424340759a3e04d2032c0a3028e057c3ad8184804706ac08f8543008a01740328395004600140c4818b09ba03b40ae8141029d01960d585c70392017401185e9002a000c0c5849f1df607bc002906d023e202c206927107ee04d202ec0650b82168402e80750316127c77d405d8b4206ac004800303260172032c009032a048c0d58003027e061202ec53f002e3bdc0c2401b800604c405183b902f1000e0f5800305a20172001c1210d7214049998335264200540d380650a6e03d40be809f0d1e4ffc41b89bf0166006c053846108ca0ac446f80031229027e09086b90a020cd4999800f063a06bc032c1210a020cd40d380f32666027c0e084d1002a0cd428086b911be01940078363153d01969ff8d3f00ca1cdc3b085d3023d07060798529101103ce2808335034e070499986b90a461bbc0798371109602b42148d49192503ce99986ef01ea1ae4280852326420b12007c37500a603cc142800e83d704844f9884283cb0024103818483bf077c0d581c903be0e542d041df8b3e0d420e4c1c9024507760e99230826713a4276813280db0f14036414b8766052a0edc3c90295076622a814a83ab113c0a541d38796052a0e5c3d1029507262d5814a838f16c40a541c387aa052a0dfc3b7029506ee25d814a8373141c0fa41b5803a1dca09dc4b5027503661bf80d880fb13c403e417d837e1c2a0a0c6450b01032617580c8827713c42ab412d863618da08ec4df0f621ebc3af8811157d0286279811c812700142778130807f054c1048156800f0cdc08f85db0cfe001c5ad8177000a141409b888a800f02842828337000e024c0b7833f0e760cf4161880d1ae600fa003c2e3000e07f456140e9a5ee35cc02840418a82176c33f817d021e04ec096816702da196427981411e160b8c6c6894d0bea17cc0908041252a08041a38275090211fc22980e88013002466841af8012095a0a3c009028d06b60048ca2821b0024086405d801201720d5c00919b106a60049126834b00246e1419f8012144a0ccc009185506560048e88832700247394191801232c20c5c0090b6906260048466830f002444c417d801222920bcc009192d05de0048b4a82e70024640416f80122bca0b6c0091649059e0048b9282bf00245d1415d80122fe20abc00914f1054e0048adc829f0024603413b80122df209ac009185904ce0048c1c826300244da412d80122b12094c0091581047e0048cde823b0024518411b80122902089c00914bd04460048cc4821f00245d340fb80123392076c0091861038e0048b6e81c3002464d40dd8012332205fc0091669028e0048b6a8127002458b40898012257a043c0091409020e0048a8e80d3002450e404b801231aa022c0090086008c44c404380124d6a01ec00904f1005e0048ab4802300940dc400d84e6332a005c8df0fa20bda004c005001a002435781fd00160e6c16f87eb25ee0944a10864105ca0222004c011007a0022008c2df0fd6002c5108cb30c82011400687cb19de0e7c04992f71682235444381fd0022005c025800c8013048c006800b002e0b7c3f580090126044c0718cb325ee288402185e712ae221c93b81fd12760ccc1cf8c5f0022012e13e892b0636052409e40438c820ec43e540098312002c00b8355001a044c0028009060e010a004c00503120b7c3f59417002e0d54005800d0226024c02181fd001201ac076404381260b7c3f592f704a2221c5b68b4109860b7c3f492810fd61ea4a0b8b671e6e4ef438987fe802f002c00680170086012c0348083060901a600481fd05be1fac32081f912a6028a025c2df0fd64bdca10864100d6001400481fd01120942021c01705be1fac97b8663001a06140258b9d0bba2c8c5bd81ab00d6010c5c0404b802e0b7c3f592f7001a012c035800903fa0b92025c00d0cc6) (q (ReplayFast.packedGroup 6 0x38bc9b4859f0246000c1688a2118a626941088cba8007001c00193690b3e38bc00280210a2a28840918023002a078c64340158046033400a8056800b001c01085151442000c09193690b3e38bc2b6802325de12cc61e8c6d18b619f41038603039e0bd49f4874d0f3e203400287a70d621ab41748139055602da001c00726d2167c71787790042000c00780230246014462d82070a1218fc8c34051800e011c01080031442008c97784b3024e11e44d388191361012e0078023004231b409389b6808f00840118997024e30f2022c00705a2001c23580a508462efc21380d5001e197c9319303042a20740258d41049a01142b08621009e26e40c08046808b09340078021005e24440bf82590089012e003800f08d6108c9818215103a498c32f842701aa035c12e932b1cce011e0078021008a159c2b0814303e222c449d4045801e008401789111c46225c4588143127501063aa8799092211e463f403f8cae1964646400f800e0104007803f00420e8c2b392628087498c003400f800e011401f804100860cd435b80af06de0084023809d001e06840b083a507020dfc04a4047800e00fc0208043066a1adc1ba8021008e09dc7018838808f00fc02080430042065c1d14045800e0cd435b837500860b4c01f836f25de056c43c80768087001c35b833506de0dd41588a6b007e008402083a3000e1adc19a836f06ea4c8c00383350d6e0dd4020803f1ac60dbc15882d91c5e001c01f881524c6156c05692c500c5010600386b7066a0dbc1ba82b10082079c16c947911b6026409789be8083001c35b80af010900fe10f80068047008c01f8b030bae001a01fc02115ce001c01f82d115fd00fe58a8af1093604ea011c007043e001c190802305a2008451092ef09662bc4573847910322c3201dc1bf056d008e003859f00b64da458440218a92001a00dc0070cba16e49da4019800e1a641fe40158246081c5af4009a5b6001e00481850032001c00a811f003601ac021401b830a191c00d800480130014003801500120e6c0cc401b82f204d423e805c801300240538185001205e434080df0f4e047c4738134801300ec003c009000e008407d80050036008c276803f02ae02fc0348152804703ec01180190036061c010867d0012190c7948d7f021a1efc09440238036061c002802101f6001c004814f0046020c0bb816f09da027c6c6401b830a01040c38005008e006a020c337030a001407d80070012190c08f8541008a13b40a78041017e196423e8348808b00542828187004203ec0048643008a028a020c021000e03b419f80be8047038419f81768037064404980090c86006c098807501c63ca40bb4007800e014200dc0090c8600645c4808902ca05b2003c1850036028c00381b901f5001e00c8065000e039400a4007803205b4171801517120e4400380090fde008c08985e304120bbc3a9874d0f821e74947855c804700541c880190fde05b40878b89000e03a43cf81390009001e0048019002a017c02881850036028c03c8023072203a43da880d0082001c5c4810f02ce1fbc0a581bf0d621ab428e851f068a076c07f8c3f0ec9001e028801b00f2008c2f580150012190c003404180a2061400d80a300f2008c02081b901d60372020c01901d6059a011c079014606140ca802303ca012a011c079001200540c280510c8601f400c801b066e141408f8041032a028c08d8023008901f6004814f0bc2006403c80a300a2006c19b8185002a14140048643171203840a7817309e6011203cc01500a2006c28281370e12132c03c8dd31b2e06f42878163260614e2034c8870e9a4a04171833f206a1ac403440758d161d7c3ef92d7048e2772028c0a3008e03ec0988005021205e2023c0a30032051a010c01902bd006e0108019800a011c0c2801b0031011e00a8bed0031008e05080868033008c0238f25032a0c6c028801908ee0014099805d01e501462848e9c80330c6c0238019010214247258051230d017694b811e80a30794091404b835a3632023c023002a0e54235819f063600f6284922e804700541cd8015072205142e4831b008d006600a8019007a008c1ca81ab0b8e072401d804a807b006400a83950356171c0e4803d093e062c8cc81ab0392171c0919265037e05bc1018082807b06ac0e485c7003200ec0288123007a000c00a905d24461e540ac8acb0b2d01460d581c90b8e012e235819f24b600f60df817880770e6c00a401981f6006404985a1030a00240918603023d006633e805d0356168400c8185001200540888123039e01d200cc0090a7e00ec0c981850ab21f143ab88870145005e06992f0802b0614051804b002a04c4341803d138d00560518683002e288400a804b0c8a00f434587570ebe006402881848033005c00c80090146288401e81850352363200cc03d0096191400a80a3002e28840358683030a1a2c3ab8104802f005400c81850096028c0738179000650543aa879908f2025c24840158246005c00c804b026a13dc322803d01f619f4345875701160054088807d02f1022e0c2804b02624e040514017830a012c09a84f70c8a00f407d867d0d161d5c00b9277014500660c28019034a012c049803d083d011619f867d0d161d5c3af8270803303ec0c2815f0cfa012c322803d0146051c00c813509ee) (ReplayFast.packedGroup 6 0x1bc0da8032803b007400140198142029c28880030012022c01780150002048c9e9806b008a000c023800919960b0c001800900d601142cf80a1115e2c2402d8cbf039a0fe2001c06b0086028400c8002803b00540918fc71ed6011c00f40198146006401d4015803a005405380ad1135005600e803100d6010c34d8697008a028400a809a806301ac02280a125462e540288002803b01ac0508043008a22bc34b869b013a007495180510006029c056808d0dda03d200ec09d05260a4401280a7015a1bb494e802f00a2007200cc0ad0111002e01480310012336c01880a1008e167c01b8123162a334c6638c99040e12d46368391001602ec00c8038806300c401bc0a1115d00c60508cc703763262016c0750005005602380028017048c017809908d6169c0048605005a0054005800100520fb403d8cdb00e215f49d4402d808e00a200ac2130206005200cc517115d004e2f6843307e6000c00491f301de0a7c091801900024a8c009877d23a20294670891700ba0d0c19f82c700fe4eb41294019824615cc11a923707d23df2009d23923e64a8c0058f870efa02e48c3849b0826080c5574007800e017c0018009115e00640168cdd0b4e089491380a9149e0eb4369829f01b603e48018f7d00ce00dc03686d70026075c0d88083243100b645780030012001c00c802f005a00c4000829b0152013c915844500ce144411381c5216d02a624f9238806300c400b82bd247100c6004822d0062127c9158e072471029600b82bb243100b60018009005e00b40334097a46e011c10980af0bf2461a033cde9228a44fc00b844500c3205c0338510805b0024457851b1b1100668f691f3088a337402788170a2200bc89991f723d2071415582272145002e9518f8700d6309c021400980a20202003c5092441000e4578007000611ac01782f91e424b149104003800e22bc9818f21005e02f4962800305f200b41c5851b0032002431f8aff106a460a003c007001600ee01d802e801722bc235800b0736077c2e1922300c23dfa005c019001630f2003c6ab115e01a4052808100861a6c091801d005e035494d8007012e3dd413391ea812f01847be4007803e01541d38213000e18fa044c0f70fa2237c05b4067838a027a027c0171c8500ee01d813f243d00ee17c81d31ef500267ce80cd014a159c299802f0076156c0c1869b00d6019a001c00901ee01ac01e80430d2e03c434d82ad000603e401780a101ee03140608511007700ec8f582f923e100ee05f8019246500b68a182f92279006605481bb18a5000e00c8009005a000c0a68159014a030c043809e8033002407880f9005a0e6c00c80890182129419c8181009e00ec4d2812b12f5013e2ea888305f2063a016c02d0d2e025a016c0c50062002407c801916fe03c42bd842e805301ac022401d83860be47ba4009819a0074014802d009e170c49580090062246403580c5010e4aec05940098012013c058839b0b8502c6062846b0182142c01e806280cf00f4021404f8452007401880291232078402b802d0a5a01a44888067009e036417e80b08167121c027400ba1c231fa003c00b000d009e013800680cf02cc00340038006019a069c003057d0336166800681930c9400340bf80061c3205cc003017102de0018700816305ec00340af80060d4a056c0030e05029e00181fe814b0d0400340a380063662050c6db000d027e08b8006813b000c70b40998006272a04bc3fd000d025600186c081273f0c003408d8006207a045c003101d022641d8006810f000c92c408380063c72040c82b000d01f626a800680f3134c00340758d6a001a035c65f000d01a632e800680cb000c5c0405d80062e7202dc0031731015e2dc800680a316f4003404b80060b5a023c5bf000d011633c8006808719dc00340418cda001a01ec31f000d001600289888077001c18f802f800e4b6c01e4023800e009401385b90c7d0086196834d009200bc48886a5124240ba00ac00301720d3a007c4cf000d0016003800525b6314a002cc3d18da000c5c081d105fe2d02001c0070642048c0038015043e000c01192ef09660084931859f0086010400281d903aa003c022941505e22d045b1860f00750116003821f00064bbc25980210ea61d343aa87c925021e743cc8a6918c229246368b410cb61ab435884ad059612c41548347021602aa007c007002a010c01082d114424bbc259804b0eaa1e6461e804709210016003821f008a498c32f8015000a000c00792ef096600840c68e9502a204f40f8404b802a008ca0a8b48808f001c01192ef0966186c5ed4041800e00841688a2125de12cc629804104f5010e003802105a2288400792ef0966010c62982ed1321010e00789970042003c0118957019a262200ac003001e00544d68015000e00841688a21043e003c97784b3008e012c4c48659024900560118127000e008400280150bd2498c199821f0006003c01186b7008e012c5248043016207f407e86ab0d6601449518607032e10ac0ba4051800208c47ba4043800e1d3494086b1067604b200ac015000e087c0108003001e008c97784b30086049c023804b135a02c432c8479037e23bc3a64043800e00841688a21001e008c4d58bd51b190056011802104060234007893a800b000c1a580428007001c00780230042))) (q (ReplayFast.packedGroup 5 0xc007807d000208c4008802f03a6000c007807d0c7e460a008c0a30c7e3daa006c00b000601f400280270d560c24068800f029201ac02c4009800a1aac005806b000601f40138057001200342c180d90a9a034c047400d80d6000c004815106260b8403e8005004e002c090800f00ae184c0208a210d5612cc1d18085204232cc1818e3521221da40328a8315d6273c7fc8aba80130014005800300fa009c02b800f0012068c1d1842700310026002800b000601f401380570082003c3558009033a066c0268052801300146a78160800b002c00180050012004c007815b2606237c0104005800601f4981800b0026000c0078005002a00344d3812716050036008800302aa002c09181c700e6162c0068092802b000c0ad804900ee4b1482740138192009400d40118016000c00780110036008c06440118006003c008802b08b5004600181550022004c04680950562024a008c06b0006007c008401391be06dc091802f0006056c0aa801322ea411c8998ff3214616246d340138246237c001815b02aa007400980150515007681c908b2316446408081b3086e0a7c05540198a12018a00ac06b157a0c54218830e8017002c00a80190246000c03e824f0c0a028c22686ab001e288403584b31ed6045405a84771b123994975848e8033142400a8017800601f403140158006055403e806b002a0c4c31a809f01863c8200ac00300fa00360438f208017000c03e80550016055403b8025010e0c3a005c00b000601f42b380268017000c03e801f00d64b5400885c3004d002603e8002800f01e4001c0a1000600340038009115e00a402383ed0426048c00580132306129c55b80cb230d004e2c48298801b002402540078012001c034808100a2010c025802c800f001c001400b8012084c0258035017e45d2003c00900d601142cf804b000e002c04b91f2801701ac021868d0142005c030400780d60114023859f01420024025800b007e408400983f3000e0e4400640138142127c009400d8cfa184c5108e7b0fbe104c006849b25ae0c8a009c509089500260018009093e028400985092471004e0058003001200fc009833b25ce203403580450006011c004859f0016104c00681cd0935004e0358043002602b406b80450006011c34d868d0d2e00544728091019d004e001806b008a00641f080128033000c03583e90089004e0508019003a004c2378510803b01ac0228003008e0024021869b0d1a1a5c00a8b7106f623940674013802a01ac02186970d1a1a6c04e8003001201140238019005e0074018862d0232000405084870722001c091801300f500c603580c7019e) (q (ReplayFast.packedGroup 1 0x142400b4003800a000c03e80d525363df2000c00b000601f4002802700ae003c00480011016160a000c00300fa0014013800b00ae000400681608003) (ReplayFast.packedGroup 0 0x3d000e048c00080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39254 : (runProg 6 (evenMask 217) (s39254,get4 s39254 0) p39254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39254 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z6996 u28 28),(R u1 Z4 1)⟩,⟨Z873,(R (R Z5144 u84 84) u117 117),(R (R Z7715 u47 47) u99 99),Z873⟩,⟨Z1895,(R Z5719 u107 107),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6344 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4383 u93 93),(R (R Z7195 u80 80) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5273 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5800 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6518,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4662 u56 56) u120 120),(R (R Z7359 u28 28) u47 47),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R Z5401 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2390 126),Z5960,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R Z6716 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z647 u109 109),(R Z5013 u109 109),Z7520,(R Z647 u109 109)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5614 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2634,Z6126,Z2634,Z2634⟩,⟨Z3663,(R Z6847 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4068 u93 93),(R Z7050 u47 47),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5165 u84 84) u109 109),(R (R (R Z7751 u28 28) u47 47) u99 99),Z940⟩,⟨(R u98 Z1957 98),(R Z5739 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2950 121),Z6382,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R (R Z4458 u56 56) u120 120),Z7236,Z293⟩,⟨(R u7 Z1141 7),(R Z5299 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2177 98),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3206 126),(R Z6564 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,(R (R Z4722 u56 56) u120 120),(R Z7412 u80 80),Z440⟩,⟨(R u76 Z1439 76),(R (R Z5517 u93 93) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6002 u99 99),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3475,Z6747,Z3475,Z3475⟩⟩,⟨⟨Z696,(R (R (R Z5033 u56 56) u109 109) u120 120),Z7583,Z696⟩,⟨(R u98 Z1758 98),(R (R Z5649 u117 117) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2668,Z6184,Z2668,Z2668⟩,⟨Z3719,Z6885,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u84 84),(R Z7100 u99 99),(R u1 Z43 1)⟩,⟨Z989,(R (R Z5192 u84 84) u127 127),Z7782,Z989⟩,⟨(R u71 Z2012 71),(R (R Z5760 u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6422 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4542 u56 56) u120 120),(R Z7273 u99 99),(R u71 Z320 71)⟩,⟨Z1177,(R (R Z5338 u90 90) u93 93),Z1177,Z1177⟩,⟨Z2253,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2253,Z2253⟩,⟨Z3319,(R Z6636 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),(R Z4942 u90 90),(R (R Z7448 u28 28) u80 80),(R Z515 u12 12)⟩,⟨Z1562,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1562,Z1562⟩,⟨(R u57 Z2512 57),Z6031,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R (R Z6783 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5065 u84 84) u109 109),Z7623,(R u71 Z746 71)⟩,⟨Z1790,(R (R Z5672 u107 107) u109 109),Z1790,Z1790⟩,⟨(R (R Z2714 u84 84) u120 120),Z6244,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z6914 u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4258 u90 90) u93 93),Z7163,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5248,(R Z7829 u99 99),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2058,(R (R Z5780 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6472,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4596 u107 107),(R Z7293 u80 80),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5374 u90 90) u109 109),Z1235,Z1235⟩,⟨(R Z2319 u47 47),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3359,(R Z6678 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4990 u127 127),(R Z7485 u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1634,(R (R Z5577 u93 93) u117 117),Z1634,Z1634⟩,⟨(R u98 Z2589 98),Z6078,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3610,Z6814,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5113 u84 84) u93 93),Z7676,(R u1 Z817 1)⟩,⟨(R u98 Z1856 98),(R (R Z5699 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2789 62),(R Z6304 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,Z6957,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R Z7006 u47 47),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5149 u84 84) u109 109),Z7723,Z882⟩,⟨(R Z1920 u117 117),(R (R Z5724 u107 107) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2938 57),Z6356,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4391 u93 93) u109 109),Z7204,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5279 u107 107),Z1121,Z1121⟩,⟨Z2136,(R Z5805 u107 107),Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z6532,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4684 u56 56) u120 120),(R (R Z7380 u47 47) u99 99),(R u1 Z398 1)⟩,⟨(R u91 Z1381 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5972 u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3428,(R Z6728 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z652,(R (R Z5018 u56 56) u120 120),(R Z7529 u28 28),Z652⟩,⟨(R u98 Z1741 98),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2644,(R Z6144 u99 99),Z2644,Z2644⟩,⟨Z3689,(R (R Z6866 u47 47) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4094,Z7064,(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R (R Z5170 u84 84) u109 109),(R Z7757 u28 28),(R u91 Z958 91)⟩,⟨Z1966,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2954 121),(R Z6392 u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,Z4472,Z7244,Z297⟩,⟨(R u7 Z1148 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2204,Z2204⟩,⟨(R u126 Z3210 126),(R Z6576 u99 99),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z460,(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7420 u47 47) u80 80),Z460⟩,⟨Z1464,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1464,Z1464⟩,⟨Z2485,Z6010,Z2485,Z2485⟩,⟨Z3500,Z6753,Z3500,Z3500⟩⟩,⟨⟨(R Z702 u80 80),Z5045,(R (R Z7590 u28 28) u99 99),(R Z702 u80 80)⟩,⟨(R u98 Z1762 98),Z5653,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2675,(R Z6194 u28 28),Z2675,Z2675⟩,⟨Z3735,Z6889,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4171 u84 84),Z7126,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1032,(R (R Z5204 u90 90) u117 117),Z7790,Z1032⟩,⟨(R u71 Z2023 71),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6430,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4559 u109 109),Z7278,(R u71 Z325 71)⟩,⟨Z1203,(R (R Z5354 u90 90) u107 107),Z1203,Z1203⟩,⟨(R Z2264 u12 12),(R Z5852 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3324,(R Z6646 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4948 u90 90) u117 117),(R Z7457 u80 80),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1574 u27 27),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2541 121),(R Z6044 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R (R Z6790 u47 47) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5070 u56 56) u84 84) u120 120),Z7628,(R Z754 u80 80)⟩,⟨Z1824,(R (R Z5679 u107 107) u127 127),Z1824,Z1824⟩,⟨(R (R Z2718 u84 84) u120 120),Z6260,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3789,Z6927,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4278 u90 90) u107 107),Z7168,Z157⟩,⟨Z1082,Z5256,(R Z7837 u47 47),Z1082⟩,⟨Z2074,(R (R Z5785 u117 117) u127 127),Z2074,Z2074⟩,⟨(R (R Z3094 u28 28) u64 64),Z6486,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7302 u80 80),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5380 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2351 62),Z5898,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6688,Z3380,Z3380⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4998 u117 117),Z7496,(R (R u76 Z598 76) u80 80)⟩,⟨Z1650,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1650,Z1650⟩,⟨(R u98 Z2605 98),Z6088,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3615,(R Z6826 u47 47),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5119 u84 84) u109 109),(R Z7688 u28 28),(R u65 Z840 65)⟩,⟨(R u98 Z1860 98),(R (R Z5705 u56 56) u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u126 Z2816 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R Z6968 u47 47),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,Z7022,(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),Z7728,(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2942 57),(R Z6362 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z269,(R (R Z4408 u93 93) u117 117),(R Z7212 u47 47),Z269⟩,⟨Z1126,(R (R Z5284 u107 107) u127 127),Z1126,Z1126⟩,⟨Z2159,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2159,Z2159⟩,⟨(R u126 Z3198 126),(R Z6548 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4700 u56 56) u120 120),(R Z7392 u47 47),(R u65 Z421 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5980,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3445,Z6735,Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z5022 u107 107),(R (R Z7549 u47 47) u99 99),Z663⟩,⟨(R u98 Z1749 98),(R Z5634 u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2657,(R Z6160 u47 47),Z2657,Z2657⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R (R Z7075 u80 80) u99 99),(R u65 Z33 65)⟩,⟨Z973,(R Z5176 u84 84),(R Z7761 u28 28),Z973⟩,⟨Z1977,(R Z5752 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4490,(R Z7252 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5308 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2214 u47 47),(R (R Z5833 u109 109) u117 117),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6588,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4912 u84 84) u107 107),(R Z7432 u80 80),(R u76 Z470 76)⟩,⟨(R Z1472 u30 30),(R (R Z5538 u93 93) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2497,(R Z6018 u47 47),Z2497,Z2497⟩,⟨Z3506,(R Z6761 u47 47),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z7594 u28 28) u47 47),(R u7 Z707 7)⟩,⟨Z1768,(R Z5659 u117 117),Z1768,Z1768⟩,⟨Z2682,(R Z6208 u99 99),Z2682,Z2682⟩,⟨Z3741,(R Z6894 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7135 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R Z5222 u93 93),(R Z7819 u99 99),Z1046⟩,⟨Z2041,Z5769,Z2041,Z2041⟩,⟨(R u57 Z3019 57),Z6442,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4574 u117 117),Z7283,(R u71 Z329 71)⟩,⟨Z1210,(R Z5363 u90 90),Z1210,Z1210⟩,⟨(R u76 Z2286 76),(R (R Z5860 u56 56) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3328,Z6656,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4971 u93 93) u109 109),(R (R (R Z7471 u47 47) u80 80) u99 99),(R u76 Z576 76)⟩,⟨(R u91 Z1585 91),(R (R Z5561 u93 93) u109 109),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2556 u117 117),Z6056,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3566,Z6801,Z3566,Z3566⟩⟩,⟨⟨Z774,(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z7649 u28 28) u47 47),Z774⟩,⟨Z1828,(R Z5689 u117 117),Z1828,Z1828⟩,⟨Z2732,Z6276,Z2732,Z2732⟩,⟨Z3803,(R (R Z6936 u28 28) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4294 u90 90),Z7179,(R Z166 u12 12)⟩,⟨Z1103,Z5261,Z7842,Z1103⟩,⟨(R Z2080 u120 120),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3117,Z6498,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4634 u109 109) u117 117),(R Z7325 u99 99),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),Z5918,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z6700,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z5004 u109 109),Z7508,Z609⟩,⟨(R Z1656 u80 80),(R Z5589 u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2619,Z6100,Z2619,Z2619⟩,⟨Z3642,Z6835,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),(R Z5128 u84 84),(R Z7693 u28 28),(R u65 Z849 65)⟩,⟨(R Z1869 u99 99),Z5711,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2837,(R Z6326 u80 80),Z2837,Z2837⟩,⟨Z3862,Z6980,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3939 u107 107),(R Z7031 u47 47),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z7738 u28 28) u47 47),(R Z915 u90 90)⟩,⟨(R Z1949 u34 34),(R Z5734 u117 117),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2946 57),(R Z6374 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,(R Z4416 u93 93),Z7223,Z288⟩,⟨(R u7 Z1132 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2164 98),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u126 Z3202 126),(R Z6556 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R (R Z7401 u28 28) u80 80),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z5510 u93 93),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2469,(R Z5990 u28 28),Z2469,Z2469⟩,⟨Z3469,(R Z6741 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z684,(R Z5027 u107 107),Z7566,Z684⟩,⟨(R u98 Z1754 98),(R (R Z5644 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2663 u99 99),Z6172,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3713,Z6879,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4136 u84 84) u93 93),(R Z7085 u28 28),(R u1 Z37 1)⟩,⟨Z980,(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z7767 u28 28) u47 47),Z980⟩,⟨(R u7 Z1990 7),(R Z5756 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6410 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4502 u56 56) u120 120),(R Z7258 u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5312 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R Z5839 u117 117),Z2245,Z2245⟩,⟨(R u126 Z3306 126),Z6600,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4924,(R Z7440 u80 80),(R u76 Z481 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5542 u93 93) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2505 u80 80),Z6026,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3521,(R Z6772 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5059 u84 84) u93 93),(R Z7613 u99 99),(R u7 Z719 7)⟩,⟨Z1779,Z5665,Z1779,Z1779⟩,⟨Z2694,Z6228,Z2694,Z2694⟩,⟨Z3762,(R Z6898 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4208,(R Z7154 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5233 u93 93),(R (R Z7824 u47 47) u99 99),(R Z1070 u93 93)⟩,⟨(R Z2053 u56 56),(R Z5775 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3030 57),Z6452,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4586 u127 127),Z7288,(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5369 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2304,(R (R Z5866 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3352,(R Z6664 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z586 76),(R Z4983 u109 109),(R Z7479 u80 80),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,(R Z6064 u28 28),Z2582,Z2582⟩,⟨Z3589,Z6809,Z3589,Z3589⟩⟩,⟨⟨Z782,(R (R (R Z5107 u84 84) u93 93) u109 109),(R Z7669 u99 99),Z782⟩,⟨Z1838,Z5693,Z1838,Z1838⟩,⟨Z2772,Z6292,Z2772,Z2772⟩,⟨Z3824,(R (R Z6943 u47 47) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4310 u90 90) u127 127),Z7186,Z194⟩,⟨Z1107,Z5266,(R Z7852 u47 47),Z1107⟩,⟨(R u57 Z2086 57),(R Z5796 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3121,Z6510,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z367 71),(R Z4642 u109 109),(R Z7346 u99 99),(R u71 Z367 71)⟩,⟨(R u91 Z1369 91),(R (R Z5391 u90 90) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2367 62),Z5954,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,Z6710,Z3413,Z3413⟩⟩,⟨⟨Z620,(R Z5008 u117 117),(R Z7515 u99 99),Z620⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z6116,Z2629,Z2629⟩,⟨Z3649,(R Z6843 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),(R Z5138 u84 84),Z7700,(R u65 Z856 65)⟩,⟨Z1885,Z5715,Z1885,Z1885⟩,⟨(R Z2848 u56 56),(R Z6334 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,Z6988,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R (R Z6998 u28 28) u47 47),(R u1 Z5 1)⟩,⟨Z875,(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z7716 u99 99),Z875⟩,⟨Z1897,(R (R Z5721 u107 107) u117 117),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6348 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4384 u93 93),(R Z7197 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R (R Z5274 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6524 u47 47),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4663 u56 56) u120 120),(R Z7360 u28 28),(R u1 Z392 1)⟩,⟨(R u91 Z1376 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2391 126),Z5964,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z6718,Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5014,(R (R Z7524 u28 28) u99 99),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R Z5616 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6128,Z2637,Z2637⟩,⟨Z3668,(R Z6853 u47 47),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4076,(R Z7058 u28 28),(R u65 Z26 65)⟩,⟨(R Z941 u27 27),(R (R Z5167 u84 84) u109 109),(R (R Z7752 u28 28) u99 99),(R Z941 u27 27)⟩,⟨(R u98 Z1961 98),(R (R Z5740 u56 56) u120 120),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2951 121),Z6384,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R (R Z4459 u56 56) u120 120),(R Z7238 u28 28),Z294⟩,⟨(R u7 Z1143 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2180 98),(R Z5821 u109 109),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3207 126),(R Z6566 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z446,(R (R Z4723 u56 56) u120 120),(R (R Z7413 u28 28) u80 80),Z446⟩,⟨Z1458,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1458,Z1458⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6004 u99 99),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3489,(R Z6749 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z699 u80 80),Z5036,Z7584,(R Z699 u80 80)⟩,⟨(R u98 Z1759 98),(R (R Z5650 u56 56) u120 120),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2669,Z6188,Z2669,Z2669⟩,⟨Z3722,(R Z6886 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4150 u84 84),Z7102,(R u65 Z62 65)⟩,⟨(R Z992 u28 28),(R Z5197 u90 90),Z7783,(R Z992 u28 28)⟩,⟨(R u71 Z2013 71),(R Z5761 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6424 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R Z7274 u99 99),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5348 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2254,(R (R Z5849 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3321,(R Z6638 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4943 u90 90) u107 107),(R (R Z7449 u28 28) u80 80),(R (R Z517 u12 12) u27 27)⟩,⟨Z1563,(R Z5549 u93 93),Z1563,Z1563⟩,⟨(R u57 Z2518 57),Z6032,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R (R Z6786 u80 80) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R Z5066 u84 84),(R Z7624 u47 47),(R u71 Z748 71)⟩,⟨Z1791,(R (R Z5676 u107 107) u117 117),Z1791,Z1791⟩,⟨(R (R Z2715 u84 84) u120 120),Z6248,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,Z6920,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4260 u90 90) u93 93),(R Z7164 u47 47),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5252,(R (R Z7830 u47 47) u99 99),Z1076⟩,⟨Z2061,(R Z5782 u127 127),Z2061,Z2061⟩,⟨Z3071,Z6476,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R Z4598 u107 107),(R (R Z7297 u28 28) u80 80),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5375 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,(R (R Z5871 u117 117) u127 127),Z2320,Z2320⟩,⟨Z3372,(R Z6680 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4991,Z7490,(R (R u76 Z594 76) u80 80)⟩,⟨Z1637,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1637,Z1637⟩,⟨(R u98 Z2596 98),Z6080,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3611,(R Z6815 u47 47),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5114 u84 84) u93 93) u127 127),Z7683,(R u1 Z823 1)⟩,⟨(R u98 Z1857 98),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2790 62),(R Z6306 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,(R Z6961 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z7017 u99 99),(R u1 Z13 1)⟩,⟨Z887,(R Z5150 u84 84),Z7725,Z887⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5725 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6358,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R (R Z4392 u93 93) u109 109),(R Z7205 u28 28),Z247⟩,⟨Z1123,(R Z5280 u107 107),Z1123,Z1123⟩,⟨Z2143,(R (R Z5806 u107 107) u127 127),Z2143,Z2143⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6536 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4690 u127 127),(R Z7381 u99 99),(R u1 Z402 1)⟩,⟨(R u91 Z1384 91),(R (R Z5411 u90 90) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2449 u107 107) u109 109),Z5974,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3430,Z6731,Z3430,Z3430⟩⟩,⟨⟨Z653,Z5019,(R Z7530 u28 28),Z653⟩,⟨(R u98 Z1743 98),(R Z5623 u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2646,Z6148,Z2646,Z2646⟩,⟨Z3690,(R Z6867 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,(R Z7065 u47 47),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z7758 u28 28),(R u91 Z961 91)⟩,⟨(R u98 Z1968 98),(R Z5748 u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2955 121),Z6394,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R Z4478 u107 107),(R Z7245 u47 47),Z298⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,(R (R Z5828 u109 109) u117 117),Z2209,Z2209⟩,⟨Z3229,Z6580,Z3229,Z3229⟩⟩,⟨⟨(R Z461 u12 12),(R Z4730 u127 127),(R Z7421 u80 80),(R Z461 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5534 u93 93) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2486,Z6012,Z2486,Z2486⟩,⟨Z3501,(R Z6754 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z5047 u117 117),(R Z7591 u28 28),Z703⟩,⟨(R u98 Z1763 98),(R Z5654 u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2676,(R Z6196 u28 28),Z2676,Z2676⟩,⟨Z3737,Z6890,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4176 u84 84) u117 117),(R (R Z7130 u28 28) u99 99),(R u65 Z66 65)⟩,⟨Z1038,(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z7791 u47 47),Z1038⟩,⟨(R Z2024 u99 99),(R Z5766 u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6432,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,Z7279,(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z5356 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2281 76),(R (R Z5854 u56 56) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3325,(R Z6650 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4950 u90 90),(R Z7459 u80 80),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1578 u27 27),(R (R Z5557 u93 93) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2542 121),Z6046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,(R Z6791 u80 80),Z3551,Z3551⟩⟩,⟨⟨Z761,(R Z5071 u84 84),(R Z7633 u28 28),Z761⟩,⟨Z1825,(R (R Z5683 u109 109) u117 117),Z1825,Z1825⟩,⟨Z2720,(R Z6266 u99 99),Z2720,Z2720⟩,⟨Z3795,Z6928,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4279 u90 90) u107 107),(R Z7170 u47 47),(R Z162 u12 12)⟩,⟨Z1083,(R Z5257 u127 127),Z7838,Z1083⟩,⟨(R Z2077 u120 120),(R (R Z5786 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6488,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4614 u107 107),(R Z7303 u80 80),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5381 u90 90) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2354 62),Z5899,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6690 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R Z4999 u56 56) u120 120),Z7497,Z599⟩,⟨(R Z1653 u80 80),(R (R (R Z5584 u56 56) u93 93) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2608,(R Z6092 u47 47),Z2608,Z2608⟩,⟨Z3616,(R Z6829 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R Z5120 u84 84),(R (R Z7690 u28 28) u99 99),(R u65 Z843 65)⟩,⟨Z1861,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1861,Z1861⟩,⟨(R u126 Z2818 126),(R Z6316 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R Z6972 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7027,(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5158 u84 84) u107 107),Z7729,(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,(R Z5730 u109 109),Z1927,Z1927⟩,⟨(R u57 Z2943 57),(R Z6364 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z270,(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7217 u28 28),Z270⟩,⟨Z1127,(R Z5285 u109 109),Z1127,Z1127⟩,⟨(R Z2160 u34 34),(R (R Z5812 u107 107) u117 117),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u126 Z3199 126),(R Z6550 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4702,Z7393,(R u65 Z422 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z5984,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3447,Z6737,Z3447,Z3447⟩⟩,⟨⟨(R Z675 u30 30),(R Z5023 u107 107),Z7557,(R Z675 u30 30)⟩,⟨(R u98 Z1750 98),Z5636,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2660 u99 99),Z6162,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3707,(R Z6875 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4121 u84 84),(R Z7077 u80 80),(R u65 Z34 65)⟩,⟨Z974,(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z7763 u28 28) u47 47),Z974⟩,⟨(R u7 Z1981 7),(R (R Z5753 u107 107) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6406,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4494,(R (R Z7254 u28 28) u47 47),(R u7 Z311 7)⟩,⟨(R u71 Z1165 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2242,Z2242⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6592 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4913 u84 84) u109 109),(R (R Z7434 u28 28) u80 80),Z473⟩,⟨(R u126 Z1541 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2502 u80 80),(R Z6020 u47 47),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3512,Z6762,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5053 u117 117) u127 127),(R Z7595 u28 28),(R u7 Z710 7)⟩,⟨Z1770,(R (R Z5660 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2686,Z6212,Z2686,Z2686⟩,⟨Z3756,Z6895,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7140,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1047,(R (R Z5227 u93 93) u109 109),(R Z7821 u99 99),Z1047⟩,⟨Z2045,(R (R Z5771 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u57 Z3020 57),Z6444,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4578 u56 56) u120 120),(R Z7284 u47 47),(R u71 Z330 71)⟩,⟨Z1222,(R (R Z5364 u90 90) u107 107),Z1222,Z1222⟩,⟨(R u76 Z2287 76),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3337,Z6658,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z580 76),(R Z4972 u93 93),(R (R Z7472 u80 80) u99 99),(R u76 Z580 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3568,Z6802,Z3568,Z3568⟩⟩,⟨⟨Z778,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z7650 u28 28),Z778⟩,⟨Z1835,(R (R Z5690 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2735,Z6280,Z2735,Z2735⟩,⟨Z3806,(R (R Z6939 u80 80) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7181 u99 99),(R u76 Z178 76)⟩,⟨Z1104,Z5262,(R Z7843 u47 47),Z1104⟩,⟨(R Z2081 u120 120),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3118,Z6500,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4637 u56 56) u109 109) u120 120),Z7327,(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2362 62),Z5930,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z6702 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z612,Z5005,Z7510,Z612⟩,⟨(R Z1657 u80 80),Z5591,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2620,Z6108,Z2620,Z2620⟩,⟨Z3644,(R Z6839 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5129 u84 84) u107 107),(R (R Z7694 u28 28) u47 47),(R u65 Z851 65)⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨Z2839,(R Z6328 u80 80),Z2839,Z2839⟩,⟨Z3863,(R Z6982 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,Z7032,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z7739 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1950 u34 34),(R (R Z5735 u56 56) u120 120),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2947 57),(R Z6376 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R (R Z4418 u93 93) u127 127),(R Z7224 u47 47),Z289⟩,⟨(R u7 Z1135 7),(R Z5290 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2167 98),(R (R Z5816 u107 107) u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3203 126),(R (R Z6558 u28 28) u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7402 u80 80),(R u65 Z430 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5511 u93 93),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2472,(R Z5992 u28 28),Z2472,Z2472⟩,⟨Z3470,Z6743,Z3470,Z3470⟩⟩,⟨⟨Z686,(R Z5030 u109 109),(R Z7568 u28 28),Z686⟩,⟨(R u98 Z1755 98),(R Z5646 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2664 u99 99),(R Z6176 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3715,(R Z6881 u47 47),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u84 84),(R Z7088 u99 99),(R u1 Z38 1)⟩,⟨Z982,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z7768 u28 28),Z982⟩,⟨(R u7 Z1993 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6411 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4506,Z7260,(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5330 u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2247,(R (R Z5840 u56 56) u120 120),Z2247,Z2247⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6630 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4934 u56 56) u120 120),(R Z7442 u80 80),(R Z491 u90 90)⟩,⟨Z1553,(R (R Z5543 u93 93) u109 109),Z1553,Z1553⟩,⟨(R Z2506 u80 80),Z6028,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3522,(R Z6779 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z5060 u84 84),(R Z7614 u99 99),(R u7 Z722 7)⟩,⟨Z1782,(R Z5668 u117 117),Z1782,Z1782⟩,⟨Z2695,Z6232,Z2695,Z2695⟩,⟨Z3763,Z6899,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4244 u56 56) u120 120),(R (R Z7155 u47 47) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5243 u117 117),(R Z7825 u99 99),(R Z1072 u117 117)⟩,⟨(R Z2054 u56 56),(R (R Z5776 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3032 57),(R Z6456 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R (R Z4590 u107 107) u109 109),Z7289,Z334⟩,⟨(R Z1232 u120 120),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2313,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2313,Z2313⟩,⟨Z3353,Z6666,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z587 76),(R Z4987 u117 117),(R Z7481 u80 80),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u34 34),Z6068,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3591,(R Z6811 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5110 u84 84) u93 93),(R Z7671 u99 99),(R Z783 u12 12)⟩,⟨(R Z1839 u34 34),(R Z5694 u117 117),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u62 Z2777 62),(R Z6294 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,Z6948,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4375 u93 93),(R Z7190 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5267 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5797 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,Z6512,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z370 71),(R Z4644 u109 109),Z7349,(R u71 Z370 71)⟩,⟨(R u91 Z1372 91),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2368 62),Z5956,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,Z6712,Z3415,Z3415⟩⟩,⟨⟨Z623,(R (R Z5009 u56 56) u120 120),Z7516,Z623⟩,⟨(R u1 Z1674 1),(R (R Z5605 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,Z6118,Z2630,Z2630⟩,⟨Z3651,(R Z6844 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z859,(R (R Z5139 u84 84) u107 107),Z7701,Z859⟩,⟨Z1888,(R Z5716 u127 127),Z1888,Z1888⟩,⟨(R Z2850 u56 56),(R (R Z6338 u47 47) u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3873,(R Z6989 u47 47),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R Z6999 u28 28),(R u1 Z6 1)⟩,⟨Z877,(R Z5146 u84 84),Z7718,Z877⟩,⟨Z1898,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),Z6350,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4386 u93 93) u107 107),(R Z7198 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5275,Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R (R Z5803 u107 107) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z6526,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4666,(R Z7377 u99 99),(R u1 Z395 1)⟩,⟨(R u91 Z1378 91),(R Z5406 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2393 126),Z5968,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,(R Z6721 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5016,(R Z7526 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),(R Z5618 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z6136,Z2640,Z2640⟩,⟨Z3675,(R Z6864 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4082,(R Z7061 u99 99),(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z7753 u28 28) u99 99),(R Z942 u27 27)⟩,⟨(R u98 Z1962 98),(R Z5742 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2952 121),Z6386,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,Z4461,(R Z7241 u99 99),Z295⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R (R Z5822 u109 109) u127 127),Z2185,Z2185⟩,⟨(R u126 Z3208 126),(R Z6568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z450,(R (R Z4724 u56 56) u120 120),(R (R Z7416 u80 80) u99 99),Z450⟩,⟨Z1459,(R Z5519 u93 93),Z1459,Z1459⟩,⟨Z2481,Z6006,Z2481,Z2481⟩,⟨Z3495,Z6750,Z3495,Z3495⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5039 u56 56) u120 120),Z7586,(R Z700 u80 80)⟩,⟨(R u98 Z1760 98),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2670,Z6190,Z2670,Z2670⟩,⟨Z3729,Z6887,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u84 84) u107 107),(R Z7104 u47 47),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),(R (R Z5199 u90 90) u107 107),Z7785,(R Z996 u28 28)⟩,⟨(R u71 Z2018 71),(R Z5762 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6426,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4554 u107 107),(R (R Z7275 u47 47) u99 99),(R u71 Z322 71)⟩,⟨Z1187,(R Z5350 u90 90),Z1187,Z1187⟩,⟨Z2256,(R (R Z5850 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3322,(R (R Z6642 u47 47) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4944 u90 90) u109 109),(R (R (R Z7450 u28 28) u47 47) u80 80),(R (R Z518 u12 12) u27 27)⟩,⟨Z1568,(R (R Z5550 u93 93) u127 127),Z1568,Z1568⟩,⟨(R u57 Z2525 57),Z6036,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3547,(R Z6787 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),Z7625,(R u71 Z749 71)⟩,⟨Z1818,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1818,Z1818⟩,⟨(R Z2716 u84 84),Z6252,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,(R Z6922 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4267 u90 90),Z7165,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5254 u117 117),(R Z7832 u99 99),Z1077⟩,⟨Z2067,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨(R Z3092 u64 64),Z6480,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4602 u107 107),(R Z7298 u80 80),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R Z5376 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2321 u47 47),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3373,Z6682,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4993 u107 107),(R Z7491 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨Z1641,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1641,Z1641⟩,⟨(R u98 Z2598 98),Z6084,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3613,Z6816,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z828 1),(R Z5115 u84 84),Z7684,(R u1 Z828 1)⟩,⟨(R u98 Z1858 98),(R Z5703 u117 117),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 Z2792 62),(R Z6308 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3840,(R Z6964 u99 99),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R (R Z7019 u47 47) u99 99),(R u1 Z14 1)⟩,⟨Z897,(R Z5152 u84 84),Z7726,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5726 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6359,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R (R Z4405 u93 93) u117 117),Z7210,Z267⟩,⟨Z1124,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1124,Z1124⟩,⟨Z2149,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2149,Z2149⟩,⟨(R u126 Z3195 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4698 u56 56) u120 120),Z7383,(R u65 Z415 65)⟩,⟨(R u91 Z1386 91),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5976,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3441,(R Z6733 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z654,(R Z5020 u127 127),(R Z7547 u99 99),Z654⟩,⟨(R u98 Z1744 98),(R (R Z5628 u109 109) u117 117),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2648,Z6152,Z2648,Z2648⟩,⟨Z3691,Z6869,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4110 u56 56) u120 120),Z7066,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z7759 u28 28),(R Z966 u84 84)⟩,⟨(R u98 Z1969 98),(R (R Z5750 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2956 121),Z6398,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4483 u109 109),Z7246,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5306 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u47 47),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6584,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4910 u84 84),(R (R Z7427 u80 80) u99 99),(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5535 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2488,Z6014,Z2488,Z2488⟩,⟨Z3503,(R Z6757 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5048 u56 56) u120 120),(R Z7592 u28 28),(R Z704 u80 80)⟩,⟨(R u98 Z1764 98),(R Z5655 u109 109),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2680,Z6200,Z2680,Z2680⟩,⟨Z3738,(R Z6891 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7132 u28 28),(R u65 Z67 65)⟩,⟨Z1041,(R Z5206 u90 90),Z7792,Z1041⟩,⟨Z2030,(R (R Z5767 u109 109) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6434,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4566,(R Z7280 u47 47),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R (R Z5359 u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2283 76),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3326,(R Z6652 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z574 76),(R Z4966 u93 93),(R (R Z7469 u80 80) u99 99),(R u76 Z574 76)⟩,⟨(R Z1579 u27 27),(R (R Z5559 u93 93) u109 109),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2547 121),Z6048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z6792 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z762,(R (R Z5072 u84 84) u127 127),Z7639,Z762⟩,⟨Z1826,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1826,Z1826⟩,⟨Z2723,(R Z6268 u99 99),Z2723,Z2723⟩,⟨Z3799,(R Z6933 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4282 u90 90) u109 109),Z7172,(R Z163 u12 12)⟩,⟨Z1088,Z5258,Z7839,Z1088⟩,⟨Z2078,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨Z3114,Z6492,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4618 u107 107) u127 127),Z7309,(R u7 Z343 7)⟩,⟨Z1296,(R (R Z5383 u90 90) u107 107),Z1296,Z1296⟩,⟨(R u62 Z2356 62),Z5902,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,Z6694,Z3384,Z3384⟩⟩,⟨⟨Z605,Z5002,Z7501,Z605⟩,⟨Z1654,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1654,Z1654⟩,⟨Z2613,Z6094,Z2613,Z2613⟩,⟨Z3619,(R Z6832 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z7691 u28 28),(R u65 Z845 65)⟩,⟨Z1863,(R Z5709 u109 109),Z1863,Z1863⟩,⟨Z2825,(R (R Z6322 u80 80) u99 99),Z2825,Z2825⟩,⟨Z3860,Z6976,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3903 u84 84),(R Z7028 u47 47),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5159 u84 84) u107 107),Z7732,(R Z913 u84 84)⟩,⟨Z1928,(R (R Z5731 u109 109) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6366,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z271,(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7220 u99 99),Z271⟩,⟨Z1128,(R Z5286 u109 109),Z1128,Z1128⟩,⟨(R Z2161 u34 34),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 Z3200 126),(R Z6552 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4706 u127 127),(R Z7398 u80 80),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2454,Z5986,Z2454,Z2454⟩,⟨Z3454,(R Z6738 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5025 u107 107) u117 117),Z7559,(R Z678 u30 30)⟩,⟨(R u98 Z1752 98),(R Z5639 u117 117),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2661,Z6164,Z2661,Z2661⟩,⟨Z3708,Z6876,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),(R Z7078 u80 80),Z35⟩,⟨Z976,(R Z5181 u84 84),(R Z7764 u28 28),Z976⟩,⟨(R u7 Z1984 7),(R Z5754 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6408,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4498 u117 117),(R Z7255 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2243,Z2243⟩,⟨(R u126 Z3302 126),Z6594,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z7437 u80 80) u99 99),(R u76 Z477 76)⟩,⟨(R u126 Z1542 126),(R Z5540 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2503 u80 80),Z6022,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3517,(R Z6764 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5054 u56 56) u120 120),(R Z7596 u28 28),(R u7 Z713 7)⟩,⟨Z1771,(R Z5663 u107 107),Z1771,Z1771⟩,⟨(R Z2689 u56 56),(R Z6224 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3759,Z6896,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4182 u84 84),Z7143,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1049,(R (R Z5231 u93 93) u117 117),(R Z7822 u99 99),Z1049⟩,⟨Z2048,Z5772,Z2048,Z2048⟩,⟨(R u57 Z3021 57),Z6446,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4580 u56 56) u120 120),Z7285,(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R Z5365 u90 90) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2288 76),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3341,Z6660,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4975 u93 93) u117 117),(R Z7474 u80 80),(R u76 Z581 76)⟩,⟨Z1606,(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),Z1606,Z1606⟩,⟨Z2567,Z6060,Z2567,Z2567⟩,⟨Z3569,Z6807,Z3569,Z3569⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5086 u84 84) u90 90),Z7655,(R Z779 u12 12)⟩,⟨Z1836,Z5691,Z1836,Z1836⟩,⟨Z2740,(R Z6284 u47 47),Z2740,Z2740⟩,⟨Z3821,(R Z6941 u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7183,(R u76 Z185 76)⟩,⟨Z1105,(R Z5264 u117 117),Z7844,Z1105⟩,⟨(R Z2082 u120 120),(R (R Z5794 u107 107) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3119,(R Z6506 u99 99),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4639 u56 56) u109 109) u120 120),Z7328,(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z5942 u47 47),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,(R Z6704 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z615,Z5006,(R Z7512 u28 28),Z615⟩,⟨(R Z1658 u80 80),(R Z5594 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2623,(R Z6112 u80 80),Z2623,Z2623⟩,⟨Z3645,(R (R Z6841 u28 28) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),(R Z5133 u84 84),(R Z7695 u28 28),(R u65 Z853 65)⟩,⟨Z1876,(R Z5713 u117 117),Z1876,Z1876⟩,⟨Z2840,(R Z6330 u80 80),Z2840,Z2840⟩,⟨Z3864,(R Z6985 u99 99),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R Z7046 u99 99),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5163 u84 84) u107 107),(R (R Z7749 u28 28) u99 99),Z917⟩,⟨(R u98 Z1951 98),Z5736,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2948 57),Z6378,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z290,(R Z4434 u107 107),(R Z7231 u99 99),Z290⟩,⟨(R u7 Z1137 7),(R Z5294 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2171 98),(R Z5817 u109 109),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3204 126),(R (R Z6560 u28 28) u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4716 u117 117),(R (R Z7404 u80 80) u99 99),(R u65 Z431 65)⟩,⟨(R u91 Z1427 91),(R (R Z5512 u93 93) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5994,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3471,(R Z6745 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z687,(R Z5031 u109 109),(R Z7578 u28 28),Z687⟩,⟨(R u98 Z1756 98),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2665 u99 99),Z6178,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,(R Z6882 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),Z7090,(R u1 Z40 1)⟩,⟨Z983,(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z7777 u99 99),Z983⟩,⟨(R u7 Z1996 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z6412 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4510 u127 127),Z7261,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,Z5841,Z2248,Z2248⟩,⟨Z3317,(R Z6632 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z493,Z4935,(R (R (R Z7446 u28 28) u80 80) u99 99),Z493⟩,⟨Z1555,(R Z5544 u93 93),Z1555,Z1555⟩,⟨Z2507,Z6029,Z2507,Z2507⟩,⟨Z3524,(R Z6780 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R (R Z7615 u47 47) u99 99),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5669 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2700,(R Z6236 u80 80),Z2700,Z2700⟩,⟨Z3776,Z6900,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R Z7156 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5244 u56 56) u120 120),(R (R Z7827 u47 47) u99 99),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),Z5777,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),Z6460,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4591 u107 107) u109 109),(R Z7290 u47 47),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2316 u47 47),(R Z5868 u127 127),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3355,Z6670,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4988 u56 56) u120 120),(R (R Z7483 u47 47) u80 80),(R u76 Z588 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5573 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u34 34),(R Z6074 u99 99),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3595,Z6812,Z3595,Z3595⟩⟩,⟨⟨Z811,(R (R (R Z5111 u84 84) u93 93) u117 117),Z7673,Z811⟩,⟨Z1843,(R (R Z5695 u56 56) u120 120),Z1843,Z1843⟩,⟨(R u62 Z2780 62),(R Z6296 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R Z6949 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4376 u93 93),(R Z7191 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z5268 u107 107),Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6514,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4646 u109 109) u127 127),(R (R Z7355 u28 28) u99 99),(R Z386 u80 80)⟩,⟨(R u91 Z1373 91),(R (R Z5395 u90 90) u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2386 126),Z5957,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,Z6713,Z3417,Z3417⟩⟩,⟨⟨Z625,(R Z5011 u127 127),Z7517,Z625⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5606,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2632,Z6120,Z2632,Z2632⟩,⟨Z3656,(R (R Z6845 u28 28) u47 47),Z3656,Z3656⟩⟩,⟨⟨Z864,(R (R Z5140 u84 84) u109 109),(R Z7713 u99 99),Z864⟩,⟨Z1893,(R (R Z5717 u107 107) u109 109),Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6340 u47 47) u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3874,Z6990,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,Z7004,(R u1 Z7 1)⟩,⟨Z879,(R (R Z5148 u84 84) u107 107),Z7721,Z879⟩,⟨(R Z1919 u109 109),(R Z5723 u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6352,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4390 u93 93) u109 109),(R (R Z7199 u47 47) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z5278 u107 107),Z1119,Z1119⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 Z3182 62),Z6530,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4682 u56 56) u120 120),(R Z7378 u99 99),(R u1 Z396 1)⟩,⟨(R u91 Z1379 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2394 126),(R Z5970 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,Z6726,Z3427,Z3427⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5017 u117 117),(R (R Z7528 u28 28) u47 47),(R (R Z651 u93 93) u109 109)⟩,⟨(R u98 Z1739 98),(R (R Z5621 u107 107) u117 117),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2643,(R Z6142 u99 99),Z2643,Z2643⟩,⟨Z3677,(R Z6865 u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4086 u107 107),Z7063,(R u65 Z28 65)⟩,⟨(R Z943 u27 27),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R (R Z7756 u28 28) u47 47),(R Z943 u27 27)⟩,⟨(R u98 Z1963 98),(R (R Z5744 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2953 121),(R Z6390 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,Z4462,Z7243,Z296⟩,⟨(R u7 Z1146 7),(R Z5302 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R (R Z5824 u109 109) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3209 126),(R Z6574 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7418 u80 80),Z459⟩,⟨Z1461,(R (R Z5528 u93 93) u117 117),Z1461,Z1461⟩,⟨Z2482,Z6008,Z2482,Z2482⟩,⟨Z3498,Z6751,Z3498,Z3498⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5044 u56 56) u120 120),(R Z7588 u28 28),(R Z701 u80 80)⟩,⟨(R u98 Z1761 98),(R Z5652 u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2674,Z6192,Z2674,Z2674⟩,⟨Z3733,Z6888,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u84 84),(R Z7118 u28 28),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5200 u90 90) u109 109),Z7787,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6428,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4555 u107 107),(R Z7276 u99 99),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5351 u90 90) u127 127),Z1193,Z1193⟩,⟨Z2259,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2259,Z2259⟩,⟨Z3323,(R (R Z6644 u47 47) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R Z519 u27 27),(R Z4945 u90 90),(R (R Z7451 u28 28) u80 80),(R Z519 u27 27)⟩,⟨Z1569,(R (R Z5552 u93 93) u107 107),Z1569,Z1569⟩,⟨(R u121 Z2535 121),Z6040,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z6788 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5069 u84 84) u117 117),(R Z7627 u47 47),(R u71 Z751 71)⟩,⟨Z1823,(R Z5678 u107 107),Z1823,Z1823⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6256 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,(R Z6925 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R Z4275 u90 90),Z7166,Z141⟩,⟨Z1079,(R (R Z5255 u56 56) u120 120),Z7835,Z1079⟩,⟨Z2071,(R Z5784 u117 117),Z2071,Z2071⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6484 u47 47),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R Z7300 u80 80) u99 99),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2348,Z5878,Z2348,Z2348⟩,⟨Z3375,Z6684,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4994 u109 109),(R Z7494 u99 99),(R (R u76 Z597 76) u80 80)⟩,⟨Z1643,(R (R Z5582 u93 93) u117 117),Z1643,Z1643⟩,⟨(R u98 Z2602 98),Z6086,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3614,(R Z6819 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5118 u84 84) u107 107),(R Z7685 u47 47),(R u1 Z830 1)⟩,⟨(R u98 Z1859 98),(R (R Z5704 u117 117) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u126 Z2815 126),(R (R Z6310 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,Z6966,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R Z7020 u99 99),(R u1 Z15 1)⟩,⟨Z909,(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z7727 u47 47),Z909⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5728 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z6360,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R (R Z4407 u93 93) u117 117),Z7211,Z268⟩,⟨Z1125,(R Z5283 u107 107),Z1125,Z1125⟩,⟨(R Z2157 u34 34),(R (R Z5810 u107 107) u127 127),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 Z3197 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4699 u56 56) u120 120),Z7388,(R u65 Z418 65)⟩,⟨(R u91 Z1388 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5978,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3443,Z6734,Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z5021 u107 107) u109 109),(R Z7548 u99 99),Z657⟩,⟨(R u98 Z1746 98),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2652,Z6154,Z2652,Z2652⟩,⟨Z3694,(R Z6871 u47 47),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R (R Z7072 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z971,(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z7760 u28 28) u47 47),Z971⟩,⟨Z1974,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4484 u109 109),(R (R Z7250 u28 28) u99 99),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u47 47),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3233 u64 64),Z6586,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4911 u84 84),(R Z7430 u80 80),(R u76 Z467 76)⟩,⟨(R Z1471 u30 30),(R Z5537 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2491,Z6016,Z2491,Z2491⟩,⟨Z3505,Z6759,Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z5050 u127 127),(R Z7593 u28 28),Z705⟩,⟨Z1767,Z5656,Z1767,Z1767⟩,⟨Z2681,(R Z6206 u99 99),Z2681,Z2681⟩,⟨Z3739,Z6892,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7134 u28 28) u47 47),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1044,(R (R Z5207 u90 90) u127 127),Z7793,Z1044⟩,⟨Z2035,Z5768,Z2035,Z2035⟩,⟨Z3018,(R Z6440 u47 47),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),Z4570,Z7281,(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),(R (R Z5859 u117 117) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3327,Z6654,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z575 76),(R Z4968 u93 93),(R (R Z7470 u80 80) u99 99),(R u76 Z575 76)⟩,⟨(R u91 Z1584 91),(R (R Z5560 u93 93) u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2548 121),Z6052,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z6796 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z773,(R (R Z5078 u84 84) u90 90),Z7641,Z773⟩,⟨Z1827,Z5687,Z1827,Z1827⟩,⟨Z2731,Z6272,Z2731,Z2731⟩,⟨Z3801,(R Z6935 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4283 u90 90) u109 109),(R Z7173 u80 80),Z164⟩,⟨(R Z1102 u30 30),(R Z5260 u109 109),(R Z7840 u47 47),(R Z1102 u30 30)⟩,⟨(R Z2079 u120 120),(R (R Z5790 u107 107) u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,(R Z6494 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z344 7),(R Z4630 u109 109),(R Z7322 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5384 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z5906,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z6696,Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z5003 u107 107),(R Z7502 u28 28),Z606⟩,⟨(R Z1655 u80 80),(R (R Z5586 u93 93) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2616,Z6095,Z2616,Z2616⟩,⟨Z3620,Z6834,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R Z5125 u84 84),(R Z7692 u28 28),(R u65 Z847 65)⟩,⟨Z1864,Z5710,Z1864,Z1864⟩,⟨Z2836,(R (R Z6324 u80 80) u99 99),Z2836,Z2836⟩,⟨Z3861,Z6978,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,Z7029,(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R Z7737 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨(R u57 Z2945 57),Z6368,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R Z4414 u93 93),Z7222,Z287⟩,⟨Z1129,(R (R Z5288 u109 109) u117 117),Z1129,Z1129⟩,⟨(R Z2162 u34 34),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u126 Z3201 126),(R Z6554 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z7400 u80 80),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2465,Z5988,Z2465,Z2465⟩,⟨Z3456,Z6739,Z3456,Z3456⟩⟩,⟨⟨Z683,(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z7561 u47 47),Z683⟩,⟨(R u98 Z1753 98),(R (R Z5640 u56 56) u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2662 u99 99),Z6168,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3710,(R Z6878 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R (R Z7079 u47 47) u80 80),(R u1 Z36 1)⟩,⟨Z977,(R (R Z5182 u84 84) u127 127),(R (R Z7766 u28 28) u47 47),Z977⟩,⟨(R u7 Z1987 7),(R Z5755 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6409 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4500 u117 117),(R Z7256 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2244,Z2244⟩,⟨(R u126 Z3303 126),Z6596,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4919 u84 84),(R Z7439 u80 80),(R u76 Z479 76)⟩,⟨(R u126 Z1546 126),(R (R Z5541 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u80 80),Z6024,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3519,(R Z6769 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z7602 u47 47),(R u7 Z716 7)⟩,⟨Z1773,(R Z5664 u109 109),Z1773,Z1773⟩,⟨(R Z2691 u56 56),Z6226,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3760,Z6897,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4186 u84 84) u127 127),(R Z7153 u99 99),Z88⟩,⟨Z1050,(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z7823 u99 99),Z1050⟩,⟨Z2052,(R Z5773 u127 127),Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6448,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4582,(R Z7287 u47 47),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2289 u107 107),(R (R Z5865 u117 117) u127 127),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3351,(R Z6662 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4976 u56 56) u93 93) u120 120),(R Z7475 u80 80),(R u76 Z582 76)⟩,⟨Z1614,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1614,Z1614⟩,⟨(R Z2581 u34 34),(R Z6062 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3570,(R Z6808 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5087 u84 84) u90 90) u127 127),Z7656,(R Z780 u12 12)⟩,⟨Z1837,(R Z5692 u127 127),Z1837,Z1837⟩,⟨Z2744,Z6288,Z2744,Z2744⟩,⟨Z3823,(R Z6942 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4306 u90 90),Z7184,(R Z190 u84 84)⟩,⟨Z1106,(R (R Z5265 u56 56) u120 120),(R Z7849 u47 47),Z1106⟩,⟨Z2083,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2083,Z2083⟩,⟨Z3120,(R Z6508 u99 99),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4640 u56 56) u109 109) u120 120),Z7341,(R u71 Z366 71)⟩,⟨(R u91 Z1368 91),(R (R Z5390 u90 90) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2365 62),Z5950,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z6708 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z618,Z5007,Z7513,Z618⟩,⟨Z1659,(R (R Z5595 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2625,Z6114,Z2625,Z2625⟩,⟨Z3647,(R Z6842 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z7696 u28 28),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z5714 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2842,(R Z6332 u80 80),Z2842,Z2842⟩,⟨Z3866,Z6987,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u90 90),Z7048,(R u65 Z23 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z7750 u28 28) u99 99),(R Z938 u27 27)⟩,⟨Z1954,(R Z5737 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6380,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,(R Z4455 u117 117),Z7233,Z291⟩,⟨(R u7 Z1139 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2173 98),(R (R Z5819 u109 109) u117 117),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u126 Z3205 126),(R Z6562 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R (R Z4718 u117 117) u127 127),(R Z7406 u80 80),Z436⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5513 u93 93) u109 109),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5996,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3472,Z6746,Z3472,Z3472⟩⟩,⟨⟨Z695,(R (R Z5032 u109 109) u117 117),(R Z7581 u99 99),Z695⟩,⟨(R u98 Z1757 98),(R Z5648 u117 117),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2666,Z6180,Z2666,Z2666⟩,⟨Z3718,Z6884,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u84 84),(R Z7097 u28 28),(R u1 Z41 1)⟩,⟨Z986,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z7780 u99 99),Z986⟩,⟨(R u71 Z2007 71),(R Z5759 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z319 71),(R Z4518 u107 107),(R Z7262 u47 47),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,(R (R Z5844 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3318,(R Z6634 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4941 u90 90),(R (R Z7447 u28 28) u80 80),(R (R Z514 u12 12) u27 27)⟩,⟨Z1557,(R (R Z5547 u93 93) u117 117),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z6782 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5064 u84 84) u107 107),(R Z7616 u99 99),(R u71 Z745 71)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨Z2706,Z6240,Z2706,Z2706⟩,⟨Z3778,Z6912,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4252 u127 127),Z7158,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5245,(R Z7828 u99 99),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2056 u56 56),(R Z5778 u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6468 u99 99),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4594 u107 107),Z7292,(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5373 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2318 u47 47),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3357,Z6672,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z592 76),Z4989,(R Z7484 u80 80),(R u76 Z592 76)⟩,⟨Z1633,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1633,Z1633⟩,⟨(R Z2586 u34 34),(R Z6076 u99 99),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3596,Z6813,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z7674,(R u1 Z814 1)⟩,⟨(R u98 Z1855 98),Z5696,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u62 Z2781 62),(R Z6300 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z6955,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4380 u93 93),(R Z7193 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,Z5270,Z1113,Z1113⟩,⟨(R u57 Z2097 57),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6516,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,Z4650,(R Z7357 u28 28),Z387⟩,⟨(R u91 Z1374 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2388 126),Z5958,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3418,Z6715,Z3418,Z3418⟩⟩,⟨⟨(R Z646 u93 93),(R Z5012 u107 107),Z7518,(R Z646 u93 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5613 u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2633,Z6124,Z2633,Z2633⟩,⟨Z3661,(R Z6846 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z866,(R Z5141 u84 84),(R Z7714 u99 99),Z866⟩,⟨Z1894,(R Z5718 u107 107),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6342 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3875,(R (R Z6994 u28 28) u99 99),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39254 ok39254)
