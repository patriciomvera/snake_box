import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94560952975371) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 136349911810076) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 15435907174) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 909828289194442764) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 123154362794036) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 7084387488397454164012) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 1044936278686892054) (lf 17248821441) (lf 17248821441))) (node (node (lf 1712273) (lf 126452897923174) (lf 1712273) (lf 1712273)) (node (lf 12416606375) (lf 116556688949300) (lf 12416606375) (lf 12416606375)) (node (lf 53332555800657) (lf 1103500669249847366) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326247) (lf 828759099868315690) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 868376) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 112157300277324) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266394278) (lf 999900281473581064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841))) (node (node (node (lf 1597573) (lf 136348770959384) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 136347495333928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695823) (lf 1103473177297993736) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 6051207677487115059220) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 1008908580172857402) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 134702523793446) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 828755800930730020) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 85769020735512) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 16643981364) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 630578719186059272) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 8191246178216592326704) (lf 3326257) (lf 3326257))) (node (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1026937269984608340) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 6493920523659648335884) (lf 16712016103) (lf 16712016103)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 102263641554984) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 14227767336) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 1103464381473275916) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 828759098391920660) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647215) (lf 12885426187) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 134702523875376) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 999900283352629284) (lf 3178773) (lf 3178773))) (node (node (lf 116558702747794) (lf 5771788312) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559227) (lf 1008908577555529786) (lf 12953559227) (lf 12953559227)) (node (lf 107598678058756990325784612) (lf 6051225685288554807304) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 1071965575314260038) (lf 3375425) (lf 3375425))) (node (node (lf 12953313437) (lf 7822284264148849655836) (lf 12953313437) (lf 12953313437)) (node (lf 12027736550504854511622) (lf 116556689129556) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315693645) (lf 6051225687487578062860) (lf 7315693645) (lf 7315693645)) (lf 3359091))) (node (node (node (lf 319495) (lf 954857684640038923) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 15435874344) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 134700107071508) (lf 15101206673) (lf 15101206673)) (node (lf 893021) (lf 7674755343157132083220) (lf 893021) (lf 893021))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 1026926274868150324) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241820749) (lf 134705745166440) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 8560081975002093977638) (lf 3244315) (lf 3244315))) (node (node (lf 48929945329673) (lf 13690830872) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 12885606464) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798886) (lf 7010510420318724866056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 8191291226307494019142) (lf 3162443) (lf 3162443))) (node (node (lf 3422855203) (lf 116558702215196) (lf 3422855203) (lf 3422855203)) (node (lf 118761216065672) (lf 16643981398) (lf 118761216065672) (lf 118761216065672)) (node (lf 131407076245678) (lf 8781388846397831544844) (lf 131407076245678) (lf 131407076245678)) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 112155286503435) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 954857684640038952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 16643981418) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 909804095509397516) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 425991) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974708232082422267924) (lf 1103486373316771876) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195139) (lf 7674755344256643710998) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 16643981319) (lf 1812111379) (lf 1812111379)) (node (lf 16577405095) (lf 8456421428) (lf 16577405095) (lf 16577405095)) (node (lf 123710025179345) (lf 1103509465611436106) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 1044936280029069354) (lf 3244331) (lf 3244331))) (node (node (lf 1279072873654468620) (lf 774704900767809564) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953526449) (lf 1008918473831350348) (lf 12953526449) (lf 12953526449)) (node (lf 9076870067985174806694) (lf 936823494653018120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 1204363) (lf 85771235524636) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 102261695397928) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1103486371437723656) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 8191029990041315360788) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 1035930178205564986) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8412670155297269645356) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1103496269055787046) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 7010555471708161441828) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 94560953106456) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 864793388808405050) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789635) (lf 6051198663690790535176) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 999903583229689918) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 954848888547082268) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 1117009263874195540) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076801099) (lf 7305577262904345001996) (lf 61030076801099) (lf 61030076801099)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 126452897726504) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 125351037157416) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 141303956054201) (lf 855785094202769428) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302673) (lf 116557292945492) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 1116987273641803820) (lf 35737416622121) (lf 35737416622121)) (node (lf 136354476007636) (lf 1103496269726875696) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326229) (lf 8781541981979301953572) (lf 3326229) (lf 3326229))) (node (node (lf 1237015) (lf 136347495333912) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 126456320278586) (lf 12953559197) (lf 12953559197)) (node (lf 1099008067021611234) (lf 6272631650169745866760) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3522881) (lf 1071967774337515594) (lf 3522881) (lf 3522881))) (node (node (lf 15100780689) (lf 918820091662532636) (lf 15100780689) (lf 15100780689)) (node (lf 1035941177349128326) (lf 1026943867054456918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909)) (lf 3375481))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 16643981352) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 1103509461987557396) (lf 5704933395) (lf 5704933395)) (node (lf 2105533) (lf 6493992586751244533782) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1008918473160097844) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701911) (lf 1103490773108179006) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391773) (lf 909828290939273254) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 116555346771992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 12885770304) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 8191102041038283653128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293515) (lf 8781695125257353756746) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 1116978477548617756) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 125359358771296) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 828755799320117260) (lf 958563) (lf 958563)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 9328836632) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 11543085096) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 134699302215688) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 136348502523956) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154915848402) (lf 1103496268921569316) (lf 134154915848402) (lf 134154915848402)) (node (lf 3285391) (lf 828759098794573850) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 1106046) (lf 12013707411) (lf 12013707411)) (node (lf 16577454231) (lf 123153758814260) (lf 16577454231) (lf 16577454231)) (node (lf 17248821471) (lf 1103503968992739416) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 101166881472560) (lf 3391789) (lf 3391789))) (node (node (lf 10537361549) (lf 1008892084880736284) (lf 10537361549) (lf 10537361549)) (node (lf 9445602264933595545776) (lf 125358016593996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500754985) (lf 8191327221019652587528) (lf 66527500754985) (lf 66527500754985)) (lf 3514795))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 12885426216) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1103496267042521096) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 828752501322055700) (lf 8523800663) (lf 8523800663))) (node (node (lf 139275) (lf 12483387450) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 11543429164) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 1103512761730449446) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 136347495235608) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559979) (lf 8265060181606887161914) (lf 105016045559979) (lf 105016045559979)) (node (lf 1035953273856082082) (lf 828743704423596040) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 118759604551748) (lf 3391803) (lf 3391803))) (node (node (lf 1564831) (lf 10469408796) (lf 1564831) (lf 1564831)) (node (lf 11953940561512599404548) (lf 123159530176596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 109412288176133265261609002) (lf 8191020978444014092300) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 327691) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 1026943867054456872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513262256791076880) (lf 1103509461450686476) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9445854497302812229816) (lf 936849887495585812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433739) (lf 14228185172) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 1116987274044571692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161633435) (lf 1103512762401538096) (lf 14161633435) (lf 14161633435)) (node (lf 3277079) (lf 8781695104366632828964) (lf 3277079) (lf 3277079))) (node (node (lf 10256777027746147745798) (lf 102261695397912) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823350956063) (lf 12483280954) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008067021611172) (lf 7305649318299359805448) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227973) (lf 1044953873154637912) (lf 3227973) (lf 3227973))) (node (node (lf 123155906789520) (lf 112160655638556) (lf 123155906789520) (lf 123155906789520)) (node (lf 15638143175) (lf 15301640278) (lf 15638143175) (lf 15638143175)) (node (lf 69826438324327) (lf 8191048000041778364428) (lf 69826438324327) (lf 69826438324327)) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 102263641554996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292748) (lf 918828887084269612) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 134702523662358) (lf 14295916691) (lf 14295916691)) (node (lf 140753864851644) (lf 828753600967917590) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 9731940489) (lf 15301640203) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 112158642372660) (lf 1466531) (lf 1466531)) (node (lf 12913153249393488019486) (lf 134703462531140) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522845) (lf 1044936279760633894) (lf 3522845) (lf 3522845))) (node (node (lf 10671595675) (lf 125351037157400) (lf 10671595675) (lf 10671595675)) (node (lf 21475369022) (lf 954875276960628812) (lf 21475369022) (lf 21475369022)) (node (lf 131407143526599) (lf 828759097586614280) (lf 131407143526599) (lf 131407143526599)) (lf 3244369)) (node (node (lf 11476983971) (lf 1008892086894460956) (lf 11476983971) (lf 11476983971)) (node (lf 12175328513094792527882) (lf 1117015860944126048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 8191120057635816423436) (lf 974899) (lf 974899)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 1105944) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 116553870114856) (lf 125355869642884) (lf 125355869642884)) (node (lf 114362968260748) (lf 1103463281693196296) (lf 114362968260748) (lf 114362968260748)) (node (lf 991349) (lf 8560199054298754662412) (lf 991349) (lf 991349))) (node (node (lf 81000834017453136398098442) (lf 918836587893719098) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 8412634126500250615852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1071946879120293924) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 774704900767711256) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 15435874356) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1153045214564909264) (lf 1071984262515638376) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 972878686393663536) (lf 3178801) (lf 3178801))) (node (node (lf 12684861589) (lf 774704901304713244) (lf 12684861589) (lf 12684861589)) (node (lf 5033746499) (lf 112158642618444) (lf 5033746499) (lf 5033746499)) (node (lf 13282196222757368004648) (lf 5682263784414951669772) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457381))) (node (node (node (lf 872488965) (lf 10469212171) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1117004865827602472) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448519) (lf 1103512759717183496) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 7969741118750436147220) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 954868679756480523) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 1103492970789290026) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 891813892295540772) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 1008900880973791256) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221082) (lf 8486457139288823463994) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731139018789) (lf 6124994647185017716744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 936857586492899398) (lf 3162431) (lf 3162431))) (node (node (lf 14966579355) (lf 7822257242551085383708) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 9150611997831264501844) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941613) (lf 675616914483101708) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 738671712145571973) (lf 9060728872) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 837764100167843978) (lf 123153758814248) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101206735) (lf 1103473178103300116) (lf 15101206735) (lf 15101206735)) (node (lf 1007723) (lf 1071957876316946452) (lf 1007723) (lf 1007723))) (node (node (lf 1695879) (lf 116556688949259) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 102261695397940) (lf 106114751783085) (lf 106114751783085)) (node (lf 14094516378) (lf 134704134553680) (lf 14094516378) (lf 14094516378)) (node (lf 3424537) (lf 828759099599880230) (lf 3424537) (lf 3424537))) (node (node (lf 86871553228934) (lf 12885426200) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719620923834398) (lf 112163071557696) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 57731273252903) (lf 8560027915313891016712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 1071984267011932264) (lf 3227975) (lf 3227975))) (node (node (lf 123158188490896) (lf 8265096193911231774748) (lf 123158188490896) (lf 123158188490896)) (node (lf 14564335753) (lf 126452293746774) (lf 14564335753) (lf 14564335753)) (node (lf 13503584176538449985582) (lf 828752500785184780) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3219847))) (node (node (node (lf 9740061028098951421958) (lf 116557292929076) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318390292621) (lf 94565113954348) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 1103500666028621846) (lf 48933972369477) (lf 48933972369477)) (node (lf 14093884496544902398014) (lf 8191147084731138834454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187977) (lf 15435874315) (lf 1187977) (lf 1187977)) (node (lf 1387172460461703204) (lf 1035944469373550644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321375) (lf 134705073340484) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559))) (node (node (lf 102815008776339) (lf 15033171992) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 954875278302806092) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 8781442887394336833544) (lf 135805726941351) (lf 135805726941351)) (lf 3424597)) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 15301689444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 7969786150348663422988) (lf 811091) (lf 811091)) (lf 9060024331))))) (node (node (node (node (node (lf 155653) (lf 9060122648) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 10470015004) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688581) (lf 136354877866086) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 125353654517812) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 7822257251347178405932) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995510293) (lf 1103478676735262756) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303889002688) (lf 909809593067536406) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14027202705) (lf 126453166358630) (lf 14027202705) (lf 14027202705)) (node (lf 12819308711) (lf 125351037157428) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401457348696) (lf 1103503967784779846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408169) (lf 7969786166841337839658) (lf 3408169) (lf 3408169))) (node (node (lf 15944730714125) (lf 8456585240) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 13690912844) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 1044936277747367944) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145))) (node (node (node (lf 1138823) (lf 9060728856) (lf 1138823) (lf 1138823)) (node (lf 10847144907794660253702) (lf 8456142888) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436465227) (lf 1103475376321282056) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 6124994653782087483412) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093893) (lf 1026922976333217803) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 918828890439909420) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 1103486373450989606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 10469212184) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 1032244) (lf 1531963) (lf 1531963)) (node (lf 6913024067) (lf 7305541231908302716936) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 8781695110963702595632) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1035944469373567060) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 828743704692031500) (lf 16712016101) (lf 16712016101)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 102263909990440) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 1117009263874179112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988130267224) (lf 7010555462912068419604) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81605370723245044590002182) (lf 954875276826345483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1026915281496997932) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 1103486374122078256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 1044936279626416164) (lf 3195157) (lf 3195157))) (node (node (lf 116558232961156) (lf 125351036878872) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 12482953274) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 6125012661583527231496) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 936859785516154954) (lf 3408193) (lf 3408193))) (node (node (lf 15100797085) (lf 105563585773596) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693613) (lf 6125012663782550487052) (lf 7315693613) (lf 7315693613)) (lf 3391859))) (node (node (node (lf 581639) (lf 1026915282369413164) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 126452293746728) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 1103490770289606676) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1711434936395595868) (lf 8191327227616722354196) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187857) (lf 9060728918) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 12885426228) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241820701) (lf 130854232694894) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083))) (node (node (lf 1261056275853262868) (lf 112158642372632) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 7305658325498614562824) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 8191327255104513048646) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 127557309087880) (lf 1032278) (lf 127557309087880) (lf 127557309087880)) (node (lf 16040706222) (lf 828753600296828940) (lf 16040706222) (lf 16040706222)) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 116557292929048) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 94563771711528) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162573) (lf 1032298) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023635) (lf 1071933684510654476) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1105972) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726246480931749908) (lf 134701180813348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3219847) (lf 8191327228716233981974) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (node (lf 12819259559) (lf 1026943867054456884) (lf 12819259559) (lf 12819259559)) (node (lf 141302345490649) (lf 1103500669920936016) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260715) (lf 8781541985277836836906) (lf 3260715) (lf 3260715))) (node (node (lf 10478164980977407000588) (lf 85765396955164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 123158993305676) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 8191246156226359771144) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 1335435) (lf 837755296490422283) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 12482723880) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 134699301765128) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 828747003763834900) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 102263910383674) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 116559775957036) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 1103500667102363686) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 792723698934480932) (lf 3178765) (lf 3178765))) (node (node (lf 29138736029701) (lf 3489988632) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104751532957909018) (lf 105565599039546) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789603) (lf 6124985639985762959368) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 108863999754308) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 1008892084880834588) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 116556688965716) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076801067) (lf 7453151215494289850380) (lf 61030076801067) (lf 61030076801067)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 126453166161960) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 704552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1103486371706159116) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 101165002424340) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 94566456573996) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005387) (lf 1103500667773452336) (lf 14967005387) (lf 14967005387)) (node (lf 3162391) (lf 8781587017975575740452) (lf 3162391) (lf 3162391))) (node (node (lf 47830836387863) (lf 954865381221548056) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 12483117114) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041039229092) (lf 6493992579054663139336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 972891881070067792) (lf 3547567) (lf 3547567))) (node (node (lf 15101075613) (lf 8265060165114212745244) (lf 15101075613) (lf 15101075613)) (node (lf 14564335815) (lf 1035951066443415638) (lf 14564335815) (lf 14564335815)) (node (lf 15906480301) (lf 693631312992616460) (lf 15906480301) (lf 15906480301)) (lf 3408249))) (node (node (node (lf 1630343) (lf 11543863340) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 1032232) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151123) (lf 1103472078725873686) (lf 5839151123) (lf 5839151123)) (node (lf 2007277) (lf 828752501456273430) (lf 2007277) (lf 2007277))) (node (node (lf 3288473609) (lf 15033171979) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 112157300195380) (lf 3557187603) (lf 3557187603)) (node (lf 53332690001951) (lf 1103496270666399806) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 936849888703545382) (lf 3440925) (lf 3440925))) (node (node (lf 10404098780955983101962) (lf 14227767320) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144299262110) (lf 105561572851776) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805324288199) (lf 8560036922513145774088) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 8781695128555888640080) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 85770363387932) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 9150612004428334268512) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007735) (lf 7305676342096147333132) (lf 1007735) (lf 1007735)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 125351036649483) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1116987273641295912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 134701181263908) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 7674755338759085572108) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 136348770959412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 864785693569187884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098997070630109332) (lf 1103500666968145956) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3318163) (lf 936849887898239002) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1032203) (lf 14161191059) (lf 14161191059)) (node (lf 855785096216887446) (lf 15301640244) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101272273) (lf 1103509466550960216) (lf 15101272273) (lf 15101272273)) (node (lf 3440941) (lf 891813893100847152) (lf 3440941) (lf 3440941))) (node (node (lf 12684861595) (lf 1026906483658653724) (lf 12684861595) (lf 12684861595)) (node (lf 1597507) (lf 126457528238156) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 8781650052977196253192) (lf 66527500738601) (lf 66527500738601)) (lf 3375461))) (node (node (node (lf 1597603) (lf 85770967367708) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 954875276826345512) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 1103500665089097736) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7969732111551181389844) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 1116994971229945914) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1116987273641639980) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 1103478677137915946) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 8191147092427720228900) (lf 3326221) (lf 3326221))) (node (node (lf 46732801122309) (lf 94561490010136) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 122058139484228) (lf 3440955) (lf 3440955))) (node (node (lf 1826975) (lf 1116978477548339228) (lf 1826975) (lf 1826975)) (node (lf 11953940565910645915652) (lf 9150593983432754987092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 109412288176133265261412394) (lf 8559955859918876213260) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539307))) (node (node (node (lf 10000375941) (lf 1138728) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 1035951066443415592) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513262256791060496) (lf 1103512759985618956) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 9187586568371679461560) (lf 972878684514615316) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695883) (lf 14227767307) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 918836583665713204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14899888330) (lf 16443179076) (lf 14899888330) (lf 14899888330)) (node (lf 3293463) (lf 828755801064947750) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044749778950) (lf 12482723864) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823216705567) (lf 1116994970625966138) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 1071975470918910040) (lf 3342661) (lf 3342661))) (node (node (lf 123158188507292) (lf 9150503880653881835548) (lf 123158188507292) (lf 123158188507292)) (node (lf 14564253833) (lf 1117018059967332438) (lf 14564253833) (lf 14564253833)) (node (lf 69826438291535) (lf 8559982881516640485388) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 9739988966106397196292) (lf 102258474123275) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 954857684640104492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728707) (lf 134700241289238) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 8191102048734865047574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187981) (lf 1117018061242564708) (lf 1187981) (lf 1187981)) (node (lf 1466515) (lf 116554004594740) (lf 1466515) (lf 1466515)) (node (lf 12913288357932668928030) (lf 134703730999364) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 1071957877524906022) (lf 3227941) (lf 3227941))) (node (node (lf 102814874558611) (lf 704536) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475369008) (lf 8265096220299510841420) (lf 21475369008) (lf 21475369008)) (node (lf 131407143526567) (lf 7305703361494888349704) (lf 131407143526567) (lf 131407143526567)) (lf 3293521)) (node (node (lf 12013854883) (lf 125354795368476) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 136354475212896) (lf 13893214411) (lf 13893214411)) (node (lf 1007715) (lf 8560054939110678544396) (lf 1007715) (lf 1007715)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 196619) (lf 1138821) (lf 1138821)) (node (lf 56627600613411) (lf 5771788328) (lf 56627600613411) (lf 56627600613411)) (node (lf 1062963875027697804) (lf 1103464381204840456) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958565) (lf 8781559983183671934988) (lf 958565) (lf 958565))) (node (node (lf 95118293082253) (lf 954865384644313146) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 8486421102795223040044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 1103512761596231716) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 837755296490422296) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 868404) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859683) (lf 1103512766159634536) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 999900284157935664) (lf 3211569) (lf 3211569))) (node (node (lf 12684861581) (lf 6862963500321660567580) (lf 12684861581) (lf 12684861581)) (node (lf 13624729795) (lf 136353133035596) (lf 13624729795) (lf 13624729795)) (node (lf 1621361843598311464) (lf 6051198665889813790732) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 116554004594728) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 666609718516678668) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8191102047635353419796) (lf 2039929) (lf 2039929))) (node (node (lf 647179) (lf 1026926277485690944) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 1008900882987483180) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210438565912) (lf 1103503965905731626) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260687) (lf 909828290805055524) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 11543085080) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844155546) (lf 954865382698156090) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 59930162274341) (lf 6493929528659879837704) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277119) (lf 972886383511928902) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 8264979100320919928860) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 126458065109076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742821) (lf 7453160222693544607756) (lf 7315742821) (lf 7315742821)) (lf 3309935))) (node (node (node (lf 1105927) (lf 9329164328) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 15301640232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101206733) (lf 1103478675661520916) (lf 15101206733) (lf 15101206733)) (node (lf 1007675) (lf 909808493555908628) (lf 1007675) (lf 1007675))) (node (node (lf 1433759) (lf 123154362794070) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 12482723892) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 134704671424600) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 7305703377987562766374) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 112155958018072) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 918839885556187200) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808365639) (lf 8781388844198808289288) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 972891874627551300) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 15638077577) (lf 868438) (lf 15638077577) (lf 15638077577)) (node (lf 13503584176538181550126) (lf 7453223273088327909388) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375485))) (node (node (node (lf 79174032212100) (lf 116557561364532) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 11543150636) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995624981) (lf 1103509462121775126) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544365527102) (lf 936849887629803542) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456905) (lf 15436177510) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 116555346772020) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269275294) (lf 134705744511044) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 8781541983078813581350) (lf 3227943) (lf 3227943))) (node (node (lf 12550660251) (lf 123153758814232) (lf 12550660251) (lf 12550660251)) (node (lf 12953575609) (lf 116561923440716) (lf 12953575609) (lf 12953575609)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 10469851164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 125352782151780) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059)) (lf 85770966892568))))) (node (node (node (node (node (lf 286725) (lf 9328558104) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 837764092583575592) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 15436071014) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 1044936278015803404) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 126452897726516) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 792723702625468452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162371) (lf 936831191234412566) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 868363) (lf 1204243) (lf 1204243)) (node (lf 12819308695) (lf 704564) (lf 12819308695) (lf 12819308695)) (node (lf 1585320401457348688) (lf 1103509465343000646) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 8560081977201117233194) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 16643981336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559225) (lf 112158642454604) (lf 12953559225) (lf 12953559225)) (node (lf 9076843046387410583718) (lf 1071957875511640072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151))) (node (node (node (lf 1204359) (lf 774704906874748956) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 954865381221548072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 1103478674856214536) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 6272568606372032331796) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 1026922978950807610) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 134701315031078) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 8560054952304818077732) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122323) (lf 1116978477548142616) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 7527136375461634375738) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 7453115184498247565320) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 936853188446388286) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 774704906270769180) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064261315) (lf 116555346788436) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 136355080093924) (lf 7010429357724455305228) (lf 136355080093924) (lf 136355080093924)) (lf 3506535))) (node (node (node (lf 4630618117) (lf 105562444922920) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 116556688949288) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1103473177566429196) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 7969786154746709934100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187979) (lf 13690830859) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 126455380754476) (lf 16040583343) (lf 16040583343)) (node (lf 16711885013) (lf 134701986119728) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 1071957877390688292) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 7113965592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 123157785346106) (lf 12685107357) (lf 12685107357)) (node (lf 128108474425509) (lf 6493947543058389352456) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 972888582535184458) (lf 3440961) (lf 3440961))) (node (node (lf 15101075615) (lf 864776898818342940) (lf 15101075615) (lf 15101075615)) (node (lf 15503777987) (lf 14228111444) (lf 15503777987) (lf 15503777987)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005)) (lf 3539315))) (node (node (node (lf 1122439) (lf 1035922481624170540) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 868392) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1103500665894404116) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 8781623037976501747732) (lf 2105589) (lf 2105589))) (node (node (lf 1140957193) (lf 8456421387) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944592) (lf 954875276826345524) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241755165) (lf 134706147819630) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 101166210383910) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275853246472) (lf 116554004594712) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575583) (lf 125357211287616) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643239) (lf 7674593206973476683784) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 8560289158177139441734) (lf 3244363) (lf 3244363))) (node (node (lf 3422871587) (lf 954848891365916700) (lf 3422871587) (lf 3422871587)) (node (lf 127557845958792) (lf 136347898544214) (lf 127557845958792) (lf 127557845958792)) (node (lf 131407076245678) (lf 7305658327697637818380) (lf 131407076245678) (lf 131407076245678)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 116557561364504) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1008900880973791272) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458639373) (lf 136347898544234) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023603) (lf 7453376395475658784780) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 425995) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 837764097147093036) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400518164) (lf 1103490771363348516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227907) (lf 6493992588950267789338) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 16643981323) (lf 10134659219) (lf 10134659219)) (node (lf 12819259543) (lf 15033172020) (lf 12819259543) (lf 12819259543)) (node (lf 15101321433) (lf 1103509466014089296) (lf 15101321433) (lf 15101321433)) (node (lf 3309867) (lf 8781695107665167712298) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873654419468) (lf 918820090991149084) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17248559289) (lf 1008918475173527628) (lf 17248559289) (lf 17248559289)) (node (lf 66527500755045) (lf 8781541966586139164680) (lf 66527500755045) (lf 66527500755045)) (lf 3440993))) (node (node (node (lf 1597579) (lf 918820090991050763) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1116994970222805032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1103490769484300296) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 6125057704176870785044) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 12483354682) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1008900880974135340) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 1103503965637296166) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7305703376888051138596) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 116553870016536) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 864793391492759610) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007363) (lf 6272559592575707807752) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 111063023042628) (lf 3522869) (lf 3522869))) (node (node (lf 1302683) (lf 1026906483658752028) (lf 1302683) (lf 1302683)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076604459) (lf 7674512144379207122956) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 9329000488) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 136347495612456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 1103490769752735756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854497302812360920) (lf 891813891221798932) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1695889) (lf 1026937269984591883) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 136350985551916) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967005339) (lf 1103503966308384816) (lf 14967005339) (lf 14967005339)) (node (lf 3211543) (lf 8781623046772594769956) (lf 3211543) (lf 3211543))) (node (node (lf 10256524826167014998022) (lf 102260353220632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 102263037968442) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 828752500516749320) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178821) (lf 1044949475108126800) (lf 3178821) (lf 3178821))) (node (node (lf 15101075601) (lf 8486421093999130017820) (lf 15101075601) (lf 15101075601)) (node (lf 15638077639) (lf 15033172054) (lf 15638077639) (lf 15638077639)) (node (lf 130307430383788) (lf 7305604284502109274124) (lf 130307430383788) (lf 130307430383788)) (lf 3424633))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 136347898544168) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1745107) (lf 1103473178237517846) (lf 1745107) (lf 1745107)) (node (lf 2007229) (lf 8781388851895389683734) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 13690830900) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701855) (lf 1103500668712976446) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473693) (lf 972878685722574886) (lf 3473693) (lf 3473693))) (node (node (lf 10404224882845061103626) (lf 1117009263874179096) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 135805324288167) (lf 8781397851398063046664) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178833) (lf 8781695136252470034526) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 1008892085552283676) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 126458870415456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 126452897726488) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 94566456066088) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 134704670924888) (lf 130306155323533) (lf 130306155323533)) (node (lf 1108019663920054450) (lf 7969903243938975268876) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000833945388945089052676) (lf 9060728884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134154714497172) (lf 1103503965503078436) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326211) (lf 6494001601647080685604) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 1138814) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270054) (lf 1117018059967332404) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 17248821465) (lf 1103512765085892696) (lf 17248821465) (lf 17248821465)) (node (lf 3457325) (lf 909828291610361904) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 10469310492) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 13691076684) (lf 4765294659) (lf 4765294659)) (node (lf 1621361843598311524) (lf 8781695088973470040072) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880637959) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1008918473160097832) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1103503963624030216) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 6494001592850987663380) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 1116994971498381370) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8412724198492798189612) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 134701583466538) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 8560081973902582349860) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 864785690750451736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 954865381355978810) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930430971973) (lf 8191020976244990836744) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473723) (lf 127555697705028) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 85770363109404) (lf 10671579287) (lf 10671579287)) (node (lf 11953940565911115702276) (lf 1008922873220038740) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 109412288167125515646877738) (lf 8781316788803793485836) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 136348502523944) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 15033172008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448525) (lf 1103464382010146836) (lf 14027448525) (lf 14027448525)) (node (lf 9445854496202495295672) (lf 999900282278887444) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1302663) (lf 1117009264881107028) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 954865381221548084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14899888282) (lf 134703463465030) (lf 14899888282) (lf 14899888282)) (node (lf 3326231) (lf 7305676356389798494246) (lf 3326231) (lf 3326231))) (node (node (lf 10256777031044682629126) (lf 918839882200645656) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 7822338327135587500096) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029942616135) (lf 7969732104954111623176) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 1044957171689521246) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880251736208) (lf 918820094346887196) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15637995657) (lf 125352782102614) (lf 15637995657) (lf 15637995657)) (node (lf 13503584176538450182190) (lf 8781343810401557757964) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 105557411659787) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532859376786243596) (lf 94563771777068) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 1103490770423824406) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 8781415873493153955862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879456909) (lf 125353386295396) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1008922871206674484) (lf 12550824099) (lf 12550824099)) (node (lf 105785658228184424395685918) (lf 134704133701700) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309861) (lf 7453376409769309945894) (lf 3309861) (lf 3309861))) (node (node (lf 10537361555) (lf 8456421400) (lf 10537361555) (lf 10537361555)) (node (lf 106115691421873) (lf 8412670172889455689804) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 7969786148149640167432) (lf 127008828350631) (lf 127008828350631)) (lf 3342673)) (node (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 15033417824) (lf 13758980291) (lf 13758980291)) (node (lf 1007699) (lf 828759097855049740) (lf 1007699) (lf 1007699)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1138712) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 123151745187880) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 129756131049612) (lf 1103466580228128776) (lf 129756131049612) (lf 129756131049612)) (node (lf 958549) (lf 8781650055176219508748) (lf 958549) (lf 958549))) (node (node (lf 112710479126669) (lf 954865381221548043) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 918828889097732140) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1103475378334548006) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 85767678558232) (lf 14161240211) (lf 14161240211)) (node (lf 1107989973884518550) (lf 136347495776308) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 1044936280431722544) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 7822194192156302082076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 13691240524) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 6124985642184786214924) (lf 136904835916005) (lf 136904835916005)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 9060122664) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 1008922871206674472) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040730831) (lf 1103463281961631756) (lf 16040730831) (lf 16040730831)) (node (lf 13872496543863466164312) (lf 828755799856988180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385055) (lf 1035933476740448320) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1026915280154820652) (lf 12819226795) (lf 12819226795)) (node (lf 12691900403601495457816) (lf 1103509463463952426) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3293455) (lf 936849888569327652) (lf 3293455) (lf 3293455))) (node (node (lf 85771907383428) (lf 94566456066072) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 116560715481146) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 828744803935240200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 999907981276201030) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 14227947604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 7674521151578461880332) (lf 7315742797) (lf 7315742797)) (lf 3342703))) (node (node (node (lf 73735) (lf 837764092583575563) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1117018059967332392) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 792714906532446228) (lf 14027432081) (lf 14027432081)) (node (lf 1007725) (lf 936830091722784788) (lf 1007725) (lf 1007725))) (node (node (lf 1695903) (lf 1106006) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1116994970222805044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321741) (lf 118759604838488) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 7674638259462424887334) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346069) (lf 1008918473160097816) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575611) (lf 116561118134336) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 6494001586253917896712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 1071984262045827140) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 15638143113) (lf 136347495776342) (lf 15638143113) (lf 15638143113)) (node (lf 16040902862) (lf 7969732107153134878732) (lf 16040902862) (lf 16040902862)) (lf 3391869))) (node (node (node (lf 1138699) (lf 9060401204) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076869) (lf 1103509462390210586) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018081) (lf 972878684648833046) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 14227767348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 134706147213380) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711))) (node (node (lf 12550627475) (lf 15301640216) (lf 12550627475) (lf 12550627475)) (node (lf 12953575601) (lf 9150539935839179931724) (lf 12953575601) (lf 12953575601)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295)) (lf 3539285)) (node (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 136354743648356) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 8781442889593360089100) (lf 679987) (lf 679987)) (lf 85763786211339))))) (node (node (node (node (node (lf 548869) (lf 102263641554968) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 864785690750451752) (lf 55528894275589) (lf 55528894275589)) (node (lf 51132727140421) (lf 1117019159881777254) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007219) (lf 7453340366678639755276) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 126453166161972) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 837764095804915756) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 134702523777060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 8191246163922941165590) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 1138794) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 136347495612468) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401323098192) (lf 1103512763877933126) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195179) (lf 972878685991010346) (lf 3195179) (lf 3195179))) (node (node (lf 1279072873654468628) (lf 1032216) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559217) (lf 8412724216084984234060) (lf 12953559217) (lf 12953559217)) (node (lf 9076870068535266164902) (lf 909801896486141960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 1335431) (lf 85770967089180) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1008908577555300392) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 134702523547656) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 828744804740546580) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 1035930177937129530) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 1103490771497566246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 85770362912792) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 7822284280641524072506) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 972881985465417790) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 918820090991247388) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 14227783764) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030211084331) (lf 666609715228344332) (lf 61030211084331) (lf 61030211084331)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 125353654517800) (lf 2483200005) (lf 2483200005)) (node (lf 58826892337187) (lf 123151745466408) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 8560081965106489327636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 11543593004) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1103490772168654896) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 1071946878650187812) (lf 3277077) (lf 3277077))) (node (node (lf 116558702747780) (lf 426008) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953559213) (lf 125356808634426) (lf 12953559213) (lf 12953559213)) (node (lf 130307766132901) (lf 6125057697579801018376) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506497) (lf 1044946176573243466) (lf 3506497) (lf 3506497))) (node (node (lf 12953297041) (lf 7822338307344378200092) (lf 12953297041) (lf 12953297041)) (node (lf 15503843527) (lf 1117009264277127252) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 6493947545257412608012) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 136347495776296) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 1103503964429336596) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 6125057705276382412822) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 15033171975) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 112155958018100) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 134702925643838) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 891813892429758502) (lf 3326235) (lf 3326235))) (node (node (lf 1269787) (lf 1026937269984591896) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 126456722931776) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 7969741112153366380552) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260747) (lf 8781650087062056714310) (lf 3260747) (lf 3260747))) (node (node (lf 6644097059) (lf 10469687324) (lf 6644097059) (lf 6644097059)) (node (lf 127557846040712) (lf 8486529217773582450784) (lf 127557846040712) (lf 127557846040712)) (node (lf 131407076245678) (lf 7453232280287582666764) (lf 131407076245678) (lf 131407076245678)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 9060401176) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 1026915279751708712) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 16644030584) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859795) (lf 7674737324360576057356) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1138740) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530389) (lf 1103492970386636836) (lf 119311307530389) (lf 119311307530389)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 16644137080) (lf 10403094675) (lf 10403094675)) (node (lf 12819161239) (lf 1117015860944044084) (lf 12819161239) (lf 12819161239)) (node (lf 15101321425) (lf 1103512764549021776) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 855785096081817648) (lf 3375405) (lf 3375405))) (node (node (lf 10537361557) (lf 954848888546983964) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 1026932872340865100) (lf 17248559281) (lf 17248559281)) (node (lf 57731273498665) (lf 7674755336560062316552) (lf 57731273498665) (lf 57731273498665)) (lf 3490145))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1026926274868150312) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 1103492968507588616) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 6493992585651732906004) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 12482723851) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1026915279752052780) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348761) (lf 1103509463195516966) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 7453277329477995986980) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465157) (lf 327704) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104749883086422042) (lf 7822338323837052616762) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007331) (lf 6493920521460625080328) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 114361557975108) (lf 3359035) (lf 3359035))) (node (node (lf 1302679) (lf 85769020932124) (lf 1302679) (lf 1302679)) (node (lf 11953868503918561476612) (lf 8486511196778003169364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 109412288176133265261609034) (lf 7969660049559096819724) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 1105960) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 8456421416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252525584) (lf 1103500665357533196) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 9445854497302812360888) (lf 909828289731313684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302667) (lf 116555346771979) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 11543756844) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966939803) (lf 1103509463866605616) (lf 14966939803) (lf 14966939803)) (node (lf 3227927) (lf 8781650068370359042084) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 1035930175722176536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 136351925076026) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 7010501413119470108680) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195205) (lf 999917876880851032) (lf 3195205) (lf 3195205))) (node (node (lf 105563720745104) (lf 918820093004709916) (lf 105563720745104) (lf 105563720745104)) (node (lf 14027382921) (lf 123153758814294) (lf 14027382921) (lf 14027382921)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 94567060717612) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532859376786292772) (lf 864785690750517292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 1103478675795738646) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 6494001593950499291158) (lf 1941693) (lf 1941693))) (node (node (lf 5436219409) (lf 1035953267949748324) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 1117004865827602484) (lf 1532083) (lf 1532083)) (node (lf 69825364418591) (lf 1103509464806129726) (lf 69825364418591) (lf 69825364418591)) (node (lf 3490077) (lf 999900283486847014) (lf 3490077) (lf 3490077))) (node (node (lf 102815008792731) (lf 116556688949272) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 12885934144) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608413863) (lf 7305676339897124077576) (lf 128108608413863) (lf 128108608413863)) (lf 3211601)) (node (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094859710474) (lf 15033253984) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 974931) (lf 7969759128750899150860) (lf 974931) (lf 974931)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7113736203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129756332400842) (lf 1103458883646619656) (lf 129756332400842) (lf 129756332400842)) (node (lf 2007157) (lf 8191264172823892541452) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 7822338316140471222316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134154915848340) (lf 1103509463061299236) (lf 134154915848340) (lf 134154915848340)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 136348502573176) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 125352782102580) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17248821457) (lf 1103509466953613406) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 936849889374634032) (lf 3522861) (lf 3522861))) (node (node (lf 10537312397) (lf 1116978477548240924) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 1117004865827848268) (lf 5033730115) (lf 5033730115)) (node (lf 1621353597059760168) (lf 5534689831825006821388) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3424613))) (node (node (node (lf 1089541) (lf 10469212167) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 13690830888) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448523) (lf 1103509461182251016) (lf 14027448523) (lf 14027448523)) (node (lf 2040055) (lf 828753600833699860) (lf 2040055) (lf 2040055))) (node (node (lf 253963) (lf 102263642112058) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 123156845821996) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 1103490771766001706) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 8781442902787499622436) (lf 3211535) (lf 3211535))) (node (node (lf 83418980840614172431630340) (lf 954857684640038936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221098) (lf 8265096210403906191418) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 59930430971941) (lf 6051207670890045292552) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522875) (lf 130854232637508) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 7527109337371195686940) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 125358553464916) (lf 1630279) (lf 1630279)) (node (lf 109412288176132714901618730) (lf 6272568601973985820684) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 136348770959400) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 1117015860944044072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 1103472078591655956) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040507) (lf 1044936278552674324) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 116557293273172) (lf 1433735) (lf 1433735)) (node (lf 11215908654132547092496) (lf 1008908577555300404) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14899822746) (lf 134703731900490) (lf 14899822746) (lf 14899822746)) (node (lf 3408153) (lf 8781415882289246978086) (lf 3408153) (lf 3408153))) (node (node (lf 10671546515) (lf 1008911876090232856) (lf 10671546515) (lf 10671546515)) (node (lf 96114251527134608856825886) (lf 918839884214009920) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616103) (lf 8191093033839028895752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 1071978769453793374) (lf 3211591) (lf 3211591))) (node (node (lf 123158188507280) (lf 954848888681562140) (lf 123158188507280) (lf 123158188507280)) (node (lf 15638143185) (lf 15435874390) (lf 15638143185) (lf 15638143185)) (node (lf 13503516619794991923246) (lf 6493992581253686394892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3187075))) (node (node (node (lf 9740061028098481635332) (lf 105562444922932) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318390292645) (lf 1008900880973856812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1103496267982045206) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 828759098526138390) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14026940557) (lf 125353654730852) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1026937269984591924) (lf 12550824083) (lf 12550824083)) (node (lf 15101321423) (lf 134704670638148) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 7674737338654227218470) (lf 3162407) (lf 3162407))) (node (node (lf 12550643867) (lf 1026943867054456856) (lf 12550643867) (lf 12550643867)) (node (lf 12953575613) (lf 8486457149184428113996) (lf 12953575613) (lf 12953575613)) (node (lf 135805726941383) (lf 8560081958509419560968) (lf 135805726941383) (lf 135805726941383)) (lf 3391829)) (node (node (lf 12013887651) (lf 1035913683316555804) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 126459138850916) (lf 13893198019) (lf 13893198019)) (node (lf 1007667) (lf 7453277316283856453644) (lf 1007667) (lf 1007667)) (lf 9059893259)))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 426024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129756332400780) (lf 1103472077786349576) (lf 129756332400780) (lf 129756332400780)) (node (lf 958517) (lf 8781695091172493295628) (lf 958517) (lf 958517))) (node (node (lf 112711552868493) (lf 102263641784378) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 112161729380396) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 1103478676869480486) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 6494019616045590200356) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 1026906483658555416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 8456585268) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 6124949611188743929864) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 1071957878195994672) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1008922871206690900) (lf 15235342531) (lf 15235342531)) (node (lf 15638257893) (lf 6272559594774731063308) (lf 15638257893) (lf 15638257893)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 9328558120) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 1026937269984591912) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 666609718919331852) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 7969759133148945661972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 12886007872) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 125355869110316) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987481624) (lf 1103512761998884906) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 102258474123288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 9150539925943575281722) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304280612) (lf 8191029983444245594120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 1044943977549987910) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 7527136358968959959068) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504384708614) (lf 1117009263874359380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742765) (lf 8781325796003048243212) (lf 7315742765) (lf 7315742765)) (lf 3482023))) (node (node (node (lf 188423) (lf 837764098019508268) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 125352782102568) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 134702523645972) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007709) (lf 8191246162823429537812) (lf 1007709) (lf 1007709))) (node (node (lf 1695919) (lf 704523) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 918839882200645684) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321693) (lf 134705074077790) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 7969786164642314584102) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 112157300195352) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 954868682575216704) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118798918) (lf 828753600028393480) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 8781560015069509140550) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 954848890023739420) (lf 2885984291) (lf 2885984291)) (node (lf 127557846040774) (lf 8456585302) (lf 127557846040774) (lf 127557846040774)) (node (lf 16040902830) (lf 8560027917512914272268) (lf 16040902830) (lf 16040902830)) (lf 3416479))) (node (node (node (lf 106507) (lf 5771788299) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 94566456131628) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076821) (lf 1103473179177041956) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018049) (lf 999900282413105174) (lf 17249018049) (lf 17249018049))) (node (node (lf 1450129) (lf 1117019160754192486) (lf 1450129) (lf 1450129)) (node (lf 1387172460461588500) (lf 1117009263874179124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690018385) (lf 1103496271203270726) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 8191327237512327004198) (lf 3309863) (lf 3309863))) (node (node (lf 6862900449933387776138) (lf 15435874328) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744817) (lf 954875279644983372) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 972878683709308936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)) (node (node (lf 29140078370853) (lf 85770363551772) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140427) (lf 15301853284) (lf 51132727140427) (lf 51132727140427)) (node (lf 111830139851395718072385586) (lf 101164465553420) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85771235328024))))))
set_option maxRecDepth 524288 in
private def p32971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x298453285d114d5437603482b501c142ce16190b2a0bf068c040905ea1b7033406f82e0a1b30b0c2f142138a66084a86bc039012d435606682e2a1a71a8c38450c181d610ac86050d1884601741cc83bca19f01741de46b98d72030a866c0f301c1432e15f85e28d731ae435180748d7f1afc06150c98192431e06d82e0a18b16b41f850c38d461dc2860c2410eb301743ac50bf8942415285ec6b501850d6e192835aa177086410f47c38fbe1f0c2ff50b981ba036c2f150b78d461c7285ac5530bcd42ce2bd85e6a163017401f807286b3067c06480db0ce60d641b682e2a077037406d90158ad2179a37fc05d20761e1c37f821d0022001480a503b80ba1a9c369903aa15f19cc1ac473b8f721cea856c0db05c542ae36786e0a1530adc18a468b802e030c34586888e1b1e1c38650a780ce05640dd8314a14b1db422850a380ce06f40ac50a1a13a0c723a8c7c70ea1427e0f58296a13b043484dc067035e05623afc73f0ebd42661bc82e29f83065c7e05029a052030a84bc05504fa42560f5820ea1271adc0614691864a030c3488168a1230e24190508f928a0dca846c3790639422602e80e52111422e31d8320a113024c03990878d461aba0a6c10b0299092e192824aa10b0adc1b5507981b641e2841c083049541a630c9068a1030b2c1b9507f81fe0e2457d507d869e0dba83dc7ed0e631f7c398507981920b8a83bc065009e3fda83ac389062d41ce3258320a0e303fc171506f8eea1cfc359504f81fe2bee15a82e2935f021c07a8285209d25a60288f9e928b1f343a249219242251457d8129135d24864908127025a277a490c96902622482836c63f20d7198c3e587df0fb91a6e34d877a8f1b1e3428150698c5218fa3e6c7cf0f99419e35e80c28eef1f7c3bb50658c3e0ba417d46798c6213a433c506385d20be2812c0f32049418621e85e28fd31fac3f48fea8d871b0c3ec86a0a0bf042c82a505d887a038234bc0f10d2d416e16285e2a00303240679000a0a7187c17490528e0b1f5c382505983c6157411246fb8f8e1bea351c7c70d45415e02f814ca0ab017c061902f02a9414e17c8fd906551cbe3f5872ea0a3040428981d68e37187c17c8fe90c7d1c1e383871b05a11ab63ec86aca00b4014168504f80aa02a2347c0c30d721a3c37d8222a09b1f64383504380c2410a814c6b50fae1aaa37bc0e704ca0b4234bc087009a02a2349c75f01861a5c35f46878dee1bfc34386930d3e1d74814504b8d72030a3acc0c30d6a1ae4343868f0d3e1d64814d02900e9412606183bd0d72411e3e38758a08b1bfc3c3875ca087078c10f5041832e073a81fc39909420f0a81ec97f130e17444c0503b80e2000c0a650398d5a1c6e3ec871aa06f013c03d5035811a40ce21b80e0a06340b406146cf8f8e1b3a817c6cf0f8e1ae2816c6bb1f660532815c2d30e3f1a4c38f5029800e0ef2813c055041d4096043819720011b2e3eb86caa047080c53d50038186400c34f46e38f721b8a5e4c2031791408606186b90d1e1bec10e5011a0221bda80fc1a1029940763eb86f68dbf1f6436f47558fae1d5280dc16b01861a4636f868b8fb21ada004c16b0dbe1b8c34586910d6e1d9c061800907d5406615b837d06d5405e078807a8da31b443dc86fca02b053403890138d9640463eb869ea01f1f64361500d8d261bfa805c7ed0f5b1f7c3d642198dfe030c34986bc8423084400f8218a013078c10e5007859e4016061871920071f5c35a500180a602a27ffc069058207a41164ffd8c5219dc7fdcf790c793fe60108033041d1a763f4869d0fb71f6c3314ff781f201ea7bdc6291ef53fd606e836a892318942484fd99fb21cba7f9c1f303ea18527f8c621098a1684326469b8d361f4a7f7c6250ce13fb626f8502813b027420f4feb8c521c9a7eacfd50e5d3fa63e587258fbe1c927f3c6870eda113a7f2c1bf06d63f8e06f84fa9fc318dc310867f063e19427efc1ef00693f763bb87df0f151c9e32b86788d331c9c1b886990e893f6e3f48fd98fd61c8a7ebc2fb1f5b198c7d687268c83186432047798f9e1de27eac7eb0f911dfe3f5877e9fa70ce419d82f504ad3f463e787268a6300bc01885309f9f180c7c54fcd8576095a7e5c5c7082d1e363e687cf0f193f26311849083db07b40f5833c9f8f0ce419e808b03d60af412b4fc580ca03ec03d4fc3822204f27e0c10d0279195633e86549f7f04f401782149f7b0b4437b87d70e313eee1a1833c8e731f5c39c4fb9868e19c27dbc0cd01ba07427dac75b1f671ee4368456b8ac615ac30a4fb181a6036401a4faf8cc61e5c7d6c7cf0fc107be0f681ef0c293eae5668343169d3ea607c81af039d3e9e22480e09c53398c714849d1cbd3e9633f86549f4718d43294fa181f206bc0e84f9f81f23e76032807a83b3043409f41d383b203240e94f9b81fe3e661c482e29f2f0ae42f245178a2e19c27cac1b3039e07447c9c6810ce13e46331836f0fba1f7c3a14f8f8b9618147c6c34b0ce13e2e1a486709f1307c412a4f878c3218fc29f8f858f961e563ef87949f0709bc7c0c6630e2a1efc3f14f7f8c0a172c3384f7d88b211840704f7b8c7e19dc7bcc7c91eef1fac3f44f758c3218b425886409ee73dcc5d884a917993dce25684b3174d3dc6237847100693dbe30c86410be20be231ec6190c79) (ReplayFast.packedGroup 6 0x73a1cfc39f073a1852348c08305521a42808d011043d05360a686d1043945ce8b99175871e0e1c33851738336145c17182e501be029c23150459f3e06bc00e815884434114110517182060b8a8b7c067037603828b6c50f03ad45ae017813c87070e0c3385169807210248b3c07322cb421c04a51638eea11428b0c36b22a30d148a8510380ce440a8afc0db039d45761be915b856e41c28acc2ab2095455e28781d4a2ab0c9415486dd0e0a454c008824ea2a70c940d18168a2a30bbc19e514f86f20adc171436186c203827d3c1bf1f4d45361ca83baa297087c8a4c01507790c462249138861b0c441868614a28f11141e451458542155c2eb4fa7858a3e9a822d0450781450e1748328a283418c7ec8328a27f102404a428f8da20892146c28f051a19c289ec7910d7e1a7c3af8075000e0eea7dec2a10aae3ef410f4599843e1be4380874f0ebe1ea41d983bf0952166289dc4a102a944e616285e4a26f120409a513583da083a899c14f226342ac0b5512f8aa60f22896c07520224022895c6a300e944a60288f9ca24f0e541de50ff8a2e075a877c439079143b61628295888e0382148c2950cde0a4286bc2c506d5434e02a80f3051a066c05450cf9f5e150a862c02f042d3f3e2e38fcf0a9143068698074a17b198c85dc74906e142260d28790a0bf10a42274707853e097c0ef8707049941660278f9c9f2704340ac431b80a6065c7c943138626183418d5053844640fe82283bc80130214004502980fe40a281bc06121751a3e030868e9ffb02148604fbf885643ba343c0630d0d092e041824a9ef703b422647eb810a43123f3c08521d91f96156905e8fc7018c82c47df885a40fa3eec07f21111f6632b8f7a8faf015c7df47cf80d643fa3e3c425219d1efe03f90d68f7b196c82947bb8cae3ff203ac05d00e901c602e807080ef017403b407380ba01ca03cc05d00f116de32c85b68b6719642d945b58cb216d22d8c6590b6116be32c85ae8a83186c2a045438c36150a0b4c08102d10876030821c812f01fc04b424d810609320b5c08102d505b6040816c877f018c1df43bd80c60ef2049c07f01250fb604283ec8777018c1dd43c380c60f0a1e0c063078108860308220844b0184112421f80c2087a111c0610445055602f8154829f017c0a7415180be05420a9c05f02a50fae04283ea87df02141f7409580fe025204cc07f01310bf630f82fc85f7187c17d42ff8c3e0bfa244c61d0911123630e848c8917187424544878c3a121a17cc61f05f1093e041824e87e302141f8463f8c3218fa33ac6570ce90ca632d8328865f196c197432d8cb60cb2195c65b0655190e30c8642890b187424246778cae19da33dc6570cf514f630d853c8a7f186c29f47b980ce40da3d0c7cf0f411b663e786d88f2f1f3c3cb47b58fbe1f72388c7df0e211ba63ef86e88d1b1f1c34646f38f8e1bca362c7c70d891e463eb90bc8d0b1f5c34247618fae1ed23a5c7d70ec11d263a587488e6f1d2c39b472d8e961cb238bc74b0e2d1bc63a586f08db71d2c36d478f8f221e3a3bdc7910ef51bbe3c886ee8f631efc3d847a38f7e1e8a3ccc7bf0f311a563f586948f571fac3d5473f8e7e1ef23d4c73f0f511e2639f87888eeb1cfc3ba47538e7e1d4a3c3c7870f751e9e3c387a68deb1e1c37a47858f721e123c1c7b90f051a263ec86888e9f1f643a746638fce198a3f0c7e50cc51f763ee86628f8b1f8c33147c18fc2198a2ffc7c50bfd1a563e085fe802f1a5400b468d8d1a005a344c689002d1a163428016a24b0c940d182a906a940260309008a03f042c02f901ea0c7187c83146798cae19e27f8c6351fe13f360458fcc8cab188432a4fa38c423e8a7e1c0571f853e963108fa4815f021c05740ad810e02b22a5c6230a950fe604683f8845b01a4116425b8116096a12ac08b04a9095e04582569f13022c7c4425981160962326c6210c9902ae04380aa8153021c054415980ce05622a4c6230a91154631185508a9b188c2a6454f8c46153a24bc625092d124e3128492892b189424a464f8c42193a329c6210ca51946310865082ff02240bf51238b8e19c2890c5290749447e39487158f7e1c5288ec4150a2d3e4e0798087015602a40e78f930b960d1c1494f9381e6021c05580a903a2073c2e5828d1f25405e0268067202d446e11782d0a233172c20b414d834601840a64f9583663e541a381cea22f144c0e95115836614340e851138a1a074a1e4c06b07914446286910f836613ea886cfb709f51cf63c3873c8ed71cfc3b546dd8fae1b72885c07f01ce09940218092a2130a6407a82e2a20f02240dc90fca20b080c7c35103835e03827fbc06900a23fda859c1e904293f1622390b28d7701447e245e7857e179a061c6bb018544060268065202d43fe081843901c143f608190fb8876038203dc027003e01ea814d029012d43e6070802902b143de15c82e28d8f1ee4363502d80ba030c02e902ca1eb19cc5314fe78106415235ac0c31fce1ad285fc105217d43ce07f90dca1e31d5434f50ef80ba021434990d08d7b030c35e87870f7619cc2ed46b781861d8c35b50ed87324312804c2a7201143ae08190e6a1d31d5c3b1c7d90ec5439e04582b301c1439607f80e0a1c7017406186b50fae1a7c03a8005217540be061902f029d438607a90dca1bf)) (q (ReplayFast.packedGroup 6 0x399e034806700ca351c0af8e66a603183c24852ff8e9e0eba97ec06b00ce01946c88d3f093a362a97dc2250da2055297cc0d5018e4bde0eb834903a13db618f81d69ecf01a40338065004a00646b48e7302b6050c71d4f659eda3d942ab8f669edb15642ae8f6ca5eb3cf42ae8f56a5e7178c2c352f180d63cf2977c36f25db1d243fa4d77845e35da975c72505f5226e11b8d4a90e3035c06382e2905f0c7c97347fb905e1fea403c89b10e204b440352e9846a08c475352e781aa4b9606381d6a5c717242a852e18a4e161296fc2351e254b760969216a4ef19b493b52db854240da343c687043d4b66307861303f54b5e17792d586860ce2969c1b502b14b460ee92cf855e087a966c49102854b2e1de80c1043d4b26226912ba2561dc2963c42307fa0fac1d787510ec94b162b79258a587037406681d6a5830d1433852bf80be06a483352bd81e6064405452bb8746185295cc2a704494ade0ca8146a43b069c0aa49db8f561c8a4a1c1590639247e1a0921c9017202c4a1891f025a276a4a1c1270262259a405c943135a04a457b47fb8ff6202c0988802905f4adc413812d105d4ade094812710f143e603390f8a56b01a4116802b01c14ace3e587950a794ac61a086709f731a047dc50ef87ca43bc1f352af898a1242956c5fb05f94aae28f853ca55317bc2f8927ea54f06c491a52a58c5218f2909c4db24254a662939298a5470d2c2e580a7052d220e30f8882a54318d494fc67f0c9d40468088074a53b3c2470282611e394a6e271812925054a662cf85489bd309946f44e858b7219c26dec08d0112135a6dcce851b7a0ff46dc4e85880210147425297a46e140a94ac77b09094a4e27091b6a5230b1c138528f8f961c94832528d85f64a2e39687d50c814a26043808b052e0a442e4926ea50f130424852858a7e49e63cc87289f5b3f4483148839f5a418a43dc7cb0e4a418a423c87b03fe0814423487b907e080444148318a3e14fa414c14303392016046808924f11ffe3ff8829100a04c440648298252049c43d47ff8ffe20a40968830a507119c2558486a50313743e0527f890e49f617d927b8e5a1df293cc46d09b149de8d18298a4eb1f143cc853ca4e71ec42d85271852e034406282e2a34f10ac8d3526f803600ac10a526da38a16c2935c2e91fad421e01c8073210e1efa934c69b090d499e06880c505c147968f287c0a4cb480c2425263857607c41165261a162404e8099056a4bf0ad492c426b8c3e1c943da826b05fd4976397832883ef07dc0fc8614a4b7020c14f9066a4b307a4116525781fe0e2416e5255810a10b43c8525384823bc2928c2ad0356412a927c0f504f202b2926c62f0ced492e07f81b101c149261c482dea48f03fc922c1b301c11f0e15982e084ab0acc12a421384ba084a12ac27703d60952193c65b064e1f0a7b7c3710e861d1439287cd1edd1fa63f487c8a4873e1431f52418a3e150a91fc40107fa369a91ecdaf02be365a00bc76b002d48ee08080f31b591c1e2d68706a473015c0a143ef8d561d2c1f750c3a186113a91bc78f0fc144de0249136a46b022c15e80e0826b120409a80728d87041c0858d98826b1b0c09a5233882a118a918c6890d4148be3a18370a05f017c817522d834205a4855814ea45714b4914c6390c29489e14f81df04be0932912c4330aaa0ef2911c5b124430d34122833685cb03d405642df85ca032c16f521f9fa21d1290ec35d05de0cda90dcb21143e164c58952198a3a14fa90bc467094e121a90ac499090d484e23392128fe713a433c85030f1e1fca909c4a70cf2121c3bc87eea42319fc3384147821e05fa0a0c147003a0502907c46d092148362618496a41711242f2520981ee118a903c61f0f89481607b80aca4071dec3f052018b7646e28ffc7770f2a14f42fc8484a3fb11b424a51fb869e0cb28fcc0a723ef05dc0ce51cb8c52472a8fac6810a3147ce3e287b10b6947c630785488e1f1eac38751ef8e663f4483251ed89ce13528f3c4a923ce121a8f5c6ef0fc147a60bb84d4a3cf1dec3e98640a3cb1de424351e38c5219028f0c2bd06d5477e1d891dd8e9e1dba8edc6232245476609d8494a3af14ac29480348313137c0c451d588da134a8e9c3430ce147463168641239f25141b851cd8392070c07051cb894a19028e4c1310315471e25491b6a38b1ec43e251c3869a0dc28e0c6630bd61902197c7db05d21cbc19751bfa0d618f28dec2e9065d46ee0f58256a373021404191b2a36f41ac3204189810201fc0c451b58f9a19028d9c51f0b6946c6030875d208e4034825800d043d46be042842f0f21433604390cca35b007410751ab80ae08528abc10122ad46a63568756a34f0e648d2c3bd21e201d287dc1b3020243ea3efc05f09421f7c7da8154a347188c10a51a1807e03ac1208074a33f00fc1de90f100e5467670d855d1c19466e02680aaa33306d408a817ea32f172c20e5195819a032c2f151938aaa175a8c8c1a720ad463e08781ad031e05fa8c6c0e9008a102404b518b81fe45e48205189835e0df40eb4289a2f240940cb805305160a240e981470c4a145a8c3c37d230b06c40eb5183893605528c0c10305c145fe01e8074a2fb10ec27d517b8062044408983c90ae315c42bb8614a2f340940cb80530516051c3129174a2ef0f241f150ada15a) (q (ReplayFast.packedGroup 6 0x59c8de5409806200840a1540788ba0382a02c6210cfa19c2847d08f0c8146ce2dd91b2a8070c8464354018242059c0ce4fd99fb2450a9ffc65b24d7187c9354fd5869e41a47ea9142a7fb1dec3cd53fba0ca3fa483453c1a7821fba9fccfdb0ced4fde2548b04a7eb19049f9c7cb0e4a1ddc9cf53f18bfa121a97cd2f90c854ede32b93b6a7df0d3433b53ed8f9618fa0f3c7b50f821f2c7e881e70c7d4fae2ce852727d5480e901848aa7d718d42bf53e98f5e4f9e7e882fea7cb17445f653e38ba22eea493c131025a249a9f0c5d116314f7e2c387caa7bb487c1b953db9f3a0f8a9ecc0ef0d6944162c99104a78b119c9e253d7804208528f3c46723cd4f5601380d704b548463109210a7a7036c0eb53d1a37a3f6483153cf8fd219029e6c5210ba216da9e5c34f16854f262748502a78f4a9431e8b098c5a2c229e2c13123cf18b48f347f18f621fc433b53c3841a153a9e0c7cd20d14efe500813117854ef67e882faa777186430e8afea77306b407053b78f6a1f2c83453b58ab23fea9d9c6570f6a1f2c95253b185660b8a9d7c7cb0c794eb624693aba4f60bfa8f9c61b23e54e9e1eb93a6a75307c415d825aa74f0f2c2c153a5879a16242d253a3821e05120eac1ad03a94e862dd8be8a3e719642dd91f2a73f121c9cec5fd05f50cbe32d832ea3e7147c8f9539b8cae18a48db506ba0d6190a56cc65b0cb22b629ccc4b3094e2c1a58fc6570cb22c7a9cbc4ad236d4e5658985bb16354b2607692c88d23068c3484137809204da46dc58d11b549de3359276a58f0e5c963539381de0b52928c06124a11f7e0d487de86b70aa41ad51938866464a0a6c2ad029945ee223917a9f7b08dc7de4fbf81da3efa8c4c0ff23114cbe021932ea5bb136c96e533980c24ce29c8c1a502d9460e0d49182a46703dc919513f81d244fa925c2b7249548b6085922ca3f30d148fc516981d245a2125c2a904951fae21787ea8fcf10ac3f347e385561f8a9c7c0390fb91f6630c87d8a6af108c9ab538d85723e6a920c5bb24814b4e08a92d2a42f136c90b51578366455a3dfc0e50f7d4d562b293549f130aec7c4538b88260a049c4d1c5015a4e1e00f8021270b095c06f83f8a7071574343538182ee135a9bfc17709aa184c19e537d8102020c8de51c58196033412b803307f11c564828715111946e622482bf01c11c5630f91b90cb216e443487c500fe020c38a827303fe21428dcc6590b72172447891c523714dee1028272a6f31a6c7ba5377892a048417f5375898214629b9c17726b94dc61778314a6df04b4941536d8982483a9b5c58f0402170c90c4137890204da9b4c02f003a08529b3c6110b094d960758686a317184c18c431ba3160c6a1dfc395077d4ae622185e68d0f23443434f0983c64ae2410cf471eb216b4784481190222fe42e08b94902316f42dd8b90901b208440684a91021301e319862d0c62301a9b1c97d12c20eac4b553618c72149c2bf535f867a09dc7e3519b83ba0ab410e40f181e2466a9aec46d09a94d6e0dc8146a6b314bc01a4ffb8c523fec33a5357872e0ff41f54fcd83e23f32820c2df05660a624c9c1af01e641024c4c04b0a720ec22efc5df13122664101899e931307fc10089ac8bbf26244c98205131517762ee80df0bbd4d5630486030c1e3fcc9a9c2b504594d467208d310d7638c2855d0ab02d94d3e204804501d210941ca934f229a1d5c823874f0ee20ebc25a844ca69f102402280e9095612bc1d791dd08992ece25584af09622eca814c395084a1024022918d20521abc0a5904707754d360e88fb9039d4ace2e0853c91b718ac28e92b30c7d232e46d88cb095a232246dc4b30952236a9a5c0d5018e063c0e852cf8aba4b3a379c6af0de608229a4c6751ef219029a3c6f904394d16806821ea46f48dc28353438d3e40741115341900e207a99fc1a90942053a99ec34d06254cee0cd8670a673020c0f18688a66f072c19053358a924cce3078494a663462c812828106354cbe13280968f1313c43c486d487070e2c1c1532d83ba0872995c72d05fd4ca63168640a64f18fc7f482faa0870e248b84d8f854e410a693cd8f080a349a992c17705de0ce2945d28b20c9079e2f882fa83cb079c0f28694a6471d6c8238fb32096002c0a74d778a3e16ec29f4d6b9aee35aa990c5270a9d4c7e806821ca63b1d8c37c531b855a1bfa2c3c72505fd160e2c386090b054c663148674a62f172c053841ea62b01a403393118c16184c18e530b87320faa97cc7cb25cb1c9417c528f8406418a8d2d28f0c853d9e34c9064900f035440392e49d0b1ddc3c58d3589b6140a468c015000a4692440c03f00e621e61d888418e9e1a82403c819262a019c985929f0c9601a4189835d0cfe129431080d901aa13ec2d18f6710824be4742837d100d210601280190286232c440812d1ca9201e4038879112a187426d8657252d201e00c8027042a00940a1806511a2210440392e91a69234630f865b2622234298ac4c526154c4e34f875507754c4626d9296a53f18dc18f929ea61f0854986c5c90ce14c2e7f092e6a33f04b46994edd88ce121274cc395233d359603480651aca3a6411d8edca61308bc1188d74a60f49e417c53059a52057469b53039a7605746974e2380d2019c03293031a720584711530380d201940af815d1a55) (ReplayFast.packedGroup 6 0x1e347ba53978c324e5aa4dd49b0a7d53ae2588978a6b314b49ac4f6f840a3dba9e7c5c329d546d631493ce8fdf19e48da87eeaa3f136c57e551d8f961f243d68f7723663fac1f484e709ad53ae30d82050f824dde7e89376a997532ca8994eaaa3718e4a5f551382ee2e3aa75d4eb0c26544aa6ad06f08994906077844e9f0b08148db48319062190a241c48308fa11fc92048319f0a20c2278c0c30f0a13c2a45c2ef29164dc29f2d0bb0e4d43161a2802f29a928569f28bf48ecb081450a468d8d1a10bc3b283eaa017015c8624a15942a29fa33dd515201619ea9f8c4b5025a1f047eb877927e1546626d812d26555276a4e85bf0b762afaa8bc4af252d1fc63f895158a3e16c29f3c20527ce09ca414c1771052135aa89c177068a47a426c8fd329c153ae0bb94eaaa23136c555492b840224aaa87d307106149ce3e2851f24e554361b8950ba43e0beaa75c34529d65222a03c455280d0a560358294957b05dca6d4a9995322af2a84c39f0791507630d941ca8cb0eaca32527d825a49f27bcc6411ef219daa83c10103ae0374231539b8c324e6aa82c4c921dd50f6a1e8662aa07403c3ab55018596287aa73c01f29cd53fe7e694fd86060cdaa7dc52729f3171c2a454f7a9c21362a75c01f005e53aa9c4c12d271153d630584d8a9e7137426d8ae4a9e3033427d4c0d8cae196460654ef88820fe2841c4e117151c2626e8b7a83bf077c3468709210553b625b9454a38f1a143a683b095d7149c2a64a798c5a471a538ca7115d629e2914c19d01e602b28e0c6230a4e48a28dbd1c10e5a0be42fb85f1236d2ed65de85bf155525be5da84b912dd53ae0a194daa9d30b2c1b74fd3819e3f4a011c08900465362a73c02f0285539617a8336a9c702240159488813b040404e54cb868a532aa70c44109f5537e248866723e1537625c84ad1281536e1a294cd03620ce2835c61920d52bae2e28aeaa9b30ce419d808b05e9535e06280cf03ad53560b9948885eb0bd417b8034a9a70224043819ca9a314ac0fd4fd78c3e3f5aa67c4ad097225caa66c19d01e6075a8e0c7d52381532e236880526e605dc26c84411fa613ea7edcfdb05f55326a6485bd0b7e2a8aa64cacb0b8a2e62a63cc0b0b7e2b3aa50d4a10b7a16fc54f54c58c3e13749cd52238a421744911924ca98730242df8acca98353042de85bf1541530656485c5172d4bbe9778676a97f0d741778942a97b07fc17c54bb8b7e2ada7e9c0db037e3f4aa5cc5c725313fee27484ad1ff552de0f7820ea7cf4f9c38954b58c3e52ce3da94b18e860dcaa57d49503193a162538e84a95b1a5c1f154ab8a4e162c2a654a98b8e153aa53d495031550e648f835d287152962748feca947099417f54a1972a1714563549f89be13744e7549d97f2170c56353bda77a17ac2fb928ca5cb0c3c19f4f879f0e1f2c2fd92e4a93717c4983549982421294a4bd3df0c85525630f86eb0de23f4433185f705f5524e93c9218a923137c0c34a0d840a080c506548f8c7214bc30a548d840a080c509548b9f9a0cdaa11c60f0c16508aa44c33d06720af412b53bd8c324ef2a43c619236d521677582351af9508e1148588a37f18648df53bda8461f042f893bca90707fc5285241a88a4902a40c12109294a1694282fea8ff2c3c26f89b2a8fb0bbc1b38336932313944c849f1a8fa2e3427289f0a8fb137426f89d4935751f457484e5135551f626e84df134d51ee236947980ae1252a3bc5d1270a402c92654758c420bbc31b8614a8e7187c3da54718406321aa37c2ef067d490e2dd9243255551b61638372a8d74e14805945ca8d31e649b554678b861ed2a32d2ab252b4a543cd4a07840a080c5035463825a121aa30c12d283151663969458a8bf17043cbc3ab24c91d163cb8744a8bb17443178674a8b70eac8ff54598be20be2a2bc4a9179d515609693f4a8a703cc05454518c02180c2bf544f894236c2a26c1ff147d512e3d3875c891b12343cd4a1584062852a24c4e90ce9511e7e6891e9413080c5045445a4f20bfaa21c6570c52508aa20c2ef287f18e418c543d8e924202932c61d24c950d630e94350fc1120e32087cb0f2a1c94920848305fd50ee90f82fea8733f349b85437a7e20bf2a1ac77b26dd4e2693e936ea70f059c0c3537f868a4dfa95dc3a125754cae9958662953316ec54c53858a4217442d74a718b7e16f45384829a70a4e1c9c4834502ee20a25c7c34105de0d7419c4abd957a170c2e08a9c957b2af42e28b8e953316fc2de8a98a70b00bc018938496e712cc4ecc13127e9272e4e58b73138e13744ec4b7389be13945b949cb89c2136c27189caa86701540554b5593c613945be49c196aa13944e0542f8f361e74396877b285e0bf2a18c4b327eb4aa49fa49eb8c5218b44f5542f8bfa122a246c77b09193fa67f4863ca85b11d40be84d4a857080c90c5429886e0fe2a13c08f05355096395872d0ef6198c2fa848aa73b4e7424554238c3e46da742c4e91d0a485aa10c4e9252d507e1cd843f07f142ee85d87f4a83b196428f85bb28373ebc29f53eb80fe02046ea8dcd27d6020403f88f924c615746e15419a7be19023ddd3e10f75505e7f48642a36b18a48da5415868e4842a09c6190c362c52a08c91111d213a446e540f827a12529cbc62d272d5036159825aa8170af40db836aa37b)))) (q (q (ReplayFast.packedGroup 6 0x2054417c8e9122220bc46e84e9095e4d02417c91125e2036406a84fb276a20bc47053b591d201ac03384e9100e4bf47458e2902b6207a978c02500324bc40a1534b89b650c2978c0d901aa13ec23684d5004a00640c7813c9e430354034802505d252fc450489fa5da5562419c83323d2227a731c4dd0f69200e40192e69b2705dc6c8c345067122b621981dd2961205679088e8900723a4ad38f2101b2035427d860b102a569c3138025003219043e58725100647a4a074803915a200c305948120c9208e3988884902b036406a84fb282223a4ad388230c7218ec035806900ce019401280190286132477f8e8b1b223d8c731815b11aa2052411c8e311ae136ca9088229b1701ac0328d8b0aba364a790c4ad0972203a442c2e9065520f625c958a900723a443e80d901aa01ac034806509f6225427488031b163be4978883d071208d4790480391d221f444a84e92b4e12b4305888511d221f444a84e900d2019c06c80d509f639cc0328d691006056c71d934b09a9221646a8639110923562ae93b4919723a4ad280d901aa13ec47088cb11aa009400c881f028613240968e62ab53208c274880eab4f18dc48555a5922e13a44704faf9f5e4acaad1c06900ce18443048318ab43357c2ae8d7aa46348c403a5269a4d218f276ec7cb0eee3b72acfc06b00d2019c31c957b0c220c72acec5c92666153a476c6390b11232e46588d5094e23b2acdc57b2a894cc63359330a7270a949c9435b83460d6aaccc0a7232d120e2dd8482aa2b16eca8a55978b964f0a955c5bb25554cbe073932eaaef1724abb4b4d8cae2d32a09c61f282540a602f902886b30ac41ac503180be40c28b9c0f722e54c8e02f9322808f011c1ca853909020ecaa58c55d207e4b3aa51c0511fbd4f7613494a284d74f7483242698cba09a413594b0a9471ed43e087431fa2528c1b954678c36519a16dc2db05b2038293ed36f05d249f2acac5b90f81564e0989064ab23040482e558f84a20ceaac6d1cf0c7d562e093928cab130ae4923550baa165562ac3cc090b7a2e6aac2ce531afe056c73e47e98fd24a92ac1c087011a1072ac0c42d261555fe174834f0d314586305860d023d008e1a280890116033c0689161004555f629485488af315e430a557b8c7216129cbc4dd272d55e60d891e0aaef14ac105854aaaeb044c0ce53d381964f4a603c03502e653625eccc0717b14fe61a793f920c555ce12491faaae3092413749db93b616c2ab6c2e92ad9555e0ff9556969b196c32c8b4ca98b16f4a624b578b8a16fc5ab556f848a450a781c1b1163a075a751c08901160cf2750c34f29d137a67808de91d4137e60df83389bdf136c5224ddd9bba3c0c6fc82631d6137766ee825f04ca37ba6eecddd04c23a8aab6c34f065555ae06280d105b954ae0ba952aaad313ec26b432984920ca289fc045227d09660f58258aacf18442a451ad805e46b29d9c61927655596294854eaac7041c0a75561857a096a56ecadd14f9557e2d6824ca14f429c18c46998d320be2aaecd7f1e3208d477653bb8c3e4eeaaadc2c1045955661a78370aaaf53a490f9062aaab0fd420b4f279e4e3d3c3398f529f6311d40ba8fb12aa753bc26c4fb189a613541fc81751f61554631c95470c29553e01d8072aa77171413a52e9aa7635349748e96aa9b07fc831554b8632552608c8614963b032c064836a95bb2b741248b1caa8f0bc4aa3554380d2035ca96553baa8654eaaa3c2f300695516161822c9ef318a47bc53498c524d2283dceed1d7e08c46bf432d869e1c9c83d832caa8708ec1178d5eaa83360c78e82351de1106e053841aaa7f184c18a432f8c3e0cbaa9ec34f065154ee76c92e91ae154e60de8312aa6b18dca9a41118222044c30a5537825a3a12a9ac2f3062954ce0d8836aa7834f0476c82391ae1228645084e9113d54c643d9068aa5f192c797552d80ce03541b58312aa5711d426a4bd98c562f629e0c2370482357a949c61909524a4a98cd3c126310d861af8360aa3b47a49c0847307f1538e8828a40a50b081494254d385de538a9e3cbc3130a12ac5f04f85a18a3e145d350c5895212dc4b94f85896225aa0b7c2ef02dd07e6314862d17c505be0b781f89edf09143f84ebb82ee13620b7d4cb068a05dc9b9833929120cf40e4816f09ee009c91a47f187d216d233dcea11d8a16b475d44838a3e16ba22fc613092907e60fc81cb299507e6177949d08be0d140bb833929120cf433d834d03f209147e6808f1ede1fc424191e30f9654743888b1b26f62b1a241cb23159e302c5f182050c5a120a3f8cf8528862c6c314951d0fe24f1c2e793e10b163f4e31c85809f0b186c5918f85159d3dbe5ae8aab1ede2bf25eec6570cb22f0222fc2ef08bd282600d814329a520a61028a088f2f2b341028b208cf743141a29489033a007c0a1445fa9c62a6422f8bc3181a19ec5ee8b9708ce13843cb467b868a05dc19e8fcd048a52240fc803306720d345e194cb1052139c27b83f909b211943058c0f0cf6173c2e88c0317361604270858b28c905be1a2816f1fa554a69768676aa4f1d8c3b755258c6a5492a71c34502ee538c19c55258cfa131ca91c5a10c99538e1b38369068a538ca6581772912072401380e107e613dc9c04797977e1e5c5cb445f868a532c2e6940488af117c22b80e0aa43) (ReplayFast.packedGroup 6 0x1dfa579c5c323fd27a631084b7025a04a44d949418c4a25044f484b713ae049c57953458eba07741509344ab4b0774150821eab1743c403b55898eaa1d325d4c3cd19f52c1e07690b093d3188458386210c4a2ea409889e8aa7f188425a812d161d54be310862515fe25b409389e2aa5b278c09689b2aa43292c3108be10c46164c5e84971896e25c24b2c12d130925063128941123a04c44b245d38092174aa4dc49d0936340aa40c639063950c63128f8ca79704849e554178c4a504618a83190376552c0ac53cba0ca1294a0b535b89b24d6c26951ff840a23527add52f1eb53bee8ff93ae9def094c7dd4ee180a602ba76dc20311a93a762e4854a9bf303e40e84de5889256226b5c1b91bf135666f28d6b1ab137966f2823504623ad26f2ce9d04763b82003cef71df63b6c0038de49cf303ac1208e78a35707a48d553b580aa48127e1c0571f8604f40be8338a707171c2a85365821e044c26a535581160afcac843a587ea0e929a4c60b2a7d414e2ac82ad20a54d062199382a67b0e2487b4879807e0e5c202887925f94c562028a9ea5fb039403a52f1857e096a59fc24502ce0c9419d8b3ea4f749ec7618f1d045e3bc293dd27b047a08cc76c527b9d4e08dc74b527382021462904c61d09c61ed27afc67d0986193277ecb6127962f8a77acf5f1dea155477e4f5f8ab2155c7af516788660e54a58513b872a078c85bc43329611bce2c686f314d1410652e8a21040a284a819c1ff04022c522c6d03314b6163453050338b22164c5fb500780a252da379cbfd0b1e300a021c04304ca1bcc9974fdb845a0c247f9414f8216053a088c11102793e1e0f791aa9edb07c42b4822c9ecb42dc1674f63873210ac1de4f61807201ca790c4c31fc13bfe1f484d29df329ec8328a889dbb06e40bf4e8b810602046e24e0f885210cc7074e8781060a7c12f90069cf30a7c16a4e758ea61aca739c051042a083c72fc5c90a9138ee32686670cd241041714e2981f206bc0eb4dbf8a4e16742a54d8b81f62bea69fc1af29992a9e0278142927303e40eb4917887e0e6c1e449118aae4b4438087a90b2d24068d883bd11fb003c00a903691eb0ae486a8f9691d34d5492f854e91c716fc2eb48dd8746153246ac8d50bda526a46acf870c7d232e09884e327e92326211844e8fdf12b43f748b78c56174433a43a38c1e135426c83a329dd22ce4598939096624da459c4b9096e2a9a453ce7504c636fa450c4112411225633e84c70c9921be30d927290b312a476e91e290ab15742ab8f3e90670a849b2482f94ca208e2de8a368ed306b4044810120650fbe0d6817e812f172c16f40078b5a0a942178401012e0984003800507da09343868768812f100413085ad01de10bc1f780968d73017435c481f81de0b4422787750e4120561fe8988900f06a424d9562900710c48a647f781160aec070477f88560e641dd4381880a459a09ac03b02690dde1c083770ce11cce0d4913a8ba70e5424083ae8ab7208c3a144a3a0ca11ae93d9216865703ac03a428f824247f20f2c88b08d6200c0f2828f11ba0cac25288e926521f247bb87cb0e4a18b431d80d500d601a4033802509920c84a5f84a309d219e49a4834d0b9e0c7498a86110b121ccc45344a390b222dc48090632a9a080c43788f5093f172494c446b9006079414788dd0656129447493290f961c94316863b01b2035427d8069004a132419094bf08d6216445b928b20c6553409081fd040621bcace88f488d7129499487c90efe3ddc3e587250c5a1864035806900ce195c274867926920d342e782b10ba60c74173849f0aba3d946c58e8709460f5c0d3846b1ec203b42ad815b05f5156e3fb9030893f01ac03480671df239cc2ad849f0d29117e3a883b08657129419588e90c5a18ec06a806900ce009422f84c9297e0c6445b86130e675204945445fa6521f247bb806900ce4cf433c432b81ae01a403388152a590a3e147880f051e238443e81e5065604b426288c886570a3c470887d11c6036406a84fb1006201c06a80c71eda03540348067004a4b9c18983191e4252fc1a68613114213540b391ef06550a3e474828f112222542748806851f22cc14780d901aa13ec40188e900d2019c03287332b4a232c973881f08be34fc7398e7f0712215411a8e7888bf01a4033806502b636041bd845f0639207e48b863100d601a40338e5f1c7620bc1bd883306391cce06c80d509f6031c0eb88e9100e13a40348067063e0c64309881f0e661de496e849511ad22ce0f288e9004a00640a188b3098a5692459c807121520ce03580690c220bbc45990650e463ddc33a85cf0aba162447e482f9122245c034806706260c641a682e71fb619e240fc06900ce0c4c18c834d0c260bbc26a88b702ce221240ac2ef06310a3e40f88e883cb036406a84fb100623a4033806525e207941478815105e207e40f95a9100d20be2579584902b2384328867f25cd0a3e0338065051e203c25c9584851f019c03284ad2b0a56a47a741e5a5e2036406a84fb11d201ac03480671222195c41786190c5220548f187c91eee20cc274867925fa3d8c77f8e8b1c520ab424f88d5020e069c0ad905703ca0a3a419c82f122220548f187cb0eee18a447492f101b2035427d80c710fa125c46484db101e04b40e8928b090e06042328832902b)) (q (ReplayFast.packedGroup 6 0xff46d54e9585461ae271fc0ed22562322712c6cf203d375e6498c6b191a353462b4d8d872a48926b7c623216535b62648cda9ac3111c9254d598c4218942644d4f9a3634142ae8cae9a9b12740734d498c42569a6a3c0e5210d34b631083211891348e310940298c70ff446485ad16171dbc3b183ec91930ff44644a4381da2c2a4f4c0e7121f18843128a43121e129c2568afe921f290c310890f13d1290e3118621148627a42548beb0406295a521c6230c42189425384ad148528fe51f8a5d09522922517cc751a02318ca4d80e6942f111c1e44a099412155c2ac8d06941332c42aa8ca6921f12a45874903a0de113a47fd26324be0a6247dc6210642309a47bc411283d23ce817932311df004c1dd48bd91763b0c77882311b0522ee45d82390466353245dce97047e357a454d3c12a812296ab3821090773564454883b114a3564454883b1a9522ae50b8a07145d22a66ac823d047e08cc6ae48a5846e351a44dc4e309ca2dda435c62d2525217e23384a9090d2036046808b01120cfc30984d88fff049c9de40cf8982125a003c0cf018a217c0e78089011a13640148159000e0d1c94486130c160df483a4007819e031442f81cf0112023426c861310a620143ff84d7222a00a400d813f000e18ec7ce886b019e00a40ac808b1c7e38944068d2c90bf001c31d80d1019e023401680290036022426c81590c16184c42f81cb00460dac1908316901b057c40648638b021bca42fc0cf0052201406281d706922822003c007121d034e06980cf011a0224ab44857810e022c33386690531001e2c5929f29ae001c069802d121e54941e4485386823a8a423c5cb1f1920fe30686110afd1a2e26f90bc85bb0ba4a854007800e0344062890f107e1a2c16e82e325110b76429883f018a034416e823f04820174046808700fa006c045802b0112083c4238ea71d5e3a347568dd71d3e08b4183830308560e6407285531cd23aa41de81a105521a4a345c853047e090431b883f01a2031400d808b005602242c586690c9e1a2c42b82dd041e211c7468e9f06060c947544857819e031442b468b819e031434588578696073a345c23f0482017406880c5011a021c03e801b011600ac04482dd041e211c7468ead1bae3a7c7578307060610ac1cc80e5007239a4a378ea911560684085885f0552091c345484781a2031400d802b05ba083c41d483f8b164a7a41dc239048208fc74a4007908e00ac068822d10ae20ec069858b0bc2243c31b883f10c619f432688fb0a26001a431c83f01a603442f08863110f171cac148638056034411680d3018a118c47d8007800e218c6b6486585de3a8a003c08b10ca023477a80870aae1554003486590ca155c2aa8ed490cb3c2c2ac8ed690c715646c6485b811602241778fba90af0344062858b05c64a7c48748479076162c423801b0056162c1078aea908f149c72f48458c1a4d9a421cd9b0a72369a41dc83b107f031400d8f9c9077352406880cf0b1620ec41f88ff120622a494f836b117a0d3c068801b005608b442582151ac208cc6a7483f90763524691858b0ab220fc2c7885701a2033c015929f06d608b442d8843108a358241fc0d1019e00ac47988f7114a4a7c1b588bb069e08b46b0483b9a92348c068801b011600ac04482ef1f76085c43285591076218c423822d1a8d20ee6918559003600ac10b8d490b1e0344015822d107e20ec1028d4690cb006c015808b01120bbc7dd8217123e034406288ef110e2194102822d10960b7444d8d469a930234044858b09b2182c307857f01a603442f1487781a6033c27d4845803600ac10a808b01120d3c45d8877108a080c6a083251a9122c604580891161241e045808906860cea458c341067521ae4358907049222c2691c90f010e0344062801b011600ac2c5929f042a354469182e30521348e0438d23011635bc131956b107608f46b955afa66652a2ad6c6590b7a13943da55ab806211cc76ec4d91dba134aad4c34304f20adc19e81b701c154fe3308edb8b263b6aa97c3432a52094ca725529806a05f4a6c49bb89ba13944dd53c38b924f0aa90c299290703d405554718a56082ca5452ab869e54a4aac412385d6048c17d516389be1ed2815c34f0ab655624a0c623128132461d592aa92cb18843128b2112ca2f0a621c5530b4930762e088d4979303b40758cc8977343742c04151820e0542521cbb90406290a585c073156b458c3544a77943a2c2c1008a76941b2834a418ab4973f2f245234941850a0842358c5fb05f104ae3aa878081cf25cca9080e7096e12e409586b113d225048808621039656a41908ce118920f6c1ea8b3f99b24d3c66a49e98c4618945d68a3d04062bd2358cc430d6104ae4b9952101ce12dc25c81610c42189461383211282072c5cf40e782c2057431186210c4a27a4a38953f14862bfc5dc8203025654bc0738c2b0d6325a464540e786da18943108aff0c462ee452182030cda310c6138c1f06f60e2461480e70322425c60e8b3f1845039e61282a30c4618943108aff1772290c1018c1f042209740c08c1701ce024c81586b0988744044b48c43192e0f6c1ea8c91269e3232a97c621064231c47148c26a8e3188c3108625039656a41908481184e290c57f8bb912d251c24f4c9e92a5d56a631081cb2b4f0c8466951ffa1e2) (q (ReplayFast.packedGroup 6 0x36b46d580ed1d5a13b42284a4f9f3a3472488c007122229267f58da492230a8c1588da11b6a040c21e90dc9087497ca258d9a8b2b03fc881430988460e5c1f6407b861201ec6d48599187636cc2ca8daf1b4e0e546d189691f3e210c00f83071b2e12744889545207e36d2488caeb14910c266d189111b2e01ec6d485991fd6369461d8db3000e03e403289691f3e366c421801f047a4a4c6d08dad056a4cf41ec90fb045a36d46d78db126c212743398bd480f7166461d8db301f201ec6d189691b360f4c11e8da107120c2471d832080f701ec488cea90b3101ee61d8db30b32019407c807b1b6206cc003844521ba36843fb8ed480f724442cc807b2b3524466da85991fd636943398d970b2a36bc24d8a4e8b33367461d8db30b3236d47b68da10d76366c11989109edb30ec6d9823712d23a8e6cd8911908624422cccd9d187636cc7518da1046e16646d491831dab367c4b48d9b0522097c5084599987636cc11b85951b5e369c1ca8559054203e47ce8969006e366c42181dd0b31165661d8db307b225a46d683d31b3616546d44ea3857203e489582e298770f546d48ea31b6a552461d84251da930ee6d391dd1b3a3a8c6da8f6d2022453461d875c8b2b16546d34815872e20528c1c44701f2019404592a7057e36940709103055a06cc0d68d971b621b0c8c186d31877403461d81dd043a08bcaa4cda3271a36828c1d18307a636ba876c0070ab2155c6d490ed1b6900460d3805f25f6412c82a86fb0022089297dc00b001a4beaaa0c29f04be0b42a85c1172a91526e211842528df36ac48b8da8a8cf3fac6ce544f81060aa48254453816a02fc2128423084e10a46d48dab1b6236d404689171bca114c6d050eb85420a9c6d090eb1b3d512e11894039b460c1c6ce53c1807e369a9c9c3071b2d4cb608a8158a63f365c822d2d31b313db614e829f05420a946cf8d9d1eda36d274ac22f03ba0a842218dab084a4c7c1cc9045077a15646d94a0f9b4203bc11d803d00ea1a7c80e8a0f1b3a0a849964a0f9b4203bc11d803d00ea1a9c38f869f0eaa10843e3855303ea36d422484431b6236ac042877f0942365c969830f1b3236940d18e9483eb368411d80ef054a498c168825f1b3d03ee1bc8da280f707a46cd807b03ea07c46cf81fd01f63684148825f07aa36cc2a68843047a283a98fd31f0eb947767518db5058615a4116801f1f3d3a8e8ee8ea31b4147766d38433202245343ae900d0d76366c8ee9367856a464a8eecd9d055e15740ee82249d4703e47ce8da7202210cc01083dd1b5e0f6c8a68dad208e03bc3b8844f08a20fec73084ff1d45464e838912b8712368a822c77f202340448228d96a02312741ee8dae8b2b0e5421280070b2a464c29c8da101de40442ac8d9d058644ac1dd9367088636ac46491dd10294d9e07c8065220603846cb81b3289d44ae29c804b072a1d5c3a78815225636aa949c23f047a34748c98da0a2571d7c354875d0f4e496c68e85952326110c6d0912b0b2d496e0768074a25715546da85591b3a0b0c034875f0d52411c003842500c603bc8d0912b1a3a03e4070819f0362412c1518da4a02340441de51939b46165415c80f91f3116566d383951b6a1c842aa92251b421d7435d87a71086165431d90911b4545160778450a257154c0428dab0106367c39092b91b69446e12f911aa1671ea46ce80ef0f6e411c3c3843300c61f1c2a9926324b2367c160925b1b4a421e0d3906f9b2e3aa61838da28f8f3aa43e3503f8aaa210c9129011a896165a7f5c3031b453e3611b822f046a36cc6cd8d1d0f523b561ed8dac8f5317544b48d1c8bab03bc15782352681166e0598557046e363c380873f0b3616b476a8daa8b370d342ab8007054245142ea8433085210d46d48dad1b6201ac2cd81e31b3e0af487d459b8aae08dc150821f0e021ea42cd8feb0fea1d2437d871d06e20b5276ac237033e3b54225923b087e01ac2ab8237246a367c6c7901d0d3e369c8d083cf1a393b567858ed51b493c2e0d581a31b623bd62678d989dab36b43908da9073601ac2ab80bf033e001c1508c3d1daa36640d081a51b2e36c4265891702b20074aa882230e020e8c3ba83fb24813b5e7b98a689dab133c6d881a91b2e3abe1828da2987f36b42a982a10002438c2128429084e36a46da84531b610006000800d2021114e0d9844500d6159c6d9800708a643ec61f80e09d5b021421190e2987f03e42b3844522220f9a229c5671b6615ec6ce82370542154c15f8d9f0106078c6c790370e021dd40d9844509f613f42878dad0846114c6d583fb283d1bfe6cb923d0dfd238e6d2830f1b2d1c8639088e3187e4e4a471c8e3187f090411e8d1d187725a46cd48e38e42155415280ef084a018c61d8c3f05a23aa41de875d208e1e9c3c387710b2e166c8c985db11c6490422884dd28ce1f6c3f687ab2402412c1a884ed1fd53aa61ca8da68e43155415280ef084a1c7438c8721208e1d843ba92250782176c920845107260e6427483fb1b563a8ea778db09c1f383c6d982330d76366a707cda707aa0f6c6d48e0f0aba0e5481f87e29d3f15741ca8433078529ce8f78884933353a490f94bc926f12dc25c8bac9233246449b899d025a266249bc127025229ca48cc937123204c44994e5da47e3972730ce9f1cc210146d64e9f8812) (ReplayFast.packedGroup 6 0x36c405a86e30f0a05ac279818109fa3eda385c433085e51ba2becdb5022a36640d1834d1d5236740308081022e1b9c082802f04ae367c0f183250e16093c2d68dab21d615f406150eb80620094014800b084210a41fc94071b591c2e082870b0afb1b8c0b6425784b64b5412b45758aea15f430a504d8646096a818c02f04591b9e3739031230636d27dac1551f6a1dfa818c6e7053a00bc818825b1b3e0aa4524503180520a7401286e7006200740178c3d05ea11d411685798ae615e261dd2d51f9a0cfa373c0250052367415682a11b4a36849258d9d054e367c14e802f04b60abc6da84431b5611246d88025187636b41538d9f055a36940828323066a36649c886e70ed64d5c6d34c3b855e36d4005843d21d50c160d583051b49158e0d481a5263d13c602e806b09fe109c1108c3d0f221db4818808d073610fc1e484f10ac60074585c4752aa113c602e84ff0442002c278849b02b2365a471c429089636ac73090310b5a0e5c58543ed80660f2448b8a17084211146d58db51b6202141f68d9d03e2367c2d688e307a20f546d78d1d1b4e48fc27f839716163dea471c1f11b3e0aac0f48d9b1b6208846d9807b1a3a08fc01e904d0e7f06a40d588e287db11146d8842103b60fb46d9901f043f155c1578239043e1c043ba873f18750fb61e883d51b5e34746d3923f09fe0e5c01f8f7b25921dbc11887631b360fb40f585ad1b3d456e2d286f31b6544ee1789423291d43fe2148433085e36b46d48dab011a1f3a858c56924b141fe21482b1209541766d29045834e365c0d19044a0a7002c0ac414d8566053281fc235065540c6110844b1b563984211844c9f370ae482e4f999f3236744218f8d1b413e6601f83950866154c1de875f0d52129483f8da101d601cc47fc3072479210e03d8d1d0206002c61e8d9d108608c46d18d9b24920e24141c287050643fa421cd9d1b463e6c1598d9f2276369a07dc8430356369407d915a9087088421980630556020c06187910d7e3ecc34f875f11fe3e642ae8d9d24be366c01e80751086365c25088ef0e653e6604182ab086623fc031822120ce403435f875f0eb23db46cb88430fc6367247fc06304421afc3af800b0aa61d647b68d9702b20bcc08c944b23824da46cd47e58556557a361c5530d86367415a82e305c20d1c47f85c90b4a0c7c6d146c38aa615746da84491f2d16669c68da286b7498c6ce43598106097c8024153a6460eea060d00d1e11002e0608dad0016109c949400b818236b4110800b02a636740cf8599035e06b40d88d1d1b2e36643618da501020ab48719031046a368c1ac8da1271a36d2110c0ed203d002e80f800b02a655a46ce400b8aa608846d3903f02a63674030819f21621a7c36587910102002c6cc9057036a365a110c2211b52054c6ce819f07a236cc6d38239007e1ae404292da84433e640608dad084a054c6ce8599035a06cc0d88d1d1b3236c46d280ed09421f92060d01f29363e640608db304420f5c81f422186b6054c6ce80db0da64034110823523263682110c1531b3a067c06d931b233640240758d9b1b3e36840a6c277230103060a98d9d047206bc0d681b11b2e36646d280c106b605347d980050d4a01da060c1531b3a03040d78d97036636c40d88da504424cf46d44221847215642509053002a0882ab4c2ad293555268588da6a93706c46d241f783ee096a060c1531b3a08e405a81b31b6210c46d480c10d3e01e499ec3cb207d030680e80c102a6367499e855304454cf6949842d25b7245c6d5503b81d6407e03d8d1c940b0a9416a435b835e06b46cb901f1b31054e754807b02a507ce2b7822c82a7054c6da8d9706b634720a9cd9701b6054cacd8da91b4606b40d981b11b321b0c6d88da520761cca0a9c1e903e2367c0f98153019206b40d88d99067e36946d18325267a28128eec0ed209b109c35c4a059b3e366c6d0829104be281281dc6cd0daa41343af903b03b607a40f88d9b1b3e092c12e825f24ae368281dc22d2b36154c6d48ed588623db20a9d06f01b601ec68e815306b236d481d81ad036607a492c86c31b62566c2a98da90e66128421886d50ebe0f020a9c19f01b634740a9925924c6366c81d8d9f0476512c6da8083055636846cb91dd22e236b4a4d80ed035a1b0c81841539f323b546d985691b6a15bc6d4843302a64a4e0d98db0a3bb34746d1823b071236820a9cda90942154c0cf81530daa1d7c7b651838562292276acd1d0192036c1208ed51b4543b67da8152a0870efc6d3503b9b3608fc81d8db289eb126440184f50f0a1d6a1acc359207f06bc91e4359a07e0d646d980db035e06b40d981b11b2e36646d88da506b6368c6ce90ed01d603b46d090431b5943b63f284a107a236a21acc1af247a0d646d1503f886a40446d881bd24790d6680883591b3a0d6c9c95011886610a46d48f9f879636b21acc55704720d627ccc1af1b2d0d66157819f035a06cc0d88d991b62369404082230d1e1bf4075873b06b236821adcda300be032406d835b01d63b527b6c4a107810d6e0d88da5056206cc6d88673086a06b46cc8081033e030c35f873b0e7e176c2a9926306b6367a76acf991b4138ee13b82e08b3701ac00380e1246a0b0415b8d9f1b3a368404181e321da03ac2cd92da98770abc11c8421088a10e421f85db1b62))))) (q (q (q (ReplayFast.packedGroup 6 0x36d42ae857300de365c0d484a10dce041412592fb20a915ce08d8da900de365c08282b31b3e178439944f3802236946d1837920e10f0e08f8da100de365c0d4811b1b5212843738105057215f482a816981863664017808302d2367a08fd01f207601bc6cb81a9023636a425080c31b321b9c0178235022e15746da811f0106367c15f816982fa096a08fc06f1b2e1b9c0d4811b217e36a208bd1b111fa0f0a061c029022e36840618025001640ec27980e1023636a408f84252475047e040811f1b3a01bc6cb81a1022e368481d81690aa6046c6d486e7020a4154347849d046a08dc6d78d1d07ba36ca08bc1171b6a0094014800b057215f487284f3822e36d40378d970342020408d8da900be1b9c210844308921afc6d58db10ebe0e6425083ba82d33684061811b1b520094014800b09e636840b48da52076045c6da806f1b2e0684040811b1b521b9c0829055094205b61888db082d3030c81d802f02da1b840b4904d1b3d05b608d8da9004a00a400584f28187045c6da811f1b3a01bc6cb81a10dce041416282bf1b4a367c19280c302d9045e08b8da120761b7a08bc573023636a408f8d9d00de365c0d0810505660adc6cf8da5064a045c3f146df823636a4219806f1b2e0684373808100be1afc3af9067201a047c6ce855d044915ce08d8da90866047c6ce855d00de365c0d0808100be1b9c1258355a0ce1afc806875f044b4524112424b823636a40378d97020a0094014800b01c608840708dad087610dc6d887df1b55047e017811f049640ec9a98da08497092c1aa82bb0582367c3708da486ab047c818424b823636a40128029001610cc2128db51b5a0b0cac8411f9fd601bc0b39161023e088481d8dad1b420ad48b882f320e9047e6d2811f1b6615a46da811b1b5210cc3708d9f049605a608d8da900de365c04081a1020a1b9c82a849d1b5e12846d8805f20ce1cf484986df06aa15cc0b446e1823636a40378d970102068408286e720aa12746d784a11b62017c833873d21261b7c8a991250ae706041b6911289e71084212923b01c1047e037811b02ce162c08f8573006200740128029187a2c2a125c3232751047e8b0883f0afe183c08f4213887236b208dc06f1b2e017c373811b0842111421f84391b6236ac6d681a9010a088435f87751192369a08dc06f02363ecc352807b1a3a1b846ce824b1b4213cc91e83d10426369a279d03b2a91092e017800b04960ad427946e180f6347408d8fb30d4a1b4c80686e7099a1b846d080b504951b8603786e70ae208e46d983d1247a55222b8c00500e9133611a903f000b001410e411b80de365c018800b187a1b846d286e3016602fc0d481a1049636c46cc8da100f6046c08e8d1d099a367411a83c90dca15c46d6923b1b6a1be61e6859b1b651b96373803100160f242a982230e021dd422884fd09f5133616084cc8dc71b846d2806f1b2e1b9c0828031004a415c03d83c91a3a154c91e83cb07a2368c6d68db30442114c2b583031b391b860378d970dce041401281a720ae01ec68e923d07960f446d38dad1b66114c01f82210496368412086d190a21ae22b5c23900021a3a125c06f1b2e017c3738105006215ac15c82b5056e0acc6da8d9d1b4a367c0d380830496412c1108dad07960f346d985571e1240341e786d31a3a48f48c845e18da23c222b5c0250052002c87244cd80de365c0178c3d035206846d88d99099a046c2ba822c89e743fc6da857b0459092e37d912f1e11084e8d08db281871b9439e870d0dc21bec0f1824b043a0b2c892406f818601bc6da82c31b3a084c15f8d9f003a032c15c8da1067f402411a8a4e8427030c0378db5022a36641628da5057e367c19284f3020a045e2f086f880df13cc06181151b32020408c81170dce30f41098da105660ad46cf8d9d0dc61be403785531b1e383c68e82391b660cfc2b58da8867f36740308433212608844218dac80df1b8c37c80c30426368415a8d9d00c204546cc82b71b4a0acc6cf832503c6045c19f84f301021b9c38590930ece36a42ae92cf1c1e3474037894e8ecf030c06f803107911b8e08a8d990186084c6d082b71b4a0acc6cf832509e604142f0c6df02d9084ea018213046a3e3411b8d1d1b520f546d94597a7821ae2109d03b0dce007401785e1085210cc3858dad1b52154c1e783cd1b4e34746d991a11d461a9c38f87a705a2084c2cb45e1a076407c27981151b32020437380c301be00c42f08da90aba1a3a2f0c3c90aa6438a279c0c301be032c08a8d990232045c3738031004a00a405980bf034a068c6d88da51f4e01ec92582c11b6a34746d08d9d046a13cc9a08da889e7002c61e859b1b6615ac1e442579b56154c48b40c381863abc6d240c381861b8c08a8d99069a045c017825703460414192816c818713cc2be81151b32068c7548d9d00c2020408c81170dce30f406185e1084a108c6d48dab0ae2245a2f0c11709e604546cc81a301021b9c7548d9d00c215f40618029004a002c21080e10ece36c437e834d005e36b487e80fd1b42347411a85e10aa6363c12b4767884e48ea2bec0250052002c071822101c210f46d644f3822a36640d1834d022e04140128029005e002c6da857d01c608840708dad087210ec21b8da91b6236ac33984f30ece1f9c12bc2571b3d13ce1108dad0876) (ReplayFast.packedGroup 6 0x1c2c6cd803d029636a42aa8db500ea110c224869f1b5636c43aa877f1b4612849c9414b856a01ec68e84f30425047e08180070016155c2ac8db51b520ae414a410380f6347408180691b3a08e44248da30206047c06b9098823f162cacf410380f63474081823926ce3672081c5991b6a001c03d8d1d0016047c6ce82af043e439c0708d9f02060adc6c78da5203a1a7c03c811b1b2e48f40d390110ad5047e12a85991b6a001c00590dd08420f1c6d487331b5a10dc21d89111b5636c403d8d1d073248943ad873b010a0ad439f8759023e0c3c0a590708e6701ec68e8da70afa00fc380c75f0d52496a12ac00700f6347400582551b3a0d6c15a925f1b361c2c3808da90f9e13cc6d6470b80f63474754811e8e0f3fcc116470180f6347401e8421234e01d46d5869f08821d546d88f6d20dd09562cc8db5000e01ec005821f21ce03846cf81031b1e407434f807b1a3a4f0403a421f855e001c03d8d1d0016037c21087010d0e36a43e78445087e36b46d88dab1d5a087c0d281ab03c636646d28d9f066a09540ee8d9a8e0301ec68e811b023d1bfe03d8d1d047208fc6ce925f1b351bf603d93c11a391b9e02890948dcb36846cd86e3856638ea370c6390afd1b7e170825d0fc91b4e15084250ab245143b890470df6452a2f0d0a31b6115f621291268ae336a46ce85711b3615f46da85d5203d15c61508063044210843d48db5088611246d58db1010a0e642b1890120ce1e448258559201a1a7c8238db3077612646d7857107ba34722bec2c71d2a283c68e43599b6a11246d88063044210840f481f11b36367c14f873f06b115ce6d0903b088e10fc6da8dab045a07a40f88d9b1b3e08f438344f3a4be366c01e84f3087e36ac1f68db3047e38fc6d343ed87da07ca279c0ff00164ad21cdc44507360f22266c22105820aec1618da51b3e36d40d3808320fd0e6e110803307260e6c6d38dab0846498caa28d9f18c636d21adc00b21e50d56150833f8d461bec2664311889608d481d8c3e8497365c0d386fe844b10cc152903b044a367c041824b1b3a3e349a0424b9b5e0c0c6d283071b2e48f424e81a711e50896152903b044a498c7c68d9c844b4d041ad41698b3236846d9843d001601ec0808d1d02d208d46ce8223858615a495a416987ae36bc81d843d02d208946cf869f044636741619014844b01ec68e80110016129403c81592479088e80e900882d301ec68e8101087a002c04582bf26aa440c0358d971b520f5c6d7923d093a01e4878877f1b564ae42a99042829736941b690ae823f047c6cb8007207636841108dad001601b408187cf1b52038c0a5916d03ae36c4250880f1ef9052e81d912b1b41047e81d8da1044236b4005923d22564142081cd1d0206046e0089052820740ec6d082211b5a002c6cb8da30712040c828923c820740ec6d082b51b3a08e415c8db50aae0acc6cf8d8f203a1a7c37e8fb30166415c00180768187040c7cd406f811a001c6d58db308560f346d44011823636a40618d99002210c421585e11b61004608d8da9029636740148025044a36d408f8db11bca368419f807b1a3a20cc2a9806f1b2e1b9c02f82230022092c0b4913d034e0c446d2433f844a36d40a58d9d023e36c4012802900f6379468e82351b410896008811f1b6208946d0822300de365c0a58d9d04961b9c08d8da90aba13ca112c11b1b52052c6ce811f1b620044012802900f643ec68e85d51b590046111814b1b3a046c6d4806f1b2e1b9c19f82251b6a15740088da5056e0af46d08d9f1f1a363c380875f1d3e369a19fc2230296367408d8da900de365c08280b32076368415c82b302aa36d46cf86d30aba0302112c22300de365c3738105058a0afc6d28d9f034e3f9a111c14b1b3a047c6d8811b1b52088c81d824b1b420ae41598db51b3e1574784931d0ae5088e08d8da900de365c24e8daf0296367408f8db1004a00a411181a71b4a01ec28686e31a3a36d411290fb1b5a17546d0924706fa4b0a112c0df2221088e08f8db104460cfc6da8169089242d40378d970dce017c82586fb208e052c6ce811b044a36a219fc14b1b3a046c6d4806f1b2e017c373855d0dc20d52111c11f1b62030c6cc86df0afa3684065814b1b3a01bc6cb805f0dce007482586fb044636d415f833f1b3d088e08d8da90dce15747c682228afb052c6ce811b1b5201bc6cb805f0dce0ae41598db51b3e1574041821984323c220a5c14b0576367c04186e7056a368481d806f1b2e017c1608da5034e1afc3b582c31b6a047c6d885738186366408d8da9099e1f9c6d5414b8296046c6d4806f1b2e0414818855307821d6c7d9921d1491052e2b9811f1b62030c6cc811b1b5201bc6cb86e7005e1b940a5807b1a3a133c6d5857d1f7d1b9680f806f1b2e047c6d8824b0dce0414370902d034e2922371c44922211b8608f8db10186366436fc0850bc3133c6d54573823e36c4012802921f636b2125c0250052002c071822101c210ec6d6411f823e36742b982c100de365c0d4811b1b5212840618d990dce041412590550106367c19a93a8849700bc1254573823e367401785732076368415a824b849615f62a9822c8ae7369408d8da9020a01bc6cb87330d9e047c6ce81a90942017c3739055289e367c15d8168878719cc472411f823e368408d8da90786)) (q (ReplayFast.packedGroup 6 0x4603d8d1d017e00146d480fb000636742118dab0622245a002c005017e0042002c0051b5a01ec68e80fb2076000c6ce82a1046a1a1c2ae855902d236d2008c0051b5a03ec0018d9d054201ec68e82352076002c008855300f236d421e8687086236c428784fa80f301ec68e80fb00063674150823520764d02008c0fb00063674150807b1a3a08d481d80111b6a157421988f90d1d00460028dad01f6000c6ce82a100f6347411a81690ab23ff46d592b91b3e363c80e869f029900161db80fb00063674150807b1a3a08d481d800b0baa15c42128db50d0e154c0088d9f01160afc07080671b2e01e43fc805d20961ae437d800480f3069c0a58da48023000c6ce807b1a3a03ec11a82a1084a40ec34385530baa36d41db8571002201e46d282c50206052c6cb916f011236640d285e0829706a40b64103800636740f18083084a01ec68e80fb054208d481d805d204101e60018d9d03c6020c212807b1a3a03ec15082352076017482290208007000c1618db501f601e46d682bb1b3e020c1608da5053a052c214903b00f6347437e8102829701ec68e80fb00060a7415d8d9f00f236b404182411b66052c1108da8829715bc0a5839b1b6108866d3807b1a3a368c00182c31b6a01e46d6842901be01741db839507c20c1c6cb84cd208e0eec25091111b6101e600182c31b6a03ec03d8d1d00f209046d98da3079a0f5c6d48daf1b4e3e641124079853a0b0c6da82bb1b3e0b046d28221207601ec68e800b0446093c34f871900f20b546d1836d20a223fa127c083207601ec68e805d0e0a1d2c3b087910bb206ac0d183531b62366412784cf002a1fac6d54223853a0b0c6da82bb1b3e0b046d2822100f6347481d8433085e10d46d48dab1b620f346d98da723421a7c353871f05aa0db48ab818122aa3bd2110c07b1a3a40ec041805d1b4e00fc03a869f0d4e1c7c16882d504ba09246d1836d060e365c0d38791086a36c42879157299628aa10fc03d047601d435382198e3e55020fac6a3029b46846d34103a10e1ae2001c06901f640ec03d8d1d00ba002c0018dad206a36ac042814d1b52040c2158399048208ec0b48d9b1b4636d492c8303060e0a942a98da51b2e069c824414d800636b4034800b0872038400383cd1b65040e0018dad00d2002c0818db108761fdc0708d9f000e05a41114103885602140018dad00d203ec81d807b1a3a040c0b48db5054a1cfc3ac86b90aa600f492c8d9a820703ec03d8d1d0016001c070843d1b6a155415285631ff9000e03480fb058e01ec68e800b020636cc003824101c205342b98da90e4236d422484431b6236ac39f906f09423ed43bf80030e0105366d9814d078e36a20a6c553084201ec68e80fb048240ec00587211b6a110c6d590d10eba411c38f8771228a13f40eb836d1cf20b5c6cf825d1f99040e07d807b1a3a30f40818da9084a05342a985690ada15946da82a503ea086411d8d9b1b4642cc18183070bb636941808d970ce618540d38db11f7e132c6d5421980f63474104d3c124b507d603d8d1d0d3e1d543e3414d820636a407d82c700f6347400592591b3600f411d925b0d4e1c7c0fa822d06b24ad2081c56f07d903ee03d8d1d1b42040c6d9814d041236b407d8d9d056a15bc27940fb841236b46d0814d00d6002c12a80fb0852108c6da8dab0572023407040fb8506087c6cf82a7010601ec68e82091b5a08846d080fb00ba0862141cda31b42453c82e4255843e367c0f182a700f634746d182091b5a08846d0814d00ba037c2108445087e111c6d88dab1b6a095418281a91b2d095604190670e1a1b7a10fc07b1a3a087c11886e4843f08246d682211b42053403580fb0016368c12a90e7043e1084222843f088e366c6d88dab1b6a077404292d1055e403414a903684ab368c1048dad044236840a6806b01f6040c6d9807b1a3a01740058d9f01060a9c6c786fb201a0a0c12a80e1084211148338db1052b0c1495f8d9684ab367c046884b04aa36aa141cd9f0106088403d8d1d00ba0ae415b8db51b4a417483f42558ace088e6da85ad1099087e3718da0842700fc71f42099b42040c6d983cd029b44ac14a8da9020608246d3839502d236d40a6820900f634740058c3d04620b7c1418d9a829b10cca5888ad03c6366c0a68d9e8413084c6d480fb001636b410f8dab0446367c04590e721ba367412a80671b2e01ec68e835b1f7e0ab4104435b834e0822111cda901f601ec68e8dad043e36ac868875d201a088c7848d9c844736a407d807b1a3a36b410f8dab21a21d5c3b18213020636cc00582230fce36d214acafb1b39087e6d48dad084a01ec68e822104260174005808d21ba367489582551b3e0b8c87b82b71b6a369482e821e84ab002c43890e6843f513c37d87e28427037c8c9420986fa369207dc0fb1b3a44ac87b8db50aba36a407d8d9d020636cc89590f71b6a0abc1e68dad1b4e0824005806b21ce367c2a989171b5a002c47184fd03ad0826222843f1b6236ac042814b9b4e0f446d7807b1a3a158c278411f8462077401e925b04121bd435340fb8aa6040c6d982b524be498c07d8dad22e20b841a382990b92456c1eb8fe081f7154c0818db324c6367c00585dd1b6a0ad495a814b1b5201ec68e80fb0d8636c2081c07b1a3a001c08185530dfe047c6ce835b24be) (q (ReplayFast.packedGroup 6 0x512261ec3f52b55301e2df957097b306cc8b64bab88524902456c02f11592dce2e3841e82df14cc0b74b1d89c64722585c23524a52bee215930a86130ff41844abd884a453253cc1af20a1293e04390e0949303947b04a0f80724bf2450c4371141201e22190ca9007057440347f78932200a016c0690fed008e016802290bf18ec42f4355832e0d52502c07f1d1525d603294a2929f187453c4911868a301a480c2f32a9523fe2dd950e91fb16eca3248e58c3e46da471c61d284922b600e8fb090f7170c9bd486f8b864f9a011c01b0045217e3148bd890a30bc4a47484d89c62dca3c4c7892ac5212e02b8fde9093483c0a0414f8342053a1bac37506fe19c215fc2bf2375210e305918a8d7b06ac35e4841898619f428c480f827604e49ac47f98b8e116c20b47f187b64c5a3f5c4dd075612cc77d47e789ce4dca3f2d4cb0fc7172c96045258a3a14948e347df8a6616923c6c78d26511f3e2d092a08f8f131490747c3836644323dbc2ef15791ea69b58745210107ee11481fa8f4f18c41a7907d25da1c9a29ec4c30925146e3ca851b0a791e160ac810d0232124a3b5c52729511d9e270945a8ec304a493447598c324eda39fc5cb23a51cf6311930c8e77138c094937910bd14fe3ca87770a7e198494147338262138c0c347219806174460447198b8e1c361fa841c8e1714842e885608e0302442728f8104e91bfe0ff820116251bf61a2817724511be6297825a8deb2eac25b89748dcf06641c281d28dcb03fc0eb46df868a05dca4446c3a88a4862349c31706320b04383465589861952347c51d05051a1e30e91e48bff186483645f3840616622f0c425089d176602283af1cea02522ccc61f0f8a198c3cc872d0b31166e2e182050f2a1c942ccc6b10a7d165e30f95188ae721ec8f145718bf61fc22b6c4db0c3e4fc2188c063062115ae03785808acb12b49944563869e19e2279c51d0c6617fa278cd890802361a266cdb91d05121604782611bd1114e065915e88431a04958427784ee1b9a20dc23f0a7201dc42083b2826b042409a43ed885a0faa1cdd25b084a4c4a1adc05700aa06721acc7c10be614f21aac0f306a7014c05542558406095417f4351896646fa188cd8d08661a4a182d1d70a990b5e3ca8725255a14fa168c5bb10dd0a9e30f8f90852b2e3c48f835d022a498c18e428387564aca12bc5270b3e153212ad2790a81093e01880210279092e1258129025a26c2125c9e1024e2bf2112c08d08824912005c00b1bf6377c12f8df2844728040938b208443199c3378390843b116c20f42099cf639440ad8d7c83eb06b46fc41f3ab0a07cc71381611a7907ce0af815d1a61078e3058613062d05b631b8169a5a60c5a0a6d11f05f1052e2e4854e81f70d1407d411b821644ca081c4670756138424240fba3d23aec6b594e0817f06fc27d407b8b96532a03cc5cb083501be30886090629004621381ab0f21002e0058f0504c63ad2005c26504c23a92002c00101ea09e43e14001800203fc6d08005054636941509466800b00140088001018e114a002c00b1b3a3fac002400b8016000403d8d1d247601bc34f820880df001403d8d1d0236365c6d1837b00160004071805d203a01bc3c881a1201236646cf8335163901be006821c8017000403d8d1d046a01ba002cda5000a36746d38001001601be07f8da08017002c0408d99010a36ac0418d9f000248ec00080e300f6347403c8755017e1a9c354871f0eea01bc6d98241089e0b441fd825d238901be0f880010196498c0f9806e817f0004065807b1a3a01c48d0823b1b66498c6cd92c500dd01e603d8d1d187a1a7c8d08db324c6368c2b286390602134430a400b8236365c0d3800101c6032c03d8d1d00ba1e44825869f208e00440058da11b4e01c48d0823b1b66366c962925900df36a42a9857c802348ec000400b81fe0002002c11b1b2e36940d3800101c601ec68e923b01fe368411a8da7007e01c435c869f001a407410e40038aa60f02000c0051b52000400184450ac636c2001c0051b5201ec68e80fb0006367411a80010236365c0d38da5001601ac91a8d9f054240ec008869f0d4e407438f8d8f05a2446c2a9825d1b363fe41e4401180de36b403d8d1d01f6000c6ce82350411000600880051b5203ec0018d9d054201ec68e82352076369c01f86b90002021412b4071807e496a037c011000a36a403580fb00063674150807b1a3a40ec02e800b087201bc0b4800701c20afc6cf808300e207d4825407180de00146d4806b0872002c0b4800701c20b1482e406f80de36ac0428db5000a36a421c801101f6000c6ce82a100f6347411a903b00160f341aa85971b661c743db85570b3628142ed83511b4901be0028da9122e000c07d8db500de36940088d9d054201ec68e82352076154c0008f0b0b2d01be0028da90872004403d8d1d01f6000c6ce823500161be2008c0051b5201ac07d80031b3a0a8403d8d1d046a40ec0058421023601e4125923d1b4a48d46cf80111b5a01bc6da8da7007e01c41e6869f1b6640742ab8d8e80df02fc6d880fb00063674150903b00f6347411a811b00f2092c6d280051b5201ac0378fa6817f03ec0018d9d054240ec03d8d1d046a046c03c824b1b4a00146d4806b0016109c21a842d1b5a36d46d582c5206901e60028da91f3e) (ReplayFast.packedGroup 6 0x399c16682c90102068488586ab0f2210946b4850f1ac9055606b884f01aa3db47109071018e073c0c7818100d601946a0822f1ae6351424e810b034244c40aa4d4181ae213c06a8f6d1c4241c406381cf031e079445f806b00ca35446a58d41093a0b3416480810342042c82a8431084a355c2878d529c43206442780d700ce01947118e2120e23e0411793049c4305840af82311c413e06033806526053db60138019042a3d8400285a3064139be40c884f00d239bc0af8eb104623b7a737c06900ce39a41188e6e9ec30014032806b06423bd41f24f0b868a4c92782c34d1b2535a6035806900ca35a42188d629df71724a184e278c46172428b4d6780d2019411d822f1acd242e2d2883a8f1b12b43c642558a3a0952470c34b014e172c14d48d7816601ca3f5c5c10fd522462e0851d1f5d0016002881890fb12a48e840059df622fc06a806b00ce0194012801911ae11dc0a181f325ce41442868005112223840968e271c9a128472a400580ce019400c802508ee050c0f9850d094a01a443e812d27ea38dc270800490fb019c034887d06263dd41a691ce91af3bec48588bf11ae0354063806703ae130403488430921235e034806700ca009400c814311ae07cc31484a50c821f543a491c306253bee03380691086568ca3a95429deb131c0f24ed5842a4ba2757c06900ca4ba2292c5230a4906d611d8d66822b466408a81b5297d3ab62e3933491c7238c17d85f70bfa480a754c5a3098a537c3264ea582ca08fc17f4ea38c1613147e44a778a5607a42a54a0d941a29da74fc0892771376612f8dd89d2b102402283950afa56241d848f3835212848768ed482a71274479800f02a5373e03f80851b9d3a260448da29ca712a45e24e4f959e0b2c5b743c188660f022edc429054a176a724c343066d0c262d683089c7f0b2c5664ded810601fc0428dec9c7b3dc424a4e2b872a36e603184332091368e30a8d6188ea11cc01a44cd9b7213346dd84091d112d5625484b3148d2d4e4fd85bd13a128562148450932306cc28c4989a28e0f8240fc0550429205626e89908ee7088c5a78b6d16420b7460745d58cae196c5a945959ee613ae5f98be1094e2f0a227cbe917a213a45ff439b97ea303c591884d17890cfe30f84e302624caa16aca1517dd0ab66d189d109be2e2a13bc44307f101c655e91a92319018604591b8800b3954728800500e23a7c03883d51cae01b4030823704664d42030c07107a6394c27f8427089a1dcc38f87710ea21bec3b68e4b07aa395c03082771c820a8440f82d504ba0db41568e2b073601fc19f80008737018421382ad1c5606b400890091c9238f419a91e0855b02048444277800e01ac2138061073609dc71581a50f220ab41578e491ac2396213bc0f900d606b48048e3d04ee439c718843f102a393a1cdc08300fe020471e80011c5609e419fc04d257901c62138d3101da0cfc1e88e571c9608e48618070867f0cfc7208d3101da109c72984ff089a1dc43b686a30736113c0388e4a889f03fc69880ed00d6018411c8e5716aa392c72c8b07055e46bc0f987911c9e06bc041843f21ce38f21cdc19f03520694713932d1c550cfe69880ed05420e6c19f87708737109c22740059ca2109c0308e4d131234c407680051c8208d415085d5106639642a98e4b072a00fc038839b25921a7c35184eb24aa38fc72792b91c790016076842701fe165422684fd1d463a54823800524a2461c7244005810601fc0028e3c9d4713f407f8061094213ac713909b035e4624082811503a239247158181055a020480d459580c21dc43b7876d208e1d8c74a84a11c4e426c01481151c5602040d28791053a0abc2ca8e59088656047274e95a29a392a4c4ce4d1ca2109c74a8757208e1d3c3b889891ca613fc2268e9f81d24404000498980da0f747258e57072a262492093509d2b392c2be87f70ab2394c1ee8e5696ab3a547208b5507aa34c274ac567088e3e5a5aacb55046a38da5aac2c3048208ec72b90b11c61150628e82030a81288e1a083368ecb1d945118201040629fa42acf5910aa3bc24e9cb5509c613844e94e8b8496248c09889469d0710a49ec4e7989ee135a73ac2df1e2d38fe041829f20951c863908c0e9c77453401f958a9bd7020c03f8dea9c1f2bec874877e891b524426f91ea850713841d5848d0505183630686110b0137ee101928f0b1e524a2a0c58f0a8137e6248860f2951156e0b3855a9be73fa483246f7a65e40e437b41e78c32079a6efc373211e1d0c6dac5f125d525161a789449b672ef42de8b7a9b633afc78c822f1dd936be11e907c9b5b149c0a5455b8ab60dc26d5c22b063925161b8894520d136a61169263056a0a426d3c5bd15d936965a585bd16652cc60188021028924fe0f182c11085246e598891b127d2cc6093812915a925262718131292a1cca492c9252a5a04a40938afe924b25b44928131129126de59884df136d088e11189849b47137427289ee9b433ddc9264d9f8c221a4a6cec2e91b37080c47f4d9989c604c49354d97978a136c5fa4d8d87b2107a48dcd8d137204b448d4d8d8262049c4a54d89937a04c456d4d8792fa16ec4c042a9855a0aa47694d1d869e46d24ecc9f316262edc4ec8bfc98c7059c8f647678b821d9a385c62f0e150a5617982948da708dc3694c3f8c62)))) (q (q (ReplayFast.packedGroup 6 0x291a5d0c52b045a01ba51ecbaf0b2228f251dcba30b2228ea59bcb35095a2cda4b8ced512e22e827dac4e1290d273627089cc92ef470c785496792ee12cc4b3470783c61c1a7d8d35d08823eba5d6c4e117593ebe236935a9f3f3f347cf4fa7819253c27cfcb8f02f652fa7cdd047289d0c5631c8315062e08ac0ab90f89f33189423686149f2f2bc426e8b109f1b18944138d5c9f030f9c02784969efb3fdc1f14f71947612b451e4f6d86ce0da407043ef88e611d41fc83ef09ad3d9e27d8f6183721362249c60f101e124a7a1c46f092130ee177937102d230ea797c293103e0a5a796c4e129d9394e42584948deb394c37a47ff89c653b22c9c1bf01c116361a68f0a8913163431d87ff2436164c525892f096212249b68a409deb42ec33b448988ce04b431693290f961ddc244853928311ffe31d86f30b1a164c31d8ef510fa2954525892f09be18b490d81270ffe14dca0c4ef58b1a164c4ca8a4b0b1a164c31c8a55095a18b431d80071dea2904312846d23fa0484407921b0c2a0b9c9464ef58b1a164c52a892f0c7612b4744921a9d4b184c8ec8d4090fb533ca758bcc8e770a8c80247018b8a1c022c6c87d17a216344f9897d0e763a945db4ed5896212a44b34eaf89c64f122b5c6390ad53a962608849092d15ae15b82b90ad536be831921f20f921f65e8858d0396296c5b2897d1eea1f543a484b117fe36bc785834d236a139c9b9887d176d36be5b28bff168e2c4c6d785728b1b16345f44e9fa5a60c723f7c2292af51636589858d17a218b425687ef168e4a2c090897d004e47f45db47ef85de05dc6c88bff069a1fba744c4db28a939be09c8034907b137426d8b748db30d3c7bc458d97d2296c4f984df107a2c4c2c6908b171e059c4be84b9024e061c3758fd10db23a922c6c58d0c7220f417781d306ba05a45c74e6ba70e4b525fdc6570cb22fea41ecbe913e62d1c58982e917a218b441e4e6786ca038241ec83d12f91d8625b8760804f12dc0134e218e92388271ec4e10eb107be14b81ef103d38d630d92749c47170ca1e4e01849254526ffc2492365349e06680dd039d10067118d2708020ff46ff4d279e5a102470040198032349c1fe84091a49388e7018f43080a3cba69ece771cd608ec69e4e21a8da2382418c831163513c61a584f09bcb4424149469ba5a634fa2b2d2dd0d3615926d1c62d0bfd00160028e3c80c300140304d75800a3a7a6b9c0051d1135a60028da29ac300146b0484b800a212a407c005101d0c160028304844b00141124d67800a40d2061c0050185359600295a89ac70014a974d5d800a55426abc0052a51354e00291d69aa300149aa4d4b800a539216dc00505b5351600295909a8700146f24911800a24421b0c00506c1115e00284569a830014aa34d3b800a501a17ac00505e934e600294d89a6f00149534d2f800a439a690c005248d347e00292349217001492548ed800a4332445c005239921c600290fa90cf001488340e1800a0382427c0051ef900d60028034904f00147b84825a7564dba40cc73f29a51fee0938f668ed3001405393172b321da40ce436f86de091416392a28fd7172ca0a45ef89c20eac3f585ed0bde4a5495947678ece4eba278c5cb014e0a62166c0af00a61252148c34523ed079612980a703ca0e848cb41e5800a0d144888035066a55d206cc00526fe47a41298d6081af06b40c781ce81ab065c063c13d0282044c248406b81fe4ec2034c2291fa5016ea858158803313c469040058032001418f80691032016c0f240699dea0062033c395075d019679d8eed0aba3d4a00cc019109d009e096928a804b08bc610401983ca219c032801902421fec0e580048033035c06382e1000a072c0138019041e0094412813d104e07fc1664065800a01ac034806700ca3ee4303860106f60c72032c00500d60e24002868101b2072c2e4806900ca20ec2d286390b96001406a80c7004a00640558291297e4f5206cc005068e006401391a3261d01ae002868100d2019400c802701b221c41a386710b9201ac76a487181ae031c03480650032009c170820f25d1036603480670c0e180418c406bab46036406b806b00d2019414385e3117a23b42d248679032219c43880051a3e34bc00c8025030204f4445890b07120b32445c1271115242e00c8005004a060409e80c700d2019448580ab0b963ee460c823118b1242e002802503020354034806700ca34dc69c817f123e0bbc1ae827b2902242a69cc00501ae009c5c7825b07120a4269bc005068e01a40338fb90536181c300908c9a5f001445fc623117d21c64388d1f90ce009c00c91a3000a085445fc5c91f7121c67578069000a019c1be831290cf035c06382e10302009400c8027041e04f443382cd0ff7033c3fd4867911607fc43342cd80d201947168d29046a38ba0f9ce351a5e08c4717405b800a0064033806503e6009402d4155898e3f8202dc1cb027900160028f6120e63db402d884f00ca05546aa8d6710e235d20aac155109e08d44388e6e82ab016c42780d700d23a6c8388d671dbd016e40c884f01ae3db4838805b1cde08d411d8e6680b7035c4278f6d20e201a4033806500b634ec69c822f1a6d016e06b884f01aa3db47109071018e073c0cb818f0302079440c88bf00d601a4032805b02aa35746b18d431a3e) (ReplayFast.packedGroup 6 0x3f6e48b83e09ef319647bc4fd388da554c9ae4fc98b8e55527e1c8eb031220e2558c2cb15613a2e470806b09e13a0614c940d0535395e6c18e8102b6395a537c13b0272354a503ca07115608045374a958b7e2a52547c5bd151d092e745824b12d53ed64d587b49f6316f44b04faf88a623b24a6c1fd12993de62df91628703094c96c417981ca0e02014c02902f136f630f95ac8ad70ad42b540d99b7a03622f7c4b30bdd28560778a1480d314bc0344bd982022f62456c03111593dd629494f89b9f02046e74f6f8c3e4f72741c65924d905b618f816c86b3186c1ac4d6580ba48c220dc03d08350d4626d83509ac70a947414d57810e35921c0c04507012f7e074902885a3196416844f38c3613ca242c2c7090904d60b0813489eb10c427a480d901a355a157c2af268120ce11a88329107196c44148fd89c223f24c1d3eb1409241e4838d62929b13c47b795988a97171c2a5494b929612a425b894c9297252c2588b34828f3ebc1fc80dd028e3ec22c1d2f10b05028e05180588ec317d432c8bdd13fe1d844c14b89969a41aa528c65917ba12a45ef49eda93e27b42728b889477136c52843a58a5a0f1423983a4939b199c334829285cb241490088f0850b0a14172489b9476226c4e649a79eea26a427089a69eeb138c2728ae493bf3dd44ef84e1139d3dd627184e516f13dc627289f29dff12b45254d4b9a96278426f8bb09a97136c27189ee9a732c342598afc975b2e0c2de8bda93a327445bd84e513c12e1e09e800495eb3f0c8fe496f92de12cca2b4ae982f613620bcc343006200746a58d3904a205e4070483d907a2eb45c34abba83e0f9251dc89b13b9259e48b94ac926f24dc4b34a359546137455d49c1a9e62bd42708ae8937f26fc4f284e113a926fe27184e516fd26364e084e309c226fa40ac815146a137c4c646bd886a1af24f6d49f13d9190651d84e30c813ab63d592229d13172c7f74e53828200024e8c4e309c22742543c65b0cb22a1a6d3c34b0e7930fe9319004980343146d94bcb948216445dd4ba39b4e2c6a5d0c1ff15551a7626e869d187d291e3408f8a8e130bbc9114565930216fc49d448989121c245d8448989b6420a1bcc58b06f215942448a3d819e1304943846f20ee43ba244c4890aca291c2e4863929563fe48d6846d179523769c2857389ce3bfa2b2c5650b2215cc5dd8c050c52164458c84890b1625fc25b812d004e232ca0c8b4913f207f40bb938311b915ce2b28489148e16e42e385c90ae62bf45918b1f15da4fdc3148fb48ae7122430c858b174225ac5e28ba7155612c47ba81ff0ae61f2c3ea8b3d0e920bbc51e8ba3288e2d725d0ce5303fa43140fc9419025a25cc4c389610cae21aa51ecb7b177a56b44bb89e08acb12242c58ba1143e290449784b7025a299442f941903fa4e0c2b24823a47215322b2c823147a15925d0ca3d17412e8e29386390c464b842c083c71ee12e862448a470b7252e42b24a47a532122251eca410952292a51dca3309ca263a320c4e11319159650f8a3714d62904270944286f32e8c2b2859117da0de42568bd686f315945d18591180a18a45f6848906f218642c586410f9625a46008659270615445c985b91cc515964978a3d148e18ec1bc8565064228ec7fb8fd31ef1291e1bc8a3b1fee15944978ead147b12e42588a46947712242c5856506f215343079077092915965d18a3b1d1215921bccba309120de42528a3b0b16298c51e90ee94c74c042a6437994c618ec1bc8ba106423f247e991fc9ef312242c58ba31ef20d3499985490b9212548d6860b0c26426c18e4fd383fa2e8c24480070b16015c7f48fd3123e0d7484a8fdb1cbd3fa602b81fd0912162c5d180071ef20d347ed85490b92425448f8fe89fb718443048ffd1aa53f265d18379174218ec19081fd24c6247c7e98fe897430de4244858b1746298c3498ba11d5a16445f68c0117263014a628b189d5b2e8c756900d26921252756cba3201a42741894ba18b1607a451e900904591a4ea7c81bb1d590de6244858b1746298c31d854d0c1e1844304849503760c84349837921411a4e2a685290c1e188c7e48fdb07c6037c1e441bb8c12184430786230d2604340ac80db03762e822b2ca55143e24bc2b28a409fd3287c53585731455298e5d18e8914c515962b28a4a94c72e8c53286591fe618ec244858b14c63fa42a4500d869a3de2804c0df1f1a45da7fec10d06390de61a6837910763de2531c5b91ffa298a7bcca6b21be3de251ec03100423fe42e48a3ca00b08b415a82929ffb16449cd8c0494c74e6ca43862b14c53fce7f385911776136c5f64feb856a46027f4c5292a093a262c8897f16322eec7448bec9fcf295426d8a409fa716445a48b190ae630127e4d3830a9a14ac1168f8d8196037c2314ba38912162c31c85270a9a3f242448ba31fa6162c293854d0c72188c1f183c7078a3e342c08f710c260bcc5e54f8d89123f4c5d1858b07c60f14293854d000e08a4a3d8f8c9ee318e485c905b00b652025aacb551ee13f7e0fc94869fa712245d185270c7218ec2c5854d09920f9c7e4c0511f3a3fdc8ca85809dab3df42a64e53a95612225e5c623000e394a5d1c58b09122e8ca5c8baf8202118a5d1c439087a4d8251ec0070b16354c2a44a3b974628ec2568a3c974712cc2548bcb0b22)) (q (ReplayFast.packedGroup 6 0x9e12b8157055a18ec1bf80270db31a0c6d34157804e21f40ab422783fe3a9a0abc027055a0de432187cb0f9a22cc4b74027855a0dfc31d8027019e4a1c190860b0c1e184ca0b814b0a9e3f343378157213a078c49f953282af063c19e411f85de3a7c19c40279f0a0ab41bf86230c76047c01385c90696052c30886090a56050c19089c900de429c0ab8a508287089c61f4027823e0dfc1bc86d910be050c5a694a120d613840138aec82875284874411f855a0dfc31185330c760d140a1825d0b92474c0a586090a560c8461f89c903764b4c0ce8e270a2a440408f414385de22b436f801f02861bf212dc05304b50ab615684a5241e1d82156c76106f2190c3e589d714de0ab41bf863b0b7252842a7832103765672537c76113ae0de432187d30f1e29bc538865921c129c658d89ed051e4ef2537c5bd21ca2eb45a994a517dd0ab61568b9893af4db43b049cb96ae2a3c54949c98642367a4e0c4fb017e54e244dc65b0cb22cea3b0c3790c32217c31f87cb0fa21f243d18f770ec227246d989d71382277c44d9015137d27263b0885f06f218fc3e584a91802270427084e313911d861bc89cb0ec1275e4eb8b712b5a2e92528d561210a0a4a4e5c661220d270630c87b50eb22942488c0df1fe90dfe12b89cb06fe43bc1bf89cb0396532c0e0846d23fa463c81d48e98c1e29bc24a48b38e4a532c30c90ed150e29c4aa690eb16890dfe4e588b311d224441a4837f0e79244645988e906ba43f2474c8b31222272c2e488e906920e2c39e4911939622cc2e4834905264a2414d80a1122218ec0e5926322020de45a6885f099216540da882e9223094c48885290295009e270802712c122ce4e581cb116525bea5094cb171122ce1bc94cb10be43ec5a694a112de2cdc4598b55138242c287dd4cb169a528424491be9397095c4e590fb06ba3afa4e5d0fb10be44244e5835d06f244944e5911aa1fb17241a3910d0525367e3078d9ea1f743ec12b9109225e0d0487e912aa25f3afc87d50fd84ae0bbc1a08b8f21be4b4c18e860b092a3edc0d6824f21f943ee8848f7322120de487d8760a2570bbc48f9263206143ee4e58db31746232ca2a89228ec31d842f590faa24b30043ac86f4a21344948849127894a483a892cf8522134db4884511b969a441c8df511382622d4a884c8bf221144360a5852b2ac1442612b885f29420de43b0c9d121f64ecc3b04fed9fda2f12883cdb31746438ca768922a1ff0bbc1a0835d123e3f3481850fd89f60fe48ea48e98a9e1544474806ea1f7274483550f9a7524bc42c441fb85e207ea08acfcd022a520275fcebf23f9398e1ae956095b3016401a49c1938207fca9841759ac205d481d4a71a9962b645388b0d1cc62bb250eca1d06a22862877c5c92862215c873482fa1da20bc2ff50ed94aa137451b50eb89ba2cca874cb5121061d62873c14b14de5672543d4cb150e528430c8ab725022a7a872c5bd1815438e09892a927e618f2870c2ad20d53afe1278146973318643da93b30cb22e6208fcebf1dda3d2c08f8d7ea09b27443ac4227a4c6089c6f2425ba09a0d4c065825a8db31b645ae50dfa4c653f286ec4af294926ee1d58aae8f1306a43c449b7937626da868d511156d38fe71f8a68a19f34ec20f50cda7422fba81bd03714c9431e6a98d689b1b19bc8808d8ca18b440435d8296a1873e348b850bf932e28e40488a129c7f38fc5b640178732005c57d50bb86b648a2142c055050942ce8598a5a91fb119c25388fca16b17045bd489187562242859c5c1146d42c67b9948687bf28442e28a3681fb0f7c1f2843701f942be06e817e97e324ec2e2896093fb27f426f8bf0a0e741cc5f450a1981216ec5fe50999402137c5f94beb9346137c55c49f593ea137c5f5508f858e509a846c61b219d40e681c8b9aa1132fa42e08b8aa10f00f492d5031a0620ce27edc51d0ac11b665e2905d0db22cf25a0cfdb082d2cde59b84a909662d02841cb3309c22cf2840cb4509b62cf283fc5c10cc534ae2708b908b071384a2f44cda752160a00ccd2b0032056c266507d9f0a4f1a83ac9bf20d539867308acca0e7170c55b506f87b6107a836d2c32221419e82e84db05a941765e29055a7c62ef207ec0fd08c52dd68298bfc952f2dd42e085c3152d414e2e08b9aa09b54841494b75955217145ba50498cfa1942822c9610b8225f2821c61b283540eea7b84d4a0730eac5e14e5d9cba24ea730c5c317f939762e1897c9cb70244a9d4d2b9cc2397472d4d299a5208bc69550378b76296a0ddc527037540d611882aea0634b4c189502d9ffe497c1c84f418922221c4134edf9dda057c73845599dbe155c2ac8f409dbf3b9c2aa8ef29d373d3479a84091c0906d60da93091aaa08d475841b59dbe06d474d50298196036c0e85021a18e074280fc5c71fdd1c0e2e5934c84871c0c121501b827647f280ac5210ba2517424c855e9cf305dc73c888a987b0bbc61e8d408ae719849c2857328b940460ba8034895b18b425691bea01b245c20b494d929a56721acc63f0f961f343ca8358a013022c0439270a00b17e42454ffd82ee0e8a7f9d5af28e2253610680048907147c4a68d76855752842ff41dfa402120c8d982ab03bd3fb62708b9c9fd316fc53d4c638f9618644d895ad15d92b5e7f68c6329212b5656a84db15ad) (q (ReplayFast.packedGroup 6 0x4012876c569058649622c9c43b0b2539be8ec8e6e94db186c53650eb803e45aa820c08322b140ce6a994f8a063084464b8a5d94ba4102560c35d06820bbc8184a5d94ba40cca468a7c94bb29748198ac0a1d306fc68f45b7848a16da870d4a9004d436633194590bfd3f667ec9064a1ab130c9074b818c6a2e02842c7250eee4212858c89f0ac5429e0fe82d6a10b0bec2fe946293b716fc12489db20c940561659014a0930bbc86f811ea04750ec1b94f83a4423e0a2a5c54b004d40560ff8c07223e55325b5cb6b16c924a6494897c9fff43642bf4ff58b7a4e127eec20d041600d27cfc63706411e9e27487a69d3b0ff4464839723bd15162a293688fbf1abc3a89047072a15f41d885530fbd2bde1bc823714d12b86333841e929f155c11b8a609157253c4558ae103fe2a422cec59d1d392aa6554944d15ed0e064288229070120c646a8830901f203c24a4f7f86f218a42ff4f718c3e07fc9954ebf8d02476a754c61f2655108e211952726ad108e21183fd1ef523be3658755094210c4477933e9d470a3485d4e639cc624d4165893a9d3f2aac1658b5c9cc70b2c4ac4287850e0b7a713ca4b15632ac45b04def81be43526d1d2bb2851368683c86e49ae718dc8244d57886a10cc79e4c91835e2722631c669033a06b449c4c018276028a5eac2ef25a64b925d6c43d0bc92e961ee8490936b182c4da4b999dce10c47774b8986f21f625c0c59d0c9d2dae52d82cb157d2d7e8308ed496af072c2ca4b5596122bfc94341fb84a607ea59bc4c51fc12cb6476829a866f498caad8336962355dc01a820d27052c3e2d1929e96131724295820b0a9d2bfe30793c3104d2a5631b867d0c9d0e761ce84d292cf52e422d87f90b8e259c20f4a93821e2e3a547c5211d052a1e2368a86949b0fd45264a878c4a51eca5b4a71952a2da20b4c2ef02d20ce2536c61d0c3e2bda526c4732aaa45f426947f59262295c536899721ba293233cc7f50cf129be087803494b32fcc528c4db17852916101941c940f2d849098b6e93ff485c7ee90dc93ef547c58649f196c6136c5ae49ed859629ea4f5c9eb204628424f5c201040a287a4ecd0a71ffe496418b80db02b124ce30984908e0f18dc3108707062524ae32b9420925324ac49482031265275e7c9869a8a63016c298815882db0bbc1ae816d171d275614b829b03d6398a4e7c349062608849d48191052d2726969903a938b2fcc26e8b9a92a3196c32c8950936b183c30994109123186c270889093572c3c9cc8afe80533db401449a788da40ea495c205125525be6f78a58929f14cc503493fa7c22c6a48dd58900cd236e0458087052d1be637c93a92af521f633494cc906b03942ec48158b36251a3b0c3d7262d1bf601993d68dbf084416b46419362138c57e45ed88b64dd494380cf0996409420c453b8b8629ea28dc3470d023dfc9434403a43236843c94157804e055c2018b908917049c4be440382ae009c7b8848b06f221f46d184028917055c0138bfa88070de443e875902ae009c5ea43a78c7625c44ec41df87d2077a12dc25b1d010d661d5848a82af0d641d3887d02ae3b6c40a83790dbd055e0ab8aec874f4db41acc359137e0d640ab8379074e27542018edb03ce04c451944038b762de47578b80874f2b9458d86590b760e9a1acc15706f20d643308761134d0d6683487cb0eee1c943ac85bb16362de41ac89ce874f253c573435982620bfc29d939c82af1bf417785c106b213940ab85ed074e236c1bc893f06f227fc4fb90690c721f2c28d8f98874f0de42e088d5040e2bcc27284dd06460e9c201936d13e227b441a862920d247f43e581210f5a4c9c17581de8bdb4db44d5415782ae19021acc37906b217b41bc85c10dbf0a3c0f345ed8b821d644da86df0bd618fc236920f23fa1f2c3e99287094a0484374878f15ae2c421acc3790bda0de42e087591db60d641d58a448dfb246c16b8ebf0df924fe4f592428dfb0de449f86fd09ca13844df8945137124fe2e0898d0eb22cb44e28b5f16d6324493c959292370de475f85ec8dfb170476d837903ce04848fe85c106f20d641d58759148917b62e089a70eb21bf41acc61906b217b42f592749167195c3e045ef8bde2c4a0f3c1e70bd617dc9934825825a20923b4c34b0ed107ee29781fa90bf3a8c75443158c2635ca179c2f306291af615886bc84d3198413441e58116079206ac05301a920f60c0891a843f03ac10f40f581ea355a417c24924b917be2e08aec86ff2bcc50842d786f217bc16b837f0f1a3b6c535478d8b822e722f7c2d7004e2ffa16bc78d06fe009c40885ef107a18a432b82d70a3e441441742d7a0d21f2c5328203051e0b5a41ecb9120d21f4c3c78be912fa113c26e84b90a0517be01388110f1a41a43e5879506fe20f445990690f9618a432b885f0bde147ca71483d804e41a43e9878f126e20f45f4844f0a0522ce51b82031aee0b5c4af812d16f11e360e5878c90bf138442f487d804e20423c6c37f004e20443c6887d1db628da43ecedb0eb213944ca478d97223dc43c6485f8b8251ca3c6c6290cae20442ff47619db619043ac46fd87562c021bfc37f16451b7e58485fe8bdf2fbc5ca85ef17790dfe013863b24360dfc5768b0d09ba2c14274878c86ff072c58d8c6320d10ab648f8b8f02fa3e7a0abd53f134d) (ReplayFast.packedGroup 6 0x1094031841327163a8c76992e90d22457477142bf81da109455a807485674404008413f8022440409f41f580a63f0209fc011027e38dc8128053032e0d5406281f5035e264c0ec851b03a107d6008813f1c6e0d5481285cb04ba065c6af8ee5007e03b402e80c5194239c476f911507a23bbc21381a9269a06b40d88e8f1dc602040fa8ed911521cea0fac9af04f222f415491dc827f357c77280ed02b639c484d8031027e245c50b8ee91de60ff49ab952720bd04fe6af815b1ce20584776909b07a23bc41bc8011010e03141e382f322063db448583631e0622a454a8a688023004477240d19dda3b7c0b0909d1c6d010e0eb8f731f4a13aa00ac0e912060252008cde30812112c00a8043002203448ae813f20e100462148d5f00ba10248ae801104ba463435987751ef613f46d08387071e09748c686ab1dc610a465081f5055209ec33841f59dc603a403f8791034e068c2444011a2ba3b8c2148d5f00ba03a403f80c503ea060489f86ab0e9600420fad15d1dc610a46af805d081203a403f80c503ea1dbc3b6876300230b8414e82b305721e440088ed31de6068c77783091d1e133c77441f59ef613f4810413f9dc60224045808d11623a3c7698419064a2262021c0151abe378c76c813f0ea200546af8ed91bc6010c09fc4090d5e1dc43df932f175609741308e97057e3bca021ced91abe0174204804500fe411c3518a0f12864684974823b008638dc02b81f5027e3b9c84e83d11dbd04fe71b8395084a0ef40338abd076218cc23b851d027e427429f818f1ce21e7c74781a11ac63f6a0face3700ba0414086810f1ce23b7c74781a11ac60f447738395084a0ef40338abd076218cc2928fdb0a7e1e7a021c16102b63bb4738804307a23b9a021c395076214cc9b4909a802b378c20480450bb2006c00e8051009e3a5c71b86d71de214e40fa8ed924f64cbc02186af002a117a0fac409008a10a446e81f51dce1d441e983b509023bb20fac40901d21abc3b8913f089a06040c184fd03ea3a3a46ec409008a0edc1ca8e95076215643a68d430eaa3bbc55e84a1213639c236bc3dd07aa3bb49a78ee682cb1b5c0b244298852109c7798d431ddd17660628f9c8b2310242ec40f3a202378a071c40929aa44fa062c0f301f2357c46e8eed019216444e780c5019a038c0658d211db203e46af88e11a8d164676f81610b21237607180cd2221038e06480cb019a04047758eef11da378c46e80c9019603344768de301fe3b6447080c9019603340808eeb11da378c07c8d5f084e038c48187be939f040446e8eea92df357c97490871d2d250e5858a0e81e703cc6f148e184ba09941308e9723763b4a46ec4091dc922de2678e8e8e8b351c997825d04c23a5c15fc2bf1da516467c98e3689133a3c9698e70872331a4338414d8e8a4daa089c9f71a96044c12e94cb21023f9c1c8814d022640544f8414d891216440a683791a96044c12e94cb0cbe198445b88dd12de18a450e8af32a6228ec55448b7916e1646a5c85911fcd22de0a688b72a7e27da2c8cd4b02260974a6590811b2e053408988e117da164483487cb0e4a55344fb48e19b2e419c0a684db17963fec5d3414d93ee053452c8d4b0c460d2433f91230911053645b8d4b069205349088a58829b2964089820504ba352ca65908105d20e44124814d069a45020a6c14d058e0c7c11048dd944e136c512414d85d2044c102814d180d15466038fad0e250e465de84db17dd079633f85a31f9d044e6a581e52a26122486880a70b96044c1a480d311ba181433286070c020e441c492a311c227549d493690382250a1c8c0a70b960d240e0839105b20b6c1f9855120750e464ea839091bb352c0f290d10912172c1a48671071a237452885cb2a2607041bb91751922273c81d4a518b960d2433880a709a206741bb838d213a078a46ec48911ba434203cc22510e201e20f2c1e5091128660ce8245237907960f28ad514a2286256aca1921a22c4426d866115fa3b6c7f34a1983ca2fcc0f290d115aa28644f84ad59a960bbc3418f8f01f528668688b110cc2286456a8edb144d28660f290d11622352c50c8661161a3b6c76b82e90c864be471087d49623352c0ba88b694330de452c48ddab32352a0f2d0d10c42352c1a5848902ea034c46e817723f218dc1778e8b067a1bf49b4835b03ca212a46ec8dd0911263e105820d218d111e2c08585088e432a496c1bd22f923766a5834b13e2420446e84db17ea221458648dd86962bf44428bc4916f2edc26d8be890cf198446e88b68ed3084416f8eb48ec3263c50c81271259005e0318085002d154603c886709a505d60ba834b0b92188c28b931682eb154498b8113110e2f64a9581748aa3044cacc85c9006200847ba83a1013a075c3b080db259a1da20bacfdd1d15044e053834b162205d42a8820d04165664808819d022600c41d087612599044e1a580a716221544106820b038240440ce81cb006a044c81d50118e3240422a8c8e10b92188c8ba4175962217240ba855096230234acc417583823dd458881cb041a55dc0ba508f8e921bc41b9908f0319401612994d29c4307f4710436fa00a048483287230e4a1cbc3a1836f22854016053834b0ab60672442c34f014e55643a187250e624194a00888491c7187447142fd85fa50bc39585430ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3c0228181000602d404a8e250d5d02d62028118808f0604001818f1d1e068408d4009800603140958ee5001204fc0c080d107f610446f1804501e2357c1ec83cf0f723bb47738e71093a011c04a86af0d561b3c477814f116e3bba023c12b000604fc0c080d107f600242088de31dca01140788d5f079e3b9c1ec8eed018a1ee4738849d016a45343ad818f1f66011a078ca4901ca4592068c12b01a20022021cd391355002600480f11bc500261408ef1018a002402187b91abe3b947748397000605e407284050302220429c8e9700ae0762140c0c500861ee46af8ee51dd20e5c0958003079a3b9c21580f11bc62924202869f0e960faa078c19700a600240ec80439dd204ac00180c51ce203c41eb83cd07b63bb47738d5f093a0a2c0218de306a60fec70740f19ce23ba47728ef105023bb40788053009e015c6f18d5f1d2e22f429c887885033b94095800307b20f2c6af8ee708560acc021877f1c76378c3ad88a9117a3ecc14089ae856704ac1e58ee709423bbc21d910e81e339c4095800901e2126c24e8eef1dce10ec1e782b3094a2cc42ca8fa307910ace6af84a51dd23b940048003030205e46f181950b2a53d432940f19ce23ba4095800301e20f3c773877f0eb63ecc0a78e8f031e000c09583cf1dce1dfc3ad8fb3029e3a3c00493a281e339c47748ee50012000c6af803f05160aa434f86cb029e03c2154cd5f000601dc52488a9117a26bc6f1428b9dca000c0c081790513065c6f14281832a011a0fac44901c104ae7758ee50256073e83b8d5e825700240a080030302065c095413f80120502095d1691bc503c69d18e8e80cf2af402284091235004621384ff1485002690780091dd611dc062848f1dca00441fd806720b2357a033c003194203b401f8b070d421aa43a7877500ce0ebc1da8ee707260e5c1e88ee91de2023448b905f0a723bcc74b917b0aee212a008cee500123bac23b800301e23b9c1ca812b027e357c01f8011160d04fe062905882573b9420483551bc503c677280f107fa0466a0f8ee881e3000c4b040bd960e0ff41cb8011a5fe1a82004c0090022123c05e91d480230044068c0c5086e118a05ecf6122f902ce09584bc808f053c74740118022483a021d1ff149100461fd847700060f646af8ee5007e0f2c77380670ea61aa452480731bc603ac1448ed8801332844da8490800700446af80d10012378c0088d5f01ca017403f80031dd60314289804303a244540cf81b1035e3bbc7718e7107ae0f2c7788ee717323b9425083950776411c3af904b0d520a8c1548a0f1db21b8c45d404380063bac77283cb1dce0e541eb8ef1000e060428980091bc600446af80e500fe03140238943141e3b6445d8da122ba010c37181c11dc63a3c15480c3031e3bcc71b831102b606ac73881191ddd011e0048de30022357c01c80e500063bac062869f0d421d543569225012a3bcc1fd843d08c5010e0038ee70012378c0088d5f01ca01fc0018eeb1b4245740e08ee30186068c7798559056236e2008c0031dd60f640018eeb0022143c7778eed1dca0f6c1e78ef11dce1fdc3ab874f20ee25a471b80471d2d004600890771c6d00460908eed02ba39c47d080c5035e4bdc00492d3033900260018eeb0166065c0c8819b1c6e004402183fb082210547748ee5072e00246af83d9079e3bb424b8ee702ba10ac2e98e710e9a34fc3aa921117660eea004c0031dd6010c2088ee9082a0fec00880b303223a3c0cb8e3702120604650815b02c239c47768a79070e04641bb91751dde3b8c76c842d054603ac00440438166065c71b80431abe056c73881611dda00440018eeb14f2046477783cb035e021c1eb8ef1017a030c1be82851de615649d38ee3117a43d205ec0031dd602cc0cb8e370086357c0b08eed07963b9c772839507ae3bc40ad8e71002204645cc81911d1e0e1c0d7803b010204240438ed9115203ac6b286b911a20a746a285588087004405981971c6e000c77580c507b20f6c24b8eed02ba39c40d78042802302cc0cb8e3700063bac2898eed02c20042059c0031dd603148808d5f016607442898eed1dbe05840fa8e36816744046af805d00063bac772819f035a06cc0d881af1d1e3bbc7718e710102056c71b828906aa3b641fd841101d60a8c7748397085a1adc1f64011a202357a001c2b3002203146508003057e03c46af8281018a0acc00182bf039e04fc05980bd0d020db4650801101e209749a6828d05163b649748f6512dd0afe0089101035e39c41598d5f1dbe056c71b81c58982050209fc003056600440628ca1038a03c46af813f05034094a298e37003a056c0ac8e70827f328406280110566000c0e280f11abe03b4340836d027e3b9c2128063051a4d3474b828105160c22078c0f10e061a5a001c011220204fc77380c5056607440d78e7103663bbc25081ad1d1e02040d88ee3033e3edc0e99029084a018c0088d5f01da056c71b835522f20fec76c8d6305463bcc82585e5208e000a159c011032e38dc1598d5f02b639c415f8119035e54ac0ac4119835e04621c3c1af034a3bbc08cd0a302322722184ced925d23a1c76942bf9dca00440cb8e370566357c0b08eed0a2a13f401d813f1dce0afc18484231dd10c260088ca1033619c41598d5f01da065c71b81911d1e04240c0813f1dce) (ReplayFast.packedGroup 6 0x1243508a4900ee0aa46f188a9033645cc142911d246501260048e37008e3bb424080030082357c0088ee9072e004c01d80bd1dd60f34778841b1d2e03143a7900f075e0fec2028de3286606040c88095226d011e0208d5f00260044774800307963bac0238ee4808302a477680411dd6004477480091c6e3b940248481258d02a61e9801280830f3c009c013194226d400892d309b1004e77380c51ce2010405484a1093a3bbc7769115030244046f183d9002502a605480111dd23b9c05586cd0ec62bea059c3352ac102ae73880091c6e000c0a84041801238dc6af8e71020e00447748ee70856000c772804101563bbc24e81b31dda1434059917d1dd502ce0088ee90006011e58380ed008d02a60048e371ce2041c0088ee91dce10ac00180c507f602a47758ee500823bbc21d814e815701248a6875b0ebe3ecc35488d72ac502a60088ee907fa3b9204ac1091d1d011e35487751191004600880c5008e378c04a8437082204aa04acee50022023400180c51dd602a46af80ed02f202ac773843f122e0f4477880951ce202cc070819f24c102ce0628003011a004477580a901563b9c21f891707a23bc404a8e711dca357c58386a301b63bac6af80ed00ba031405a8ee3034e02cc2148d2f289e3b4a059c003016502d6001890b016722a44974095a136440c04a82f31eda131c3e78f028157000c77280a91abe2c1c35487750d4603b402e80471bc600440558e7121364b4c0d7801d1d1e020405981a51dde110488840b3884a0234062904b053a03842218ef320820a9476985e11db20fec92740ab884a05e40018ee50152357c583869f0d961a8c076805d018a4cfc77784cf044a3a3c14e80810342412a054c0f3008f00240088e37008e3a3c0c1801307b2357c7728049000603c41fd813e808f3b940048e3700064b4c7388107099e3bbc02380a91dce2e6402040a987960042023c01125a639c42678eef0352002471b810700be01fc772804900060314775801301d2060402384271dce10fc6ba83d307a20a7480182a8808f1094020d33f09421b543af914c80233b9402381810022046474780a91dde002471b81090082378c7768003226e02d43604047816601046f18011009a02a47778eed001238dc00180c50156104424b8eeb1dca13fc24080d10976126c0238fa11ce103460048e370f0202d63658803026d02ce0208de3002201340548eef1dda002471b80c51dce126405980ab07f610447758ee5157a56242e940b381523bbc7768ee7001238dc08c8e8f0212000c0c080b4802302a477781191d1e01046f18eed07d2357c008811b01d63bac76c841111ee0a1477380b303020342059c499001238dc00181571dca120405987f6826f405c73840a982d601046f180a9014e104c0628ca11f2902a60048e371dda01046f1816b1dca120402484111dd6125c1fd81191d1e042400180c5026e02a40c091370d921d4c1da8533042200240208de302d6125c77280c51c6e0464747810907f610447758137015206040018eed226e1b1c3528b071abe012424086c90ea6174c77383b51d2e14e41ea8ef0826f002471b8eed09020124001804d00aa357c74b8b070d421d3c80783b5105204da0b5c16b004253ba0b5cee50996002471b81191d1e04240208de31dda000c0628ca10156060489b86c10dba0e8c0b581a1034639c41868ee2829f143c231411983aa01046f1819102323bb40048e371dca125c24089e0823304647758eed03020fa408d80091c6e13fc2138003038a39c424d87888237357c0768010823303140208de3082210dc08d80410322378a020ceed001238dc0a78d5f01ca01047478183023101060a783e9008207520a7c1cf079e073c21f8eed001238dc77580130302060c74781c51ce2075407484270936053a0e7cee71dda002471b8003039e0f6c7728ef10902076477784990fee1d6c3c18379097907665ec8fa5092e0de44b641cf9dce3bb40048e3700063bac00980e90302060c74781c51ce2133c77784ff039d07562678eee839f109447790a4838b133c7d491f51f4101066af80e500233bb477480091c6e357c01d80030082004477540419dda357c06284370082118c21b80091c6e00ec00180c519420fec208840f1bc601cc078869f0d4206040c187390d961ab474788031aea0754738829d06da45d41bb91991db23b8c191874503560d5c3398ef28083116c6af8eed001238dc01d80031dca01cc34f87550fee507c77340139dd63b9400191691abe002471b804100263bb400a83d31dcd05e60048e37020e04242444013a27e1abc36280e9090244dc0098590802b10942048014829f01fc0048e370006031408381a9205e0a746ba413f801238dc74781831abe039400180c51dca45a409a8eeb1dda10dc095c51308c5046e055802107f1046609a8ee481a3002471b8109000602d677287f72a0644da023c0471dca13f4775850d1dde109c05a83d31abd02d60018b0701da2ad204ac56b06f222a449840479dca3bb40048e370902000c4b540098012011c424400980120714023c2891dca011c07281ce808f060400484fd008e3bb404a83d907a63bac773842501c502560c080031abe45a42898eea808f011c84e8e70808f011c24e8ee7031e01140c08e8f0342042c05a83fb012a1aac36e816a816b)) (q (ReplayFast.packedGroup 6 0xd662708358874718241d1441d8a5e1fba0f0c62b03c1106e293859c8833221c7f9441582362c82209c80502250c563028314882353ec349440fab06433a1efc6570d390e8e3018d9e84cf0c0486f416f925e287c0b78995074628c4124c12704cd05be0b78a6904920ca62638d7282df29ac1d18a31125e4db452083df06ee1f2c3d687770e6212dc5258329146e116c9418661262e29940b78a1087bf04b450f43299e5a287a00ac045002909261d18a31082229042078a1107be287c497812d14d62994a698a2b05d241941a7882f0e4505be1248a2b02de04dc52d42499a3a0d3c124957309ce0ca40b3857109ad0f7e50f84111482103c4978a3709c20f7c1768a4a881f103c1a5841114820e8c51886210cfa24bc50f8da714b640dc2098a370fc628ac4428a6a882704b427083ab11c5104686a840f86420e8e0e5892f074606121c3c16d14560e1c49743eda9da24ba1dcc61f0f6a3f5c3e582e906ee28ac0b68a6884cf06141dc826721aa2902133c26714560b745354267932a0fb43a184e304ce209452543ed932a1ddc94d8a4a84cf26541b98371069a292c271929b27120bb43be82e704ce1bc47358a1087730db40e943b59d0a292a1d8d08f0ef9079e26f826504ce52ba0c2c99514d2287c09383b514820de41d88a31030a295426f84b90c86079c8d294971bbe1f542dc8267145607f45088343211d061653481850f9641a453541859462265450f8a690dd21c9417f82fb20ca07f417385f11456055c31f958d07f61f541a6874906e60a8c37b818502ce0ce496a86690bd90ec65348995143e049c1bc8a6b06ee4fec3e58a2b0dd22e3c0b383b1024e52421d8c3b114a90ed64ca8a1f0ffe29a21d8c99514d2292c25881f90d020de431e8a1f0f96049c6f987250eee28ac17f929b068207f452082d71d12476c4f58a5a87472654790816d148228ac50f84e3070f49f452543818c3243621bfc5bb09050dde1bc906886bf53fc08f4357a13230345b694b516410d4e22d85ed204a2b821a8d20f293247f2186ce4f14d50c26731892e85db4e242fb9434857f52a419081ba8487080c165859b04850ae65d88113104903a6607834f16d9038e07480e2856706447d742a989ba4f3a14ec7b11bfd0a2e1a2940529950a261a18708818f033c2608057018d0a06305861308e22762138c1311239089e31792ee83c318bc3198be483b33c7c762823b1b0907562e287c0839f2a742e88a9a838b156442a41a58eca297c56181ff162d068e27190e2833f0d0c14d89cd014a094c01a41518d0650c209fc4a70cae1874a10412b924a394a08dc10317460de40958afd15da138409f410382562bf49fb83791636040c2e386230c32223c08d8137136205442108b0d16464a943e58f7902d629ea0bcc34104a20d7c19d416b8c46171c2108b8f123e0d740bd825102d62934483416b8b8e029486741518256040c08d81370c822c6c32c83790c4618ec447906b1fd21cfc3418b2302a205ec1b492d682a30d0c17781511c92094c12884571f9220340528b7282a30bbc1bc8b1b0c460d341b387e90f76115c273852723823f24a1695971ac23f741c0413782ea534a08dcb23026e2c3409583790c86046c32087d30f1e4f245824137963604ac56d83790236190409b8fe90206171c3118fb915c625145914137963619647ef411b960a2b6c58d810302ea29ec124811b06f2190c3e587ad0e621c4432c85c70c4604ac57e862d06a22c345238ae302a20fa409b41518b6a17eca9e8b22826f05d453d85c7083a023ca808270820704ac57e8619111222345898b050952119c31693290f961f243ca87770f5a040c576837902a22c6c9ca81370cb2147c6bb8483075a0ea434a8a7b02de078456d82491c020bb434685b482a32c140958afd09524ca43e5877713624a6c4a3413f8eb22c8a095cb230cae04ac576936d161a13745d18f7e826f2c6c1bc9242825704fc0959395026e2c8a09fc12b272a04fa095c1511646046c095415182d6054409f416ba3fa2c6c4d88b05161a537409083790c32223c316863d0f961f4c3748f790f1e29eca388aff15ad054658d8fe9111e2d520a7c167069a4b5a09fcb23027e4db4586413f9362137ca6e939a826f0de483487cb0f5a1e5458d812b162635dc24189ea82574db444788e9295207f40ba8a7b0c4a0de483487c91eee1f2c3d687111636532c56d8759049209cc047846d28f61c642b98d5d1631046e58d939502ea3fa2087c9ed143d014e029810f032a04f208cc34b014e286427841098772148c2af40f381d6489c01e90c081a3361411a8f1e819756846c240c5869a047a05ec5a7016b0d3c5c440aba4321e7439682f90bee1662054ca1b040229d204ac211012a2afc58983210155025605a80a913d6025453d949d11a9025605480b5017a27ac10882df018a2b8c4f68094818b02a405a8af2817b0dfc50f40b586f202a2055c2df16d6089c52d40a985be38fc1088a5d012b0c847534049a9762fba023c4c90b2a344a020ce311c8208ec6984013802601046ca823b1da10106120823d1ab5004e7918d79047e3ada005c007010e022c933800b10d900467ae8e1f080a3da2004c0cb05722ee2001cee5008e3bb40048e370082357c01d801300223ba40018ca1072e120405e8eeb08720f34778841b1d2e) (q (ReplayFast.packedGroup 6 0x386c0068e0d093200b46f381f101660f0c703402d810a01fc70680b1017602dc05c822f233a045a006c0b1001a021403f8439079a00b470c8fbd1bcd003e03f808501ae0d2ca02827f1bb609ec6fb800f1c1a061c042807f047608f469283d51c31003e6e7807f010a38540078de7275205cc6e780b1017602dc05c808500fe063c85180011b7605740a9400f845e373c0dc800f001a021403f81c900c242dc70d40d78696501413f827b0c4219f4423800d010201fca0f80d71b8e37046e681c303920af49d48dc3045e11640308dd522ce372a22cc6210cfa211c23f884108b111fea14847309a911661a5867d065d0af60e481c3069619f412882251ace0af206bc17701ad0af6420832e81af13448c7867d069614f4197404d831619f426385ed057a1c5422c85191322072402680d72662373c26594ef250e5022026c4c70cfa14643379525092e11fc914819d004201344c4447f80fe0acc00084cf010a01fc70a8e131c1211fc20388c288b30af42f6952508c211640e1850f0aae033c15e87150bda223446284e10a1e19bc040869111722364815889c8aaf035c998951d0aad0af6a9284c7057a19022abc8f9010201fc0418dc51b9e3e2495c8dc31baa15742ab8dcd079a374a15ec45900fa501433e8621010201fc041850f2676064c4458dd11b8a373c15e88071b92375433989128c8350141a288f90cfa1884040807f010614644c881c92676064c6e28dcf00c23e246ea8dc30aba245c6e645ed911a0fec33e86210d2619bc2f6868d10321902346c66f0d1a2182349c67d0c424cec10e46418c82200440491db0d251906096864110ba225c8ed869c8d271a4c34ec07f010604b4437864111451a46a02888d0cfa2184346817727024dfc2e6941f100e4e2c4c1432f8c425014423871511a61384462418b865e24347f084c30316234a346d1db119e1a34466418b911a3f84252818b0d22072c3fe4693902e1a3440946919fc212940c5812d0c82072c0b6882a89e70d0475f418b89c6062c3758fd10ef213cc098939e89e7251c94d887e8317138c040807f163a13cc0c5468d80fe020c900870f10f519068f7937c865f24340b6832e8c7f137c26e882c865f1904040808311d620e4457890509be223419785bf0b7a18fc43446418cfe18841a4867111d622bc38a888d09ba4df446287350b8e1ec4172463f8fd6231231ec63b06f22bcc20a46339c8239dc0ad8d7086c70d8c733462d9fee000a2f2c2db0bc907be0f782928bcb427c14d42f5806a0bd477b45e1a8f208522ecd4d70069174e4f58abe88bf117c586459d8cc63f5c39682e905fe28b40ff8a8a8acb2ed4a768564870f4284ac3817529850806494880b123208041c3459b98be19c20fac1b303e916460f4881e8aef25fc2c7897c89d713ac4a34573895612bc5d845719106254a2acc1ff04062afa29fc2030a5f163c36142fd89c2080c2e083ab05f902a625e80a9160512f610184bc8a4b4404894829a8a474da491c451b8406511228ac491022514161fc8edc89e704a44a344eb840625f226bcf9f1ebd12f60ff8aae8977048425cc2ff082912de8938f848963251c832895283e707cc694823b046a38b2254c83b030d12260c7814089071cb435844718bee224222fd06316890ace15981911a4d115e31a9522885310a44a38d870c5225f428f842da20a061a214c63b09fa115c341842d0852251c31183791276172422f91d312a5115e4a3842d08520de449d845f08ae254a22fd53127f607f409080272b5e05d41254457903a544c0b589231b7a2582216c62906f24fb2214c3770cb218642df87b50f923ddc26e84fd02261eb412e846d0ae610a44be896112fe18e4543876a88530de440a414d829a53a2211c40b128d0a9e30f82a71106198c16381fd0e6e55bc149440b8406061a1f6cdf9004d0ee61a3901e876b170426e85f2870f1d84094812d131509269748187830a09241da8387166e05020c2c3b5084505be1248a1f076a0e1c090816f20ca28ac0b6842282df0e1c090816f14aa1cac3bd8185085229020c2c3b50492061c1dc892f0fd606121dcc72d143e0ed44ca816f14aa137c30f815714d20ee485983ec8773092433f83470b923fba0c3c38702420ed44ca816f14aa137c39586ef030e059c0c6872d0faa1e3c02b83b9146e10b42058505089b139c9ae442d8e5a287c1da899502de295426f861f07db198c32c8a648773092450f83b5132a05bc52a84df070e04845358657077240dc1248a6b0b960d1ca3892111e82472c534424984920ed650f83b514560e1c090816f14aa41943918f7707da29a4216867f146229ac2b18a4a885b0ed450f8387024228ac0b78a55085a29042518a4a885b0ed41f68a69143e0e1c0908a2b20ca1cb4174865b1496217c9578ff114b611942798a6087db28ac1c38121143e05bc52a83791dfe46921dac16f14d6287c52a83b5148224bca9b8a4a876b544c5358a31070e287c0908f0b069a0dc4a8687410be23ddc3f38726849328c449789950492287a1c3d1fd143e0e1c534816f1482044c1f64387876a05bc0898a41070e287a1dac16f14d6290450f8a55085a265409883b4885b287c5188a6b148205bc497812d05ba1edc5154429a42e292a211c185125d0ace0d682b2821318cc08440f3847603ca078c03901e1) (ReplayFast.packedGroup 6 0x5aa192cfd70bfa1a1a18ac46f2241045631c8b8f06ba247ca89811486232bfc0fdc20b03f50c2e6d981a316a50bf654485bf16950bde125906485cb046c293863901721f2c39282e521c207f417c82e71f310b9624f82e50a4e43840fe80c32972046c31c80b90f961c9417b82ef05fa0c2c7e3817705f217dc4c680b90f9618644e587b4861719bc94c42fd85de0d741a0835e85ef02e43e5872503fa418c17e894b05ed0bf68318a81164e2c9459482f90b8a17dc43542f781721f2c39281fd20c60be44a985f128c207f417c85f720c62a0c59a8b2f0b8a0bfc9cb883d1762072c4dc42e586da422c06142bf8422055a15ec3810bd617dc38d429184424d1a006c00d238d0a1e0068e2a84f700346dc4273801a1af2136c00d062109660068d6284af003435a4221801a1a220f8c00d0d09073600686be8387003484941b9889202fa061c2570a4e167c72f81b904b215243338b8101860de400394b9038608a4115826d078e507c2bd902703e208841858365238203840e381cd221e0fba110c221219243ca136c22b0b3e149c5af936083e338fc1438f111e023c5478f8df5080a16b45cb41c38b3e149c06181b90a92199c5c08e5f04ae07f41bc86230c724b842c083c720b6178c9a4856b200e08844548e3f14ce28845098551145906e6293859f0a9219bc72f8639291606e418792e10b020f1c82d41b98a4e167c2a482570c72397ca1c80c30cde0a1c1778fc72382199c5c08379063208a47fb81b900ae0c520dcce3f0c662612061c2570b3e030c0e181b9087a149c0c541b98a4e167c0618f7d2af5030e2cf81b9038652e4a0f8f4701863d342bd83c70a4e07c41e985491e6a199c1fe8b81147222a42b585e283e3167c7d181b9038652e4a0f8f4701863d3479a83fd1735030e2bd859f2972149c29983cb079e3e8c6c18aeb1cbe3cd49da8e0510f2101445488c72192030a0e1c1b90b3e52e429386390b024d84a0f81c307963e8c5758e5f1fd64ed47e6929d10422b220e1c59f1e9a149c2c094b9283e167c7a394b90a4e397c2a48f351f9a199c1fe882117022e5a0dcc1b90a4e43842cf94b92af6397c79a8ed51fd64ed47e6929d1c0a3fe4a1493151e8d06e62cf94b9078e0f140dc8f4d096e14cc7a883d31e6a360c1fc803f01da3a747a341b9879612dc7a841b39d223c041928f0e831718e47ff957a83130eac10185c105fa17ec2fe854327fa0d620b9cb810cce36fa0b5c5c30b31057617f86610e521e640414153857e56ba09bc345280904660969084822f37a424282631d4d04460d78d508207402c91c40d9a952169206bcff9235a141205bc46b05fd02466328c1902be3152042c0db06ca496418940838b1e50aa040c121023101fe1a68168805b2bbc4d9809114f9003e9f485ae801b00b40068379120a003c900402d920a00341bc802d001f1ebc3e6800e805b00b40068379010a020c47888c5004e16f40fe85b50bf612dc97c888c805b0034016836d00fe23e431c88f11226149c1bb87cb0e6202dc177800d026e3e6446f883911a63abc081407f810a020c9e6891280fb0c04a7f402d801a02e446087cb0f5a0b9406b87cb0f5a1c9438886e9171e223448280d910d201f40fe802d02ee20e2016c081010a01fc0418b1d05f20bfc46985fb024216d420c802c80fb003403e816b004d0366006863b00fe020c2df827303fe061206bc8af0f961cc49be811b001902ee0a08625022102e61bc800f896e190a006c18b118200340078868801b003444680b383fe061a006c88d001a02c61658186801b003403f808304da1c4c7e882ff024e206a007c00f122501ee30d907e801b003441c400f920a003c0c5807b016202ca05bc081010622bc8fd88c081670204041887323f621d2058c07b001e4df4457407b801e021404187350f6248049e688f9111a22bc478890d0102020c2e48dbf03fa4f42007c00f120a0d0c03d88c5121a02c40068085010620e427291f30e7a23c2058c67d11d501ee006863f0cae00b441c80850106062437686f10f6201ea016c5bd1189003e48683430b965014016847508e6003a016c02d016224341a185cb280a0bdc0be8d6b207502c648683430b96501400783f515d22932016c90d0686172ca02942d09a60fd4007c90d001a01f40428083107223ac4828fc309be1bb48f987b111e24f347ee802c801b24340c5800d001d013631b9048801f013400794ca80f716d42f48662809b0204041804d12262304457832d0c62237a026c8eb122613a446f400f801e01340bb92c300c201f40bb8dcf00f6044c03e829102ee373c38a940929de02c203dc17700f60fcc030910f01630d2c0bb82912a56135491c86130536242c96a404d801e020403f8083118201346e295791b92244c1a788ae80c34d740d989a6805b106c47c400f91d6244c4608081010600b40c880a71226231404d80a100fa021406c88ad120a139c17a85bd28d611cc47c84d90b42003a026c8eb0102020c0bb88c1122600b645791fb069e237c39b8678801f507c45093da801b0134006867d069650140e19331241a0cba006c6210cfa211c03f8083001a28146f6941f1bd6133c6f892d31b6e128446f400d869619f400684c3065d003606b8dcf010a01fc1a5940504fe376c13d8df70cfa097470a800f1c2e146493981c31aa2)))) (q (q (ReplayFast.packedGroup 6 0x30cc6658d01007a08ec0758cf700ea0e5434f8755203a0ef42198d150ad232ac215c1dd259504d602383cd186e325c6898ba90086325c01e8009199e03ac11d80750d4a1e0c35086ad0cda199433584fd08b610ac23183910902058425f81570302442c09a8c51032231f2231c50f213a345c24d8c7a885719b4332866b01ce0e441aa8c970012333c311866d0c4a19ac14d8c5104ca4cbc4dd8aa4872f10c436842af855e177402386230c4216940048c37199e325c6778d171a3603ac11d803d05460e260d584350da10b6600480eb01ca311a157c43b008e0024015827719f630dc6678c9701d608ec080850f08c60fec03a869f0d421d2c356874f265e31444508d09072e0ebc15783cb15f63412157c66d0cca19ac689848101aa0e4213bc6230c421692015c02b1856012c60f41119412353a049c009047208dc6124047808e024c2c583e50c42189428984c88127024402383cb186600240438cca808f011c1e683cb1a260246310862520f9011e13b866d0cca19ac16c809107ca33ec682803f072a024c1c8804718f60c1c08841499e5e0842088c009199e03ac6828caf046a0abc68d8111225a32f2049c009199e03ac31186252356040c0a08caf247209740c0903f020a1a8499c86ad197a024c13e8c50808f002466780eb1a0a056caa7869f11de345c2848046812309dc31186210c4a0f5c93793690b4a154c1c48149064248e404886010c0e0dec6d5887081230524517842b012223cc633442b82b623cc6a68d108713188c31285230c42188c13b85a50aa60e246308c55007e002462d830706fa31621c4c62326d20f5c84d86210c4a31e4639848102c212dc4b642d98c4630b461b83d726d230cc16c8c1b071230640738499214630d21c4c6230c4a148a16cc6230c4a12740738523183109de66980090c46180c30086210c4a1bf46608c2705b233842d283cd07ae154c66a8cdb0712000c2c48235106610ac66b8ed708b609da1c4c009198203ac33686650cd643b416b8ce50b3610cc0b08e9886fb08d41509343207d0b660048cc1010f09040c3402b807e00f464540098012006c045802b010e49dc93342d780ae35ba0ebc621030903fe6148e9919cd03c64418b4481c733b41818cda8087188c310862500863b5c4878203126e2f4a004c66d0cca18943358009028201ac1c4824b0b3501ae07f90ac8013002416b806b030203fc3109079064223ec0eb90f719ca038c62489411a4603c466d83d107ae335466c80ed206a413c00140f18c46188431282d9130a251c0c3820312e1038e31083210b16188c31280e319b60b644c28947030e03c49c7897103fe3072071c4fd07a20f5c2868d5719b2038c66942d98cda1994335815f02c231c484e859a85af1884312838906f901ae33686210c4a19ac35d83dd07aa0f6c83b9101033a107c9698dd700d60b5c1c48b5719b50b5e31083211a9234b459f8cda80d7188c33686210cd6261449482d700d60a62023c6210c4a011a004c62121220b64004437d83962d5c6b642d986f23382004c62101fe188c0048a5d05b20b8c31089850c461804303866d0cca1894335838906fa338490d8bc3025a166c84e8316801318844c280ff0c4619b433286250cd6002416c82e307123384643921b17864da428242d98c420ad416c832109ad002607f800885c3161437940098c46180c30086212192436c17084d100121bca2a1c621173514f620782d68a0b48e4096859a89af180430390a889a3188c3109030899f2fe42e88bfe8997297462b44c3869e42f2242c5cb014e1c32094c12913fd11fe1778eac88d719840418203260d117e26b865488b31104887441b869622121fac2df1d4d03d63da865d0cb203d458d43ef896e232a10bc35b042d0f1ea4e87b4878755340c3438181721f2c3bb83790aca41ac2fa889b28c625421bbc7cb01710d965d190631b49045e6f481171bb237d2124c21104910d860fe84b886bf01242598bb486b3283422f432f86f227cc08d81a3176d0cb641889ac857b16fc4fd40fda83e03f206bc46d1ff246b406b90af1fa508161b0817b067107ee0898ea8825f1c9432d90631f6903ee2d1889481eb0de415e401785de0d0c42d85c90f5a07ec07a824504a2005c96b834d025e22b47fe832d01f608145de432d8c46182c4c7814a840b39e46d9905d07d216ca097cbdd040a04bca028db320ba4eec19687b5171226fa097cb5d02260cbc2de87b50bd204ba197cb7716fe18bc2e88ef4840b2f7458d89df065d04be3d687b50b62187c57c85d11601005e00b802702ee03d419a825303f60cb41a182ef0c6e013419b9370802f05dc0be80f504a609140fd82ef10b6188c0fe820d131e354c6b086270c6e08149dd8bdd01720de425b87d10f921e8c7bb801717822c6c4ef8db32885005e3d6872506b22b945198b7716fe271ca0c85210e16086c2e893cd024604bc00b855e86b31eb42de95ad20d6279443389dc81eb0bbc42d862316ba39247dd834d02fa03d4106898f1aa6189c10283792b1903d672483430b920a4c14c8def01e90cbe30f8db30f690cb65be8bbf277656b44f1420583f61eb4102860b0c6e2df45df8c0327762f1c5ee85bd1fea1ed41f48ebb13a50816177885b0c462c246b441fb83f608346d641fb85de07ec293863910b6188c6b4416b840a) (ReplayFast.packedGroup 6 0x468c02b80370c46084412e90970056005401e862101aa090411a8ca9188a329462c8caf231a102435987df1a8e1dd465381611756159c1e88d1481ab00f4023909703ae07ac8d180370c46084412e802b002a18846188c21182e30ac049918d081230dc35987df0eea30b45d585671871011e00a8621030a00960238025183e08d463f402584760092023c009184a320c1188c9e8057005400486230c4216943798c37199e32bc11a8184802b0024311866d0c4219ac00a85a50de6498c61b8ccf0056011c64b829304762842023c0090c4619b433581e9029100ae311825d042200246678c9704be32f200ac6230c42011c00a82110056307c03bc4150ab2061a015c6210c46011c00a809506da084403b8553007a0f8c2b4802b01aa33fa015c02b001200f45e4855307c212940768d0719fa326c2be90f1026903b630b82a5030e08ec6468c13191615f4143875d208e1c7c3c3877105a6176c5d58a150b8a03ca023c077008e00f4311856f0af630dc6868d1b00ba061c11d8ce1192e1644181830719f6314467780ed18f5005603b80470aa600f400a8c370ad230e461882a5185a10940778c110c2e30ac1f0857d050e12943ae90470f0e1dc42ed85d7175628542de80f3880e13b494b401580ee011c01e862300ba005467f8d050ad2341c0c3823b19aa32342c88303060e33c46268ce918ea03b620481a704b1005601e80150ad20f8a00ac25d00ee154c01e862301aa005467e803f0afa1d5c3af86ad0d52463409a8c530b22326a00ac425001200f45e480770aa6188c33686650c4219ac20a8187047603b46438cd30b220b5c74c8c49002a166a076c25d084a188c181830701da31ac639859105ae3a646208c55002b049c00a40ed854a109431180ed191203fc673859117be312a076c2a500ba069c139825904f60a1c7df8cf907f60e4ca778cf281ab00245e48d0f19ea0a941438cd906060c1c67581a718ed01de0238553007a00246678cc9184a15bc2b480ed198e33446608303060e330c63782b1034e0a1c6624047807a0024311866b00ee332406a8591198a107c0238c4681ab002403b8c250c42320c11f818480ef03cc01e8c310c4619ac0c3823d183e164420f8c171856011e20483790a8500f60048047007a01dc07b8c251866307c06a823d022103de03b803d008e002407b8ccb1906331411f81b98a72044631186210c4a28fa07bc03d01e709040eb40e7890211f49ff40d5983e14e46154077879601dc06a82c320c103561e5803d0b16022e31186030c0218842bf86f280ef00f42c586230c06180431082e0807b01dc1eb8c37008e00ac0048ccf192e04d434f8755007a1884312808b0a121322045c3cb07ae341467d83951a2e10c41de83bb0aa6128463d808b087a44e2045c30f022101de3028077086e10ec2694077808e188c31080771a26324c1e684630b4901de06a803d008e002407b80f30056022c10f80e70d3e01dc641903f18fd01de0048135193e08c403b40e780121d5480e81b901ce08ec07581352b4a1a9c10c8c9c837300246418c7f190208d46c740e7998e327c6628395046210aa045c047007a035407b80f30056087c16080090cda19ac14980e70d3e022c31186210cd606c44768a5d0a7a025209ac23b0655039e004866d0cd60a4c160875501ce04d465a8cb70fee0e547b18cbb077a32e40df8433011a213c0dc8cbe81cf32346458f630fee323c0738c94826b1d540048135198e33141df849d061e31ba09ac6230c4208ec075829f04be01d4353871f059e0db404a40f381ee035401e804700120f346678c97005608ec07580750d3e1a8480e86ad2b4a32bc10f8cbd01e63f1409a8d1b0b5a342210fc1011a6d04d600483cd199e2aec47b83fb265e314207bc0d5007a011c004866d0cca19ac2a98135079a2ea46678c97005608ec07580750d421d3c48b83c91a1200841c9821f072212041d783fb080a314407b92050362347c149421f8c4a502209ac3e50aa609da06ac6210c4630dc6218c37079a30b46158047183e30cc0048c25007a188c30186010c42035461093a5058a04d41179344826b0efc7b187f7121e30bc61a8461037e359a06ac03d0606309a01ec03d01aa0f5c61b40d5807a0abc2a980090c06180406a83cb07ae1614682945119f6333c1618395047603ac8bf869f0eaa0ef47b184311a12345c073c08d10e1035601e804707ae325a01ec2af0aa6011c0048135007a320c60f8c97191a324c0158c8b072a022c34f8755077a10cc64d856906fa31fa045c009190603ac81f807318fe057c643830718d500f609a82af0012118c01e8c25186e30a46168c2b030e08bc61085691872022c61a81ab0ce6010c27e84f48117143c021403d826a0abc2a98009007a03546638d0519d208ec07582a300ea1a7c80e95a5194e15a4683821f071232dc681808b057621c206ac03d055e04d4231855300120f9406a8ce7198a0a8c11d80eb00ea1a7c3aa901d01ce33e4ad28ca50ad233f41e0850f121d039e0d5839681ab154c0048395097e330c26882311982327c2b48cd109ae0b6406a8c5b13d2039c28784991999135e1588009050e069c1838c6e89a300f42a9800900ee1a7c3aa901d077a10ac2198c9f0ad2334203bc00900ea01dc16c816101aa316a25fc23b030d118e2a980091a26)) (q (ReplayFast.packedGroup 6 0x3fa00dc02907b21294015808504222cdc22d845508ba006c60080ff05de0d0410281d0814b0c04422408580520294a3d8084814b37e41eb9382810b00a422e8455110e0d8c015820f235a07a481983d709224c440d7878480a752e4014841107ae12441408df88057172c014845b08ee0fec015920f07b213141e583d70642104402981d30302029c04286f31b063cd479f8e05072a20d2042c41d010a133495140858ad645c2029c0090d06474a015c0530056483a029c3470b96560c014845508ba0bbc48f8251040a34ea015c0290056029c1a385cb2b06116c22a91fd090a406c030813902e2179401a402b805200ac1a38e8900a647f4875848f068e172c22d845501aa228474040538fae47f2015c0290b96560c58483b915fe12441eb838d082100a601585cb262e560c20f9101014a00a45a080f9098a0f8c2d28b0908322e1c086805307720e340048419074652a413e80850635014e004802b0052172c20f91011682131407c83e30b4a13040a98683051900a60048639297200ac2e5841f013e0294ac19119262e483c8fe846d0f8e55541f98c3d0982214401a810d00524da4029832101c60bca029c34706c63a2418b831d07164ea44e6402b8012201490791fd08da1f1c01584a500a652e41d28851012a044473780ff969a527423691fd01fe0de405c906b0f961c941ac84df0bbe0d4419640ffa6b60fa4a09949d0242297407f8b4f05fe16743948beb13fa0a744fa411185de045207fcb1b162a2b74a3f91f280a703fc015846d23fa20140888b731f9652a402983f311d2135480084fa82231f1c2d2802b23fa044483b83e2822311b448b91d5088a3d9a07fd1fd042240945b940fd86a2046a07cc3cb2019038e2368fe501c64d749b2817e81ef2deca30896081e736d4a0c40ed8c6e193a071c0bf036e135206ac4d30a163d9a060c477025a07ea04cd557030d024e1a782a6812307fc165861f1f063e4203dc5c10cae4234241807a8117168c31b889480bf0de41f693cb2b5d011e004873e807b04643c5402b86a6033a012c5bb05110056943868280131894004862120f90026004802b004a005431186030c0218841ee83d50b4a16241838cda801300ac004803d1996344c023802b007a344c01280150c46180c30086211fee218a01ec0150c46180c336866b00be39cc01e821080bf00541ec805f004a00541e9808a80bf005480b8c9719f634340048ccf0cda19ac20f829b18a210241328a9e805700940158d150012332c1528c79002a188c30186010c42017c1ea83db1a0233dc68580ef0b4a154c2c48287034e038a02fc02b0c42344c31186f3004a00246658d13002a180c30085811fee011e649823d030d00ae015850d1ab1010e3ba81cc8057005401583d9008600540158c791a220f3c68980251a2a3404a288046808700541ed802b802a00ac02183dd004a0054311862107a63414a2886f2808700ac01280090cca00543028d15199631e428c8d111a163404152843500be06a407784d307aa095c1fd80fc805700941db804328a200ac68a8c791a22344c023c4a10aaa2f5a015c6210c4a132400a83b7004a010ca2880090cca19ac311866d0c42189407c804712d241dc379802b0a4a0e441008c96808f00940048ce518e2337c66c8ce119a6330415281a901de09b2021c01507ba162c03180250012199400a86230c42189468a8ccb182a31e428c8d111a160a9421a81130352128407781c3082a2f445f081f9174e1ab43b3816b034602648808c4e804b0054311866d0cd600940288211234600f60f590c48057188499b4025805600944b2402b802a41dc33580090cda00ac14d80250c4618842654025804a005407c80090c4619b4310866b01220de4292910106421b7c20f83db07b2344a015d1010029009600a8025005600f41e98ce10012330400a86230c06180431086f3030e161411e8ff7190d00f60158ce10012330400a86210c4a336c76b8043046e18b4643402b802a188431283dd0b2a336a012c02519b2173c00a86650c4200ac67083d507ba335466d851919a6139c01e8985269e4404624403d99b6189498c86f480570024660802519b213f400a86230c4200ac1e98cd519a61b4c0018ff7190e14e41bc8bfc805700246608025000e005433286210a3203e40fa82c315ee000a012c0150c46180c300862107b60f3c67082e1002a0f6c6708cd307b2336c0048cc11fee321c11e81b8802b18840c280470056005401e8025012603046188c2118460a840778623042209742a988fb06da3c2437d871d05a5030633580090cda188c1088f2f03b64da42a986210c4a01745e48241046a32a46578003193a0304291832118b205840ad8cab18da0f441bd90a3194a329c6518cad084a15f40d58f9a81830a7c657825d0aa6188c3108625194a2c1c34f86a90e0a1d543ba824d0afa329c2b383d1196232ac5d58a15096e2f0c5fe88fd17c1024e0238009002a0094015803d199230946598c9f1792024c6678cc50aa6002401f80d5198e15f4060875c81ab154c00483d119960354039869f203a3c2206ac0090c4618940b0852318b5011e00a803d0012188c3108047042207ac84b825d234600dc02b81d701aa33246128c9f188e331462d8093231a102466787df1a8e331c0b083d1199503560eb804703d6) (q (ReplayFast.packedGroup 6 0x4961bc81248213003406a810903dd0496a50904c82134db4314865706f2259c4e882aa802f003406a837920d21f2c39281ef030e046c00b82ff03fa07fc0ab84f31df1005e06a812123fa092a006c1ef117e0354006811b002e198408480bd1b12479c5a140bd86f241a43e587310e4a564c17489fb017a270a084c1ef02360de483487d50e921f2c392810901ef04946d2401783de046c06a800d06f241a43ea87490f961c9431486570bfe005c07b84e502122ccc092c01b1679042602f955916b903de4de805f13c1005e314865706f217fc83487cb0e62186490489fb138626f49fd956d016a3f5423d85ab064d00360f780d506f241a43e48f770f961eb432b816f05ca0054006920913f60a244fc400d83de05bc00a811b030e03541bc906905ca005c1fd87d10f4619841f789fb106e27e42e8870b043612dc4f393f510b2042409281330019005e42d837920d21f2c39286290cae009c0fe8b55002e03dc4e885fe81ef18ec25c9113082903560d981ef0b920d2c0e5900916aa035401381fd0c520de40b784b7023654c40ea80f703b238f400a41d9a106510a0eac11b03960de483487d50e9219846d28db329da25dc4ac41b3836603560c081ef02ea03520d9c11b06f207bc01381fd2a6241a43e686570c3203f413b8b332106075454440d583de171c10e80d500aa12dc88094b901fa06cc079c2df03fa17741bc90690f9618a40c3863b041e0c840f4800301a2417449f80f32a625184125827712a506ce2e3821d21a63afa06ac1ef0b8e087488094b90bba03f40c3854f00823afc0e88341036603541c281d883670de483487cb0e4a24fc12582ff27f607fc4cd404183de14ac2ee81870c760b7c19092e903760e8c0ec8fcd2ab601049698bd520ba24fc09689531cc606ca07ec01b03de009c0fe837901f907be14081ef04f6095a140c27b096e05bc19741ef850605bc5fc827b050205bc0f7822102de27cc27183a6850305bc5a3827b02de0de483487cb0e4a18ec4f984150916419213dc27b2a260a0413d828306f205bc08d8b4720d21f2c39887252a6202048534281830e09ec14181cb06f241a43e5872502de532c1408b132a9a2afa141c16f17fd09ee31d809504f602e43ea87490f961cc4392816f16262d940408977050109ee0b78bff04f620441bc816f172225143ac828109c20882140c16f168d02f605e953c84fb006c0ab427b82de2d9213bc17704ed017e83181fd00bd036606c854a84ef0d141ad913480bf017c013416f82de170408d8edb030d09ce407805282df05bc1398b9c84db09b458642738c5205bc2998811172a147c216811a84db158c573426985d61a520b7c11b01721f2c13485cb02de029c13691f90242161c0fe84f104a205dc96b8369081d09b6134801b02de046c05c87cb0e621c9404087ad0f2a0de44a9837f04da161c0968b3a84db02e43e587ad06f209a40b7811b0e621c94040879506fe09b20b7c01b0496046c05c87cb0b0e080c0b7826884db080c51442698c7a02e43e5879506f227ac6bb8ac684b306c44858b2c84af006c15f41e797860a0c5cd418d831a3dbca57418d8cc209a40c686eb0dde3f443a382ff03ce0dca118c61f0fb508861188015176e07be32c801b10222e44110825717fa0de49b681ef17a1095e00d8b9117a254945f4844f162613744be861f2a2d088600d8b9110222f441778bf7044218dc2628b1317fe133c30f83df17d23e649068ffd109108865fb881117fa02e43e587c90f5a3ddc1448bfe83df19645f484dd09590056118834305de00541108bb1093e2eec29081ef17860de405c862b0f961f443e48bc520ba1eb43d18f770fb23fec911855f069a16f470785b71c9107be110816d0b46074c0ba81ee844300540458bc305ca00545dd834305de2f0c1bc80b90f961f245e2905d0f5a3ddc3ec9223069a36cc72487f9048a082e1f493cc802b216c42f8b55002a1a0c77d81d2802b0d0c00a835d2a262bd200ac21f0686005448f835d24c6052c304811e802b172410f820b06860bbc0c38337002a0a6c42f910106424ba200ac5c92aca216c10f820b15fe0d0c6f7801504420fe439e867d1ece475200ac21f058e082c1a1885b15fe095c00a901e84af009cac38b5521ce0d5a126c34328fa3792105c5c906860bbc105423186860bbc5fc8bbd0b92087c118820b8416094ca68891f028508c600d885f10b6302420a802703fa08c4090894c84634f7c05c422189220d0c80f841928ea19240dd421f90b60bbc18891c0843307f41d842058b9603fa100c235030d07ee110875683df3ff472f4081a0c641940fe8080801300240f741f9801226d20fbc0091b4507d6004853083b700247c541d780124aea0e8c009148d016e004805a839b002440c41c3801207da0dfc0090fc906e60048374836f002421041ab801215d20d4c009227505fe004857882e300247c3415b8012211a0a9c00912e905260048900826b0024a84411580122142088c00923a50436004838281ff00247dc40f980120e7a071c009245503560049174810b002428b4061801219c2029c0090c2900ae30d8e2280531e2c86e8a00803700ac00d80290f8e0252014c01b10be0c84029401ba41e00a48fe802b08b6006ca65918f00c1006e23691fd003612940428b37005600a422d940f1526) (ReplayFast.packedGroup 6 0xd340d482c728ee05ba03cc00d2995008e05c800d82ee04ac1698345010a026c0ce812100464e04a95935d09aa2a9c305861303ee07bca0f851f07c212941f1858b0019008e03c81cb004602840e4817881430d1419d833904a2184c44584f709a9026e03c81cb00460d14050809b038213dc0e384f901a9071e03c81cb004602840e0809b02f10706a9584d508e60bd20bcc07909ee43a40bc4085810a01e61a281c10b9606fc341838f11b601e20e0c177171e05dc1a281c10672184c26c845909a9070609582d3056205bc1a68179066606c40e09381258613ea0e0c1ef07d251dc163863903ae4b0c1fc417982ee454203cc1c102ee05e40e3807901c20fcc9c0412baa260d14095873d0a221a0a095c177270254ac26a808d0c1e0e840a540858696172c0429316818f220c0ab402d80c207f411183410546031c09582af05c200b20a5cfdd0295087645f81b7843a081437982c705a6088c15381b6843b0b4c1558187058e088c29f841483e7062407a41b78a3a0c8207ec3c900620084182407d80fa06dc2dc8223171e0a340bb82e1043a07cc7b880fc80fb07bc0db85b90682088c32c90ff171e01f40b38327065a0b1420a81ff01710b160c082e101ee0b14a53432d882a0604195c2e11d510c9e5c7817b02fa06dc2dc834104463afc16983272a361bca193c51f064302e494284148447072c1258f210396088a016cea900590c6e169820308290c461a2817706790c2e790845e860f187c8b142fda09205a209fc4db027d05462e4815085ef149c31c802685e712340a7868a85cb04c474242e185ca006c17040158a660052172c25709ca083a170c0f509c6083a16ccd9d03dd0b4616882d285af2834455868b0bbd079e5868b45141a220a006c00d03cd0b4e0068bfc80530034014402d801a00b2167c00d130903a600680e8859700344e2400b801a002a095c00d02550b1e0068c02858b003485f42c3801a1fd215fc00d0f2d0af600693be8577003481c42b1801a414a157c00d29810aae0068b74854f003473042a3801a175214fc00d1c7d0a760068772852b00344924223801a088a149c00d0e410a360068c0c850f00348504283801a3eaa140c00d112509f6006890884f700345f04277801a2db213ac00d1541095e0068b9a843b00344cb420f801a28020f9c00d134507be0068c0883b3003452b41d5801a2ae20d9c00d15a1068e0068bf282df00346074157801a2d3a099c00d116904be0068a38824b0034559411b801a29f2084c00d142503f600689b281ef003451040f5801a2f0a079c00d117e428206cc00d2b0d035e09693fe81ab563c07040bd801a0e1a05cc00d159902d62e39564811f0cd4a05405f899e2fda013c2ef00a5005e56282cb16cd003607e81ef05ca005c006891f05de214c1a0802703de061c931814104962b04047815700be171c3048529052a4e0c8ed810d033e07cc34b906e811f18ec12580b90f961c941b0405f8c7603640ab400d80be12dc006405f81721f2c013811b0e4a0bdc59e400d801a009c08d83790346280c4f7800d004e046c08993f529da10a44904027823607bc0068113002e12dca8983812a262d34013404192a6418c4a3402781721f2c39281130c3205d401381fd06ca1ed200bc63b001a07bc34180170b92017c04780b5008202e43e586190f6a04445a640b58b92009c0fe80b90f96186409780f5022226da047c63b0db1017e00b80b90f961c9431d800d03de105405e8b69011e16f45958b5900be05d405a8b5c817b005c05c87cb0e4a00340f7808f017a05d401381fd06c902f60f7863b082a02e43ea87490f961c9405a80bd2ab2017c5e240bd83de003400b808f01ed02d60f7800d002e023c31d841508ee035405e8d8926962d12047c63b082a1a0c0b783430442023c6d380b481ab0e6c50140b58b7a18ec34180b523b62e2a05ac47706f212cc8ed830a811f2fbc4268da713f5005e31d800d030e005c047841514e203541af8bb5119602d417e94cb057a268205ac0b90faa1d241bc8ea1016a3f542d38ac681ab023c00d94a0811f0de400b800d0eb2023c8fe8112811f07bc1bc80170eb2023c01381fd01721f2c392863b0975023e0068040802f003405c87cb0e4a07bc0c38619298e0c3400b80f30f6a010600d8112802f531c05c87cb0c32009c0fe80f5004e07f451a8f9701aa2e72006c1ef002e171c10e808f01ae010400681870c7602e43e58711082a04240e5830c8213531c56781ff04e9035e00b801b001a0104a6381870c32035c05c87cb0e4a1ed4079c5f70cb22b2ca5e8b1e81af0ddc32f94c7140648245e24041802e00340f78175003612dc31d8bc51406232c20a401783de005c0068b9d21ca009c0fe84b7122a2c8c4728b551fd9005e00681ef004e07f431d8b9d0082005c186841501ab02e43e587111cb61f543a4872520c62dbc501897716a101060f7800d173a02e43e58725004e07f45658a7f1b7a418c4d282771519005e31d841501721f2c39281ef004e07f4006818720c652f42fb84b7002e09dc5a84017801a53240f7802706f241d4a3d80d7212a247a006c0f3001a03540f781570b8e087434b932121c209f400b804081e703540638017001a035409981ef021212dc2cf8547024a087434b80f2826707bc0848547001a0354a3d8055043a))))) (q (q (q (ReplayFast.packedGroup 6 0x439c12d400b8102001c011846d23fa006c06c829303de2c240fe820d0016027c0448a6e8017048416385210046020420a831507d2003a003c0230016162c51e800b01720204011858b0526001c00d80130a9a183c30488e90a521254156814680170a4c2ee80230016004400d8355019d0046011801b002211b48fe809f032a0b32008c0230036008423780ad015e03247d38079092a4adc9ae400b8016008c00d802d00220f447a1941f004601168a391d4805b008c00d80810a8e02e4009868103a200b2009c2c703de148414681fd0046006c157846d23fa51e40909095123e105412b8ea913b613745a240118046006c1578011023606cc09282750c3e11b494383df03a900461638023010207bc290800b00360abc0f080110b621ebc3d987a10e2e15840098045082a02cc1374045804607bc163801b055e099404d8c991d8e1034547401383de008c00d82af0b621ecc38b8de1252237f41178184802314cc23b8245048e00446f08e0b1c22012c12f8063072a0ecc6fe874d2192436c3aa81f1020a004c70e8431077612840ac88a6802314cc23b826304c23b1c7648eb7008a018c1ca90c921b60ecc3a6875503e204140088ecd0fee3b3c009d36d09f5004623b84c107ae13ec0ac8ecb1d9e39b425080668017008c00d82af01020b1c0f785dd0526148468c80130022002c2a68ed10c1e23a424a82e11dc23a0c05c82631c3d0046011801b1ff2026479190db050a0fe4008825681333d74011801b01320fe47b4809b00220ff49da8f6a8137008c00d82568133008c00d80df019a03748dd8f0d01324ed46b380111c3e098413a4099a2520f8a009c023052617747ae82c703de148400d81e1076e507c2af8f690f4a1e3c0098ff9079210e47b583fd04ad004e01182930bba002c531854d01fa13041e988e921b6004c161408181020b84379841505a6061c52281ee810306dc379841505a601e40c382d902ad01f606d8fe2804705bc04c807d0136008c0d1811301ea187405e86570fc21dec13d8295242d01f620a815701ea01f4107865b017a366203ec1570cb6008c089809901ea187405e86630e5a1cdc03e8081082901f6011807d05a6055c08980bd082a0afc441407d817a03d430e809902ae008c08981750cb61054331872d0239008e04c80230d0203d40748157008e01f2074c1cb05c203cc13d4099830e026401180f504ae138430e80bd02de195c331872d01d2072c0d1813f04f503a620a80f50046083cac9800d02ad026620a80f504ae138430e80bd02de195c331872d004602e40ff954d05fe055c14a82232995008e20a809900460b8405e82bd27fe048c0ab4099817a008c07a820f082a07bc32c80b901660cfa048c6570985008e0b7841504ee03d405e802302ae03a4048825709c2035c167409182ae0dbc04c80b88047195c011834505de026c12b84e1012103ce20a927d059d03560ab800d024502f606a81ef0b7e19842dc80f504f602e405e81a3041e03cc0ab8283027a09dc20a8295242e086405b413d83de16fc00680b881e702f406a81a304f603d409e841481ab07bc2df827b017202f4079812302ae05bc0748631029619dc2d380d50829052e44f8276827b0af4251411d878602e207fcea504e5038632d82e9051e3f5a05ac5c923e102862758186803b3cbc0f489cc801b05b400e80a1001a05b405a40a182da028405ac34310ca00a2050c01d043e247c129846d0bc100760508021003a05b41ae891f0526097401181ef048a0b841a1886505fa18240a582d0814305b448f82930bba09740118253171e0d0c432802902fa09fc07f8b87027a0a542ca84c91cc90036091891f04a62e3c1a18865001a085417b811d08e600d2006c1fd001a10541068287052a0a341954029824600a40bd8b8e8053048c0148251123d00a60918029117e088c102841526da0b4c12b81f3030d027e05084d880530bbc0918415001a0b841a1816f0cae07bc10781a300520b4c2e4809f01b2481c18387b10fda488c99082c6813f17241a180b50e7a027c0dc82db14460fcc13c9196813f0d0c14d819f013e05f423a80e107e61362014c27b001a195c20a820f03de16ec1838029059d048e0e08287051a07bc169861b001a0b8412e8323041e09f413b87c50f821ec47e88779082a048c0e382bd01ea0bcc754939d0346081c15d83a90b96116c0ef8416838f11b42059376838310540e0800d0c3e0b840f7828d01ea071c3da87db0fda1eac006820f02de0cfc14481fd1b5a0b1a0e3c0f505de0034107816f038e4b5c724824504f6072417281a2839303640f781c90f6652e43fc820b058d07260b3800d041e1bc439941c784ee003415e834d06e205bc3a187410e4a3ddc25c82fb03fa17c433b8dad05250706006812a831b0b841078277031a068a0c1ce031d26060c72841338b7a2da2097c28108264ffc09941098e920dca07bc0f7021204bc15481d883530484539841482f3187c05c825709ca0abc1468ea90e02088c14f412b8a6611dc110829c81ab0a547ec40a1a9de1352042c09b001a1734042409b801a534a048c091030d02160bb8079068a018404285112701021603c834500c2021428884d4810b01e4042800d068a184c239833d291240141fc4085868a003427b84d52702184c1f4843f08860ce40f780bd2912) (ReplayFast.packedGroup 6 0x17443e80ec80bb001c082802f013635f402e85a10b4601dc1169369072a000ca428ebd0542077414840398002001c04d8d7d0c6e017473d820902be3d2c26384c503a64f4c6d094e70912065c78b8e931c06042c01c80b31e72021c2d085a300ee08b41ca800303f25214150829102e2077475e4087800e000404d8d7d1cf6057c7a584c71b42021c78b40b3800e000404d8d7d1cf6057c7a584c71b423c5c057c3d1010f021c7a6409b800e0ca404cc001000e41dc88081d327a624e47148c63036203b42d08706812b35cc003408d80020c2473a408b80020c341fa4085800208440d2830d05be321203fc0010422069418682df1d6101e60008ae280e3000456f826d15a5019e18080f88027061c003800100ce2d740388bb10cfa2bf41258bc505ba195c59e8075176e004c01590b5008e2aaa03ac08b000d01c627e804a80cf2bf44b5806713a2061c000812716ba01c41b987430e4a0bfc1018bb680e3000400381130cfa2d740388047178a0b7459e407180023a7a033c0070116044a025c00103a5004e101824b1d510006003831f0026012c12580070002012c7f084a500e2119c03a81550226121c3be86db02c6001c009804b028201e47268155000212840334079800e3f841e8929e80eb001c000807108ce3f84252804b00ea044c243877d0e5a05b4258407582aa001a038c00702aa01c40258bc480e3012c5d880010026050427480678f863952000c0790026019c000812d04e100060038b0f000e019c0c3804b002605047f0807f04ba0d1c94f83d707ba0f447288d311c9a392c038800100ea38c41018bd080eb001c009804b028201d433f902d135e000c11a8e4080ff061c009804b0282019c10884bd1c6101d63e780068027001c0b6808d010a01fc003804b0396044c0098657253e162c033807516f602545db83b5030d0256587800680eb001c94f858b0096072c089834900ce19fc03a8aab02d6476c5db407f800e023432b929f0b16012c0e581130692019c33f807f00ea24ec0b591db12f901fe003858b0096044c03385a3208a01fa046c98716a2072c0258113178a001c033865b0c3e19fc096906503b63f44aca40858096072c089806717622d14174808512f64e245e74085839625e4003806700962ec4089861f0cfe04b483281db1fa216e44594013800e195c0338fe1094a19fc0968013064902062748bec80ff061c32b85f312f901e60258ba680cf019c576800700f22c3c589407980962bf458d8007160a3f8425281550756119c2de86590096044c9324077800e12941eb8f5a80cf001c033807500960794536949d160a001c0aa8b0d0096044c7f084a512562c8a03ac0070cfe056a033c007009605545868947160a2bf44d88129164500fe01f807480972cdc0034029839e2a8a009c5b903b500461018824801f001c2c5800f0cce03b2007c0070b16003c00880290026163c01185490c12193c33481bb07461a6c0e94045825a04640b240298022044c00780c30046001c2c586350c9e19a47d184a500522c145718b2321621fcc03f8ada8053001c2c586350c9e19a47d184a5040600a45f18ba70cae04b42b68535275900a60148b5d025a49f4503807f165500a64128bc521621fcc03f8b3c80472edc5e88b132a6e2ffa009c007180a2d9c5eb84e9216218c45a4863701da19a40b4834d27c9003e00780110225003e0078bb10023001c2c58637098a194a007c007179a162c5fa8657161a50d4412927d0b7214dc0fe823303fe2d145f48003156e18dc1268c3b066205cc53b8c3e801b12745eb400b831e074a003c00b000e0034011800f02ea04aa007c00704ee05bc00882e100260d3c011846d001e059c0d48494801f008c007800d00161724907935d0a1650c2009c0d50015004600580070246055c0b780d9082a187c32b87db0e5e1ed43f68023069e55b40b38010801f003c003800d00460544005400f800e003c005c00b002600a420a80b9041e02cc0bc40298026008c0038415017205bc32b91fd02420632009c0230026063c8fe40138016008c236935d09b2027c1fb911109210046008827a801f048c14e400d82de008c0068007082a09ec13b834f001d0036006808502ad0046318844d0e4d003e318889f0e4e139c2ad935c801b003406a802305c2105414380e0801b0254003c02308da001c9438022800f001c31c800f001a0ab2007c187001e00442e385c905960a8c2dc84150c3e198c39681572a9a02e2008c00f0b72002c20a82cb0021003e011846d001d004601480c6801f001c0058415001e008c009808d08b24d7402283f700210116a0f81ef0046001c08a85e10c720fe48fe80210a5a038c05d819503160b9c1a4858b008a43e414c404585a601dc47f402d80fa0892009c007022a004c00786390046475403e8f67089207bc0e185e10cf600a618d81868027002c00782ab004647f4090812f000e11b408a810d082a0b4c151863903de0044127852d078a038c1a490f905ce0294004858b1b3603da008d1fd08da18e407f8146801f4a64003400b8036008a003c00b0102001c10e85c9058e0a4c008957d004607bc290801b01b20a341db81e10b160f442af800f0f3d004601189170089003e20a861f004611bc28a87b48017020400380231612006c2e4834723fa1cf400588570052)) (q (ReplayFast.packedGroup 6 0x4064a418183062503460c388a925d2031c37e40cb819603440c5819f149d0346068810d017219a433380bb018e0072068c10d01a202ea065c10d017202ec333866901960346067926281970a6414b80cf24bd02b682185f30a3a2c62045c1e100ba301404a80c70b16032c0c38b2317fe2fd45f18203094e2f1400d808b0f1a02b405540cb812a014205fc00301960342045c187006e05c47c6805d175a02fc04580ef000607841e683db01a23014065c0cb0aba4b7a05fc0c703c1022e10881a5011502b628080508087031c54c858b0006017421780ad00860e642ae83bd0eae1d8c1f8935707d619642d483ff1c6a017a056c0c707aa0922014cb95173a17445c9401f80ba498c077822d24b2007c0568117080200a201fc94f0aba3d541de83db0ebe360479986a9046a00fa016c05d024e02fc0728fa703be00b47a440e58bba3d5a05fc05100ba010c09381bd030e02fc0f2800303ce03bc072801683cf01f41608f2883cb15745eb8bed095e25fa05fc05d030e0d34072801701aa301405f834f169204349b840e58aaa157400180bf01ca07167aa80c7042206a44f58ec0817f01740e480ee80cb02fc03284fa837b3c5422c8f1a824f010c0288499024e3c540de8037086e2eba093c05d0086014424c8bd7039e049c01b81bd89fe2f32093c05d1f1a2eb40778003038a15741ed80d1030d03be9319259021a273405c40438086068c01b404380a2010c27f81268087061c78980ef17ea2f3405788e70592049c21384ef00861142093cf3d01cb04f4887407f8932073a028c05100bb033c093405180ba3d3c7d3807d03be03947a9818700a23c1c03f84591e8a16b4605407f80ba3d3c7d3807d01ca077c7a9807f030e01447838cdd08b23d1416a893f0b5a07940868f51017206f43338417172906f61da80c700bd014678c9263000655746d8894f00a207ac7a880c7042902062e880d880ff3e9c03e887722fa164c032c1bd02f9017602e8bd70102301202ec5dd09ce3d4c0f38f3b00ca017479385d1061e39f42508bda80bb07947a880c700ba199c03f405d80ba01fe08680b880bb19a4931807f00ba497c00e41e783ca3d442738917021a02e4333866903d20f240f380c700661bf4aad805d1e4e01fa0f4cf311e8a10e401b841707fa2e2c5c184e91739079e79889171e8a0f2406383cd07aa1bf401b8d7f20f6084a0f2c58b03c3043405d41df80fa482a0eec31906260bbc0b640398c3a187c01c41dba0e6079a0ecc01313b9075e25481ab860206aa007c2b529ce08b2000c001001d04ce00082d681db000409940178002005a003c0ed000d03ee07d800683ab0c2c0034137826e001a0e9c28b000d0136026800683a3000448841cf8002389a047c001011d072e0009116839300049e941c7800217620e0c457000d06ee000830c8373000415941b780020c220d9c0011f3d06a60008b6a834f000478141a38002541a0d0c0010ed1067e0008dee832b0004558418d8002398a0c5c00120f106160008c62830700044eb417d8e0e001a0bdc00114e105e600086e482e7000480441718002430a0b7c0011d1505b6000953282d7217c00341658002114a0b1c00114f1058600088aa82bf000447a415780023bf20aac0011c51054e000893882a3225400340978002025a0a5d535000d051e00094da82870004828413d80024b0a097c00122e104ae00090d6824f3e8c0034125898e001a091c64d000d04763238006823719f400341158c8a001a086c637000d042e31a8006820f1314003410580022d6a07fc00116b903f60008ade81ef00045ac40f58002270a079c00106d503a60008b6481cb000417140e380022552070c00112b1036e000895681b300045b440d580022d9a067c5a1000d032600082de818f168c00340bd8c96001a05dc653000d02e63288006816b000454840b3800224d2057c00116c502860008b6e81371924003408d80023682035c00100d502262dd8bbc810f001c2c5889480e7004c4f04057800241b202ac00116c1002e000800a807700048c24039802626a201bc007007200dc75e803b0b46028201dcf4d030e000401b8ebd047a08fc1198f171afa362c0014037800e000401b95250b423e8c7a6818700760f4c6be82411b423c5a01dc0070b423df400385a101861bf49b481871e9a18d402b80890006161411c860f02a635f201bc05725a6001c01d8f4d0b4639ec00386370dfa4da40fe805702ce022401c894713b2184c1778d4102a605c44a9803700aa35f472887bd1c06039408381a7202601ca01dc00700ae00e42c5863701da061c01d92d30aee199c1d180b52ace014a02ec0010285015e0038039128e061c02e803b04ba0d0c04385a3011a080c75e81ed042a014401b805500ae35f470181830fb9023601c897c810f021c0468f4d00ba061c1a18fbb24c6000c11b82331e2e4d7c75e408d9e9a00e40c38611011a397c2bb408780ba0bbc00386350b4254947498039011a017419192d51f76021c3078447061e39ec08581a12156415a043c4d509b2110405f405d800201dc781805d1e4901de194800680bb00e44a98987069e000401c89588077023401cc007000200e40d7809b1afa4b4c84e81591ca205847a584c703a64f4c6d08f17007602bc79c403b800e000404d8d7d1ca205847a584c70076) (q (ReplayFast.packedGroup 6 0x7c083800d001616e402c804b0006044c5368043005a010c10880a3005e058403c80c1006500bea59802f0376043c0188186805b03fc02b94b28017000411483010606007c02c800d0096000c252800b1b2200b40e3813b000229b408981210b720f8c0d584650076010e32b808480771ed43438743008500b62dc81390047044c5368b4d03b64a5c273952a801b000400f809b00b2012c006834b05de008c005907700c24b5c19e808d060609fc254402380b2012c00682ef02ee051a006c01f020e0164025931700b2007c00184a5001a00665e280ff176229b40898053030e008c59e82032afd003600f8059000612945368113001a00ec32b8053005a2d148448018805b061c011802d0b060eac10185f92119014e58685ef12562c1201dc187130e2c8c096818917fd003601d8187171a2bc45c28963001a041201dc8110cae1f6c7bb8071064a04b44ae813f12b5006606b809101b5000e02c801f0a4e000c0d18107022604f402992990a9a397c2dc866f03fa3fe44b491ad29962d34019803b07f2208c84d90bb0322006402d80ff0b2e03f202dc05b0c3a165c08794b280b7015c5bf8b2f0f4e2dc202cc10b02a1014e085803f82a2012a01dc0f11619007e01d810b0246046c334866702e6012c0e4803f003e05bc0ba80a7262e148c0ce81ad1a75007e08581230236012c00f81a307cd00fe01d810b024619a433381730236012c249813d0392006c49981a300a63e0441385e300d100ee01f803a80af03fc028c0b11555010e07f8aab01620dca01dc10b0246046c025801f07ca042c091811b027a443c025801f01a606040e480c90226199c1f3929902020844881803b1aea010c4a38187031a397449488831d6239a47598e8d093648b2021c10b0246199c94c8a6d0236007c1f3844b0226010c3098d9103b652745a69237009f15cc25a8ba68087000410880c903ad00fe0868123023604f4887849700164d7201ccd331c8a08d471c4031800206cc0588039156e03ec0184039a1620652018c2e9069e008434c402f81622a22013cbfb0352138c5898bff05ba2d1c01390bd029e2522013c11b0b72044200ec06b0026050462e801d004e251c08d826b06e6254c3a18047208a4822013c01d0282004c01c816518ba138c1b987490cc6046c2dc811106e605b43a18e430eee4a0c0ab401d8282004c2718007042238bc49483730e861ddc94180a91415001e000814103660974125800700960324058818701f608440108e2e800f001c0704009816e0152003c187049601e40ff82ff0e561dec07f8055253603d2001c0c729f1000603b804b003a002404c802f021a030c067800700d219a4069816900064b4c18b883f078a35040b380070cd2199c04681b9001601640fe88a51e5e0914000894727a2254a000c0011cad000e01780cf000e19a400181af0305000e001800900ae078c26a401d803a00240179061217208ac013401d8012043400e806f062642e402d401d805e02642b4801c8013026401780cf000e19a401881b1030600fca208009003b15ec1f14009805e033c00386690362060c01f944104520d9c01880d30cce030c04c813d011a23b400e808f001209641ad82148013001c3348217001200046c18f1d1c0a3d647618e9b054a08ec37b401d8cd2199c00e94ca807f03cc095822b0c1a50fa018c1a700060da40a1402f821a072401781dd009608b493182f1062e0c440d3402f821a000c0e4813d02c6055484d81af005e00c402d817907920f8c2a28187045a4ba201bc00d030d008e011897c8067251c5f88570805b41142e08022803f440483b8184800300040c3400da5ba2094022877d04760422004c211125206dc7534003812a007c004800300a2078406383cd07b608440c3800d00423ae424e84991a7a24b476040218dfe174a00fc0030191005e00b818680130174004400d8006084406480a9039e3a9a004c095001204f448b801f073a0f22004c003021a02ec063858b012a032401b8009001a007c0e28f1a803f025403e8064801b000c1088051019213fc5068eb900fe3a9a004c0950006032400483e907e600b2004c10d0176031c2ee80dd019a037c00481d103ea05f2004c0950006043405d80c7293a02e43348667019200dca4581d3069a105c0168009003e010a004c0030422022c32b8ce302663b12001c00301ba043405d80c700ba032c00481d105de07d418c4009821a02e4001819f01be02ec06386690cce032c9b8934903860022001c0030316032c0068021025e0adc013c31302960562001c10d0176003401083cd0196000c0138f13040235ea013c0cb00060254028805d021a02ec0068021079a009c068803309322f5c05f818680673cf47ab8d811e663c6c1ca8d5701d600fa006c02701a2043405d83db001a00da013c05d02be00ca006c10d01760f5402e809500a2032c00181170746210c0a48027174a013c97a8f3d001a39fa027c3d5018e13fc5868bb1168a039424080e701de422402787f10289039679580e51e6d045e04a815481df395472c8e4d01cb12642ae8bd681a3025406589c08067043405d80c700ba02e43348667019644e42f393490011008601083e100ba032c06883c88043043405d80c700ba02e43348667019602540c583e1122e0f2409a84170066008437e82ef1d02) (ReplayFast.packedGroup 6 0xee01d800d0c5e002c014812d030e080c4a9804127f21ca4a3480b28077006401b815b001a18bc0058029025a061c101858f0076254c02093f90e52038c3cc868e807700dc006800b005204b40c382030b1e0bbc01d81370b7200f67828402807700c40898657112250744af40198032002201bc00b005204c40968922805b170405540298016061c01482030a5e00dc2c782030b0e147432e825505fe0ea41d687230e561dec4c387ed0f3e18bc00686750abe00ec0168467242900ee30f82eb08d21a52014c00b030e00dc2c782030b0e147430f8029095600ec04185410cba0ea41d6847905fe1c8c5f1862f04d200b201dc00b0a36061a01bc20302b900a62c782030b0e1474014854107520eb495482ff0e561dec9b7848708d22f8c016c7ed0f3e003433a855f0ac210c4031821b03f60eea014c79b0f3a1dec39694368017061c005802b1625002e59180090032002c0e08009001601e4014810f019214cc10880211d62195c016853b0b1602b423e8eaa80532c8c0148003164600dc56d8079163218bc955403780622bf432b80090032162c0018b191122011c576402d80622bf2015c0c7001100560058009807a00c40158009128e261c00a893b030e06dc00381ff1b5e532c4a9401580620054004898712f225ac4c0802d02ea3ec409f8972805b00c4004897912d6261c1258e8512e500ae00480e0802b00c40048947130e25ac4be8423002a25849b184e100f50056004897d0846061c00a81b70342000c2bb4015806200244be8947002a261c211865701c2172c20d8953026e044c01581211b0e3aa2015c5cb014e0d2c0ce81c9027a02746ba4015821a00fa004c10d02a200c401b865700560024096861f022600545da802c802b00c4004824b005604b407f8113006e195c1a5803b176e17240ba8015167a36cc049403b8062061c089865701fe187c101957f167a0bbc01d8f05217900ee0188088806f00c401b802b80620434591802b069a00241258079069e2b6c1a2803a805700c401e8113161a2c8c57e84b50fe62c12014c00d00062c62004c00900522b6c5918079021a054458690b1160900a6018810d00122bf4591802902a22c349098b04805300a41a1810d069a047c0148343005500ee08f802b800600ba014c009005600a40c3402b806200ec06481870056391c08180211d6900ae0c3803b0012010c018811314f62c8c03c8b130cae00aa021c10d010d00ee018800900ea2c345918afd1d0a2c12004c03d0062012407f804d030e00ec0748203001100ee018804901fe013425a81130076014c02180ed01ee05d407a812900a9014e018804901fe013425a811302f600ea026c0af009300c401e811300a60134021865700920bb402b80591559012601e8053009a010c0248bcd006216e408984ab0c620ae493e811903fa2d143f6834300b64c84866405b821a0bf416a93ee80b300c408980c105da07f49718b9e80af061c0ff80c0808b138c02240538062013401e8bb0809f00c40038004809b010c026803109fa044c02184b5023254dc3a18371069a055c1778d930095013601882dd09fa044c027804d0e4a0bec1738ba7167a01cc78287f2809b00c427e81130f16140c2748ba6808700c401bcbc5014200dc01ec10d02a100de5f18031022612ac01b8bf480770c942fa85f724fd00d60398031820e483a014c9ed00f1006e00989b8801b006c00685d10aa62c6c01480c7030e036402f82030f522b1cabf8031169500a601a85d10036061c1a680190b16154c32b80d91696031c02f814d158e00ec5de8891008e00a201dc01b0016483a01ac5d10036061c1a68b1b05d203644c089990ff62b1c4fd836f172a00d406384ce806b17046fd403186860bf200dc5d1003600c458d401b8036154c82a4031806201d42a9903d0102006c089855305aa12d401981190ce648ba019c4b5007a34d2018c01b030e02042e8855300be2ef4086893f02a22604101812d05aa161c25a87430f1634d433983708037061c2e885530cae07540b5801b127e017c16a8b950b1e0ed2000c04d000100be133800080470c0c000401f8602000200cc11d0001003608a8000801702f4000400580262672001c0cf003e041c000800d000629b400f80050a26044c04d81cb001606fc5a681c90896129404683cb0a0e1be43c592a3078d0036000801f000a144c089809b0396002c0df81c900060f2c37c808d2546076a005c01f000a144c0d1400580160f8c005800d0dc214b4307801f00b2001402581931b1a027a006c001003e01640e4813d001a00140058023014a000c021804b068a12940bf846d022629b40188d8d294200643e08fd1005e058403c80c1008100c600583e28047042c979400b80b2012c0028345034e07240068003027a042c0058023063a178c3064023800208440e4925702aa12a2005c0010016016400f804b000a1b9c069800d03360d140018211094a08a40d5846d293a0f4c0118ad880170004085806700610016000801f0136018400080590096002c085800500620c0407c83e2806314b408583c50b09001602c804b00160014000800d0006084402c81c924ae012c254800ba20241dc0a981ad0339001600680590096532c11485b9003e016402580d3001a000c2528031006a008c114805901a600c400580048063)))) (q (q (ReplayFast.packedGroup 4 0x345ff40138032056a006c811001a34ac0188bb6801b2fec30f80910f6a08c45fc8b470fda11fa003c181009600c400d800b030200ac00981310c3e009c00e400580620034003802b00620034002800b0036267c09880b503520074025400d803600340158bfe801b061c0158025001a006c00581a9005204b40104029803625f2010c00b0042408a012c02b003603a2006c187001600340188ba10015003601880ff001a18bc9fc8051044e0d347858b3c803700c40058533005203fc01686570c5e003401a81870b1e080c9fc801b152e00dc2f9846b05ce013c01d8b7a803700c401480ff005a0034005862f030e080c9fc858f006a154c01280130036271c0868343005e17040628402804b00c40148035216a00c401480ff005a0034005862f030e080c9fc858f006a195c04185f30f2611ac7bb87ab05ce00f45bc8025165d00f6018908300771704006803c806b061c00c80290076056c01a403b803200c401480ff005a0034005862f04064fe401b81cd009d00de01880ff0f522a0a016c02900622f12014c0190016061c014812d006e249c01d893d005a056c4b1402d8016061c101858f09c200b201dc0190406163c2e1936b1bf61e744a9872d039a0be42388962806f00640058029025a061c2c78657006e00ec0e6889112c1) (ReplayFast.packedGroup 3 0xe411d92591c6500360028031005200ec5eb800d004200ac5f3800d0052002c0088a52804313a4019800a801b00dc0148025004200b485887f30b1a003201dc00512fd00c60028c04802b005400cc005094a00644bf84a50032004c2558bd6802b005401581870032002c00280310406004c6aa897f005e467a018c02b00322fda007c031001d00de0188572806b00c4a73402f8062148a00cc019038100b60188bb0805300c4089402780625022012c03101fd008601881d8803b00c40a0401b80320182009c031177500360188b38800f000c06a80058036001401580e8800b00ac003800b000a006c4f9834b0026)) (q (ReplayFast.packedGroup 2 0x1c0058187024a001416e8001004e00bc01a909d0332065c00d800f036a498c00f83371b523774542400f831e003c8ae80972622027a000c03105ba001400a80c922ba0d2c0008b48802b00340c38125000a391401c801724c6007c0118e4916910046005812d095600340c38125002a007403581651c8a) (q (ReplayFast.packedGroup 1 0x4005800912fe162c0c38bf70026090c0968045158a06244fc87f117250036036800180060014009897f000a2f5c255800b025a0044015800d0062) (ReplayFast.packedGroup 0 0x70006001400c802b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32971 : (runProg 6 (evenMask 217) (s32971,get4 s32971 0) p32971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h100 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3983 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R Z5054 u56 56) u120 120),Z877,Z877⟩,⟨Z1928,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z6995 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,Z5222,Z1112,Z1112⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨(R u126 Z3306 126),(R Z7255 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4706 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1369 91),(R (R Z5381 u90 90) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2465,Z6638,Z2465,Z2465⟩,⟨Z3506,(R Z7633 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z652,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z652,Z652⟩,⟨(R u80 Z1642 80),(R (R Z5721 u107 107) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2661,(R Z6845 u28 28),Z2661,Z2661⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4044 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u27 27),(R (R Z5086 u84 84) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7039,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,Z4394,Z290,Z290⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z6410 u28 28),Z2207,Z2207⟩,⟨Z3352,(R Z7502 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z440,(R (R Z4747 u76 76) u117 117),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6723 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z7715,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4934 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5755 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2700 100),Z6890,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4134 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R (R Z5154 u56 56) u84 84) u120 120),Z989,Z989⟩,⟨(R u71 Z2018 71),Z6034,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7118 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4459 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2279 100),(R Z6494 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3412,(R Z7528 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R Z5552 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2584,Z6765,Z2584,Z2584⟩,⟨Z3614,(R Z7753 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z787 80),Z4981,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1790 u36 36),(R (R Z5785 u117 117) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 Z2789 62),Z6918,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4215,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u100 Z2074 100),(R Z6138 u98 98),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 Z3191 62),Z7158,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5346 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2365 62),(R Z6562 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,Z7586,Z3445,Z3445⟩⟩,⟨⟨Z561,(R (R (R Z4856 u56 56) u76 76) u120 120),Z561,Z561⟩,⟨Z1582,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1582,Z1582⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,⟨Z3661,Z7824,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5018 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 (R Z1866 u98 98) 100),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u100 (R Z1866 u98 98) 100),(R u100 (R Z1866 u98 98) 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6958,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,(R Z5063 u84 84),Z887,Z887⟩,⟨Z1937,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z7010 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R (R Z5232 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2160,Z6366,Z2160,Z2160⟩,⟨Z3319,Z7278,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4721 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1376 91),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2485,Z6666,Z2485,Z2485⟩,⟨Z3521,(R Z7650 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4904 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),(R Z5734 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2665,(R Z6858 u98 98),Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4060 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R (R Z5111 u84 84) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1987 7),Z5994,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z7050,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,Z4404,Z294,Z294⟩,⟨(R u7 Z1143 7),Z5271,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6430,Z2245,Z2245⟩,⟨Z3359,Z7513,Z3359,Z3359⟩⟩,⟨⟨Z453,(R (R Z4751 u76 76) u84 84),Z453,Z453⟩,⟨(R Z1469 u30 30),(R Z5512 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2541 121),Z6734,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z7738 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z4942 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R Z5759 u107 107),Z1720,Z1720⟩,⟨Z2731,Z6894,Z2731,Z2731⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4170 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5159 u84 84) u107 107),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3116,(R Z7128 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z320 71),(R Z4554 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,(R Z5308 u117 117),Z1187,Z1187⟩,⟨(R (R Z2291 u76 76) u107 107),Z6514,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3420,Z7551,Z3420,Z3420⟩⟩,⟨⟨Z493,(R (R Z4797 u76 76) u90 90),Z493,Z493⟩,⟨(R u126 Z1542 126),(R (R Z5578 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2607 u98 98),Z6794,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3619,(R Z7758 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z799 80),(R Z5003 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1817 u107 107),(R Z5796 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2816 126),Z6923,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1092,Z1092⟩,⟨(R u57 Z2093 57),Z6162,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3203 126),Z7204,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4662 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2407,Z6574,Z2407,Z2407⟩,⟨Z3452,(R Z7591 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z620,(R (R Z4864 u76 76) u117 117),Z620,Z620⟩,⟨(R u91 Z1591 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,Z6815,Z2646,Z2646⟩,⟨Z3668,Z7842,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),(R Z5027 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5840 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2935 57),(R Z6972 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4016 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,Z5875,Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z7021,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,(R Z4306 u90 90),Z267,Z267⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨(R (R Z2183 u98 98) u110 110),Z6382,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3324,(R Z7343 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1386 91),(R (R Z5402 u90 90) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u80 Z2490 80),Z6690,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3528,(R (R Z7689 u28 28) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z680 80),(R Z4914 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1654,(R (R Z5740 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2675,Z6878,Z2675,Z2675⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R (R Z5124 u56 56) u84 84) u120 120),Z973,Z973⟩,⟨(R u7 Z1995 7),Z6010,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z7085 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4412 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,Z6446,Z2252,Z2252⟩,⟨Z3378,Z7518,Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R Z4766 u76 76) u84 84),Z459,Z459⟩,⟨Z1475,Z5535,Z1475,Z1475⟩,⟨(R Z2556 u117 117),(R Z6738 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,(R (R Z7744 u28 28) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1735 u36 36),(R (R Z5771 u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2741,Z6898,Z2741,Z2741⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R Z5172 u84 84),Z1051,Z1051⟩,⟨(R (R Z2055 u36 36) u56 56),Z6094,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3120,(R Z7132 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4578 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R Z5312 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 Z2339 109),Z6530,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3427,Z7566,Z3427,Z3427⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4822 u76 76) u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1563,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1563,Z1563⟩,⟨(R Z2612 u98 98),Z6799,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3635,(R Z7764 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5009 u56 56) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1852 100),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2836,Z6929,Z2836,Z2836⟩,Z3862⟩⟩,⟨⟨⟨Z162,(R Z4258 u90 90),Z162,Z162⟩,⟨(R Z1100 u30 30),(R Z5197 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6194 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7217 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4683 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5372 u90 90) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2423 u45 45),(R Z6602 u98 98),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3458,(R Z7595 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4870 u76 76) u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5708 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z6829 u28 28),Z2651,Z2651⟩,Z3691⟩,⟨⟨(R u65 Z849 65),(R Z5041 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u45 45),(R Z5848 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2941 57),Z6979,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5958,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7025,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z271,Z4380,Z271,Z271⟩,⟨Z1127,Z5262,Z1127,Z1127⟩,⟨Z2194,Z6397,Z2194,Z2194⟩,⟨Z3333,Z7496,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4734 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2501 u110 110),Z6709,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3545,(R Z7693 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z690 80),(R Z4921 u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1672 1),(R (R Z5749 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2690 u36 36),Z6885,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4111 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5146 u84 84),Z980,Z980⟩,⟨(R u71 Z2010 71),Z6026,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7103,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4431,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,Z6470,Z2261,Z2261⟩,⟨Z3385,(R Z7524 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z473,(R Z4777 u76 76),Z473,Z473⟩,⟨(R Z1496 u125 125),Z5546,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2576,Z6751,Z2576,Z2576⟩,⟨Z3606,(R Z7749 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z746 71),Z4969,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,Z5777,Z1779,Z1779⟩,⟨Z2772,(R Z6909 u98 98),Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4186 u84 84) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1074 u117 117),(R (R Z5177 u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u100 Z2061 100),Z6118,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4587 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R (R Z5336 u90 90) u117 117),Z1210,Z1210⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6550 u28 28),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3434,(R Z7578 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4835 u56 56) u76 76) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1578 u27 27),(R (R Z5605 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2623,Z6804,Z2623,Z2623⟩,⟨Z3645,(R Z7768 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5014,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1862 100),(R (R Z5810 u107 107) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2849 u56 56),(R Z6949 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4274 u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1105,(R (R Z5204 u90 90) u117 117),Z1105,Z1105⟩,⟨Z2138,Z6218,Z2138,Z2138⟩,⟨(R Z3234 u64 64),Z7245,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4699 u56 56) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u109 Z2431 109),(R Z6618 u98 98),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩,⟨⟨Z637,(R (R (R Z4886 u56 56) u76 76) u120 120),Z637,Z637⟩,⟨Z1637,(R Z5713 u117 117),Z1637,Z1637⟩,⟨Z2657,Z6838,Z2657,Z2657⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R (R Z5048 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6988,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3986 u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R (R Z5055 u56 56) u120 120) u127 127),Z879,Z879⟩,⟨Z1929,(R (R Z5866 u56 56) u120 120),Z1929,Z1929⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,Z5225,Z1113,Z1113⟩,⟨Z2154,Z6358,Z2154,Z2154⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7266 u98 98),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4708 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1372 91),(R (R Z5384 u90 90) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6642,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3509,Z7639,Z3509,Z3509⟩⟩,⟨⟨Z657,(R (R (R Z4900 u76 76) u117 117) u127 127),Z657,Z657⟩,⟨Z1643,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1643,Z1643⟩,⟨Z2662,(R Z6846 u28 28),Z2662,Z2662⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4046 u76 76) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1981 7),Z5982,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7040,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z291,Z4399,Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5267 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z6414,Z2210,Z2210⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨Z446,(R (R (R Z4748 u56 56) u76 76) u120 120),Z446,Z446⟩,⟨Z1447,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1447,Z1447⟩,⟨(R u57 Z2521 57),Z6724,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,Z7732,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5756 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2706 100),(R Z6891 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4136 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z996 u28 28),(R Z5155 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7119,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4515,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5302 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z6498,Z2280,Z2280⟩,⟨Z3413,(R Z7529 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2585,Z6766,Z2585,Z2585⟩,⟨Z3615,(R Z7754 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4988 u56 56) u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1791,(R (R Z5786 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u62 Z2790 62),Z6919,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4232,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5186 u84 84) u127 127),Z1082,Z1082⟩,⟨(R Z2080 u120 120),Z6142,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7167,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4618 u107 107) u127 127),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),(R Z6565 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4858 u76 76) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u91 Z1584 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z6811,Z2642,Z2642⟩,⟨Z3663,Z7827,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4010 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R Z5064 u84 84) u107 107),Z897,Z897⟩,⟨Z1940,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1940,Z1940⟩,⟨(R u121 Z2956 121),(R Z7015 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5233,Z1118,Z1118⟩,⟨Z2161,(R Z6370 u98 98),Z2161,Z2161⟩,⟨Z3320,Z7287,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4722 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1378 91),(R Z5397 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2486,Z6674,Z2486,Z2486⟩,⟨Z3522,Z7672,Z3522,Z3522⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4905 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R (R Z5735 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2666,Z6866,Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1990 7),(R Z5998 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7058 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R Z4408 u117 117),Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,Z6434,Z2246,Z2246⟩,⟨Z3372,(R Z7514 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z454,(R (R (R Z4752 u76 76) u84 84) u90 90),Z454,Z454⟩,⟨(R Z1470 u30 30),(R (R Z5518 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2542 121),Z6735,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R (R Z7741 u28 28) u98 98),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R Z4945 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R Z5760 u107 107) u127 127),Z1729,Z1729⟩,⟨Z2732,Z6895,Z2732,Z2732⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4172 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1044,Z1044⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨Z3117,(R (R Z7129 u28 28) u98 98),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R (R Z5309 u117 117) u127 127),Z1193,Z1193⟩,⟨(R u109 Z2332 109),Z6518,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3422,Z7560,Z3422,Z3422⟩⟩,⟨⟨Z500,(R Z4816 u76 76),Z500,Z500⟩,⟨(R u126 Z1546 126),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2608,Z6795,Z2608,Z2608⟩,⟨Z3620,(R Z7759 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z800 80),Z5005,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1849 100),(R Z5797 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z2818 126),(R Z6924 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4244 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1095,Z1095⟩,⟨(R u57 Z2099 57),Z6178,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3204 126),(R Z7205 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4663 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2408,Z6582,Z2408,Z2408⟩,⟨Z3454,(R Z7592 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1603 u127 127),(R (R Z5649 u117 117) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2647,Z6816,Z2647,Z2647⟩,⟨Z3670,Z7848,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5028 u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u45 45),Z5841,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2938 57),Z6975,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4027 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z5071 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1960,Z5899,Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z7022,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R Z4308 u90 90),Z268,Z268⟩,⟨Z1124,(R Z5243 u117 117),Z1124,Z1124⟩,⟨(R Z2186 u98 98),Z6386,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3326,(R Z7357 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u80 Z2498 80),Z6694,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3530,(R Z7690 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u80 Z681 80),(R Z4915 u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1659,(R (R Z5744 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2681,Z6882,Z2681,Z2681⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R Z5138 u84 84),Z974,Z974⟩,⟨(R u7 Z1996 7),Z6014,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7091,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4414,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5283 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z6450,Z2254,Z2254⟩,⟨Z3380,Z7519,Z3380,Z3380⟩⟩,⟨⟨Z460,(R (R Z4768 u76 76) u90 90),Z460,Z460⟩,⟨Z1484,(R (R Z5539 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2560,Z6744,Z2560,Z2560⟩,⟨Z3593,(R (R Z7745 u28 28) u98 98),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4950 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1736 u36 36),Z5772,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2743,Z6899,Z2743,Z2743⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R Z5173 u84 84),Z1054,Z1054⟩,⟨(R (R Z2056 u36 36) u56 56),Z6098,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3121,(R Z7133 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4579 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R Z5329 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z6538 u28 28) u98 98),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3428,(R Z7568 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1569,(R Z5586 u127 127),Z1569,Z1569⟩,⟨Z2613,Z6801,Z2613,Z2613⟩,⟨Z3641,(R Z7765 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5010,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1853 100),(R Z5805 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2842,Z6930,Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4259 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1101 u30 30),(R Z5198 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6202 u98 98),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3231,Z7224,Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4688,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5373 u90 90) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2425 u45 45),(R Z6606 u98 98),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3491,(R Z7596 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z631,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z631,Z631⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5710,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6832,Z2652,Z2652⟩,Z3694⟩,⟨⟨(R u65 Z851 65),(R (R Z5044 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u109 Z1899 109),(R (R Z5850 u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2942 57),Z6980,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R (R (R Z5079 u84 84) u90 90) u107 107),Z921,Z921⟩,⟨(R Z1974 u110 110),Z5962,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7026,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z287,Z4382,Z287,Z287⟩,⟨Z1128,Z5263,Z1128,Z1128⟩,⟨Z2196,Z6398,Z2196,Z2196⟩,⟨Z3337,Z7497,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R Z4737 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2507,Z6710,Z2507,Z2507⟩,⟨Z3546,(R Z7694 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z692 80),Z4923,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1698 65),(R (R Z5750 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6887,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z5148 u84 84) u107 107),Z982,Z982⟩,⟨(R u71 Z2012 71),Z6029,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7104,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z310 7),Z4448,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5297 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u36 36),Z6482,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3386,(R Z7525 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z484,(R (R (R Z4781 u56 56) u76 76) u120 120),Z484,Z484⟩,⟨(R Z1497 u125 125),(R Z5547 u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2579,Z6753,Z2579,Z2579⟩,⟨Z3610,(R Z7750 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),Z4972,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u36 36),(R (R Z5780 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2777 62),Z6911,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩,⟨⟨⟨Z88,(R (R Z4188 u84 84) u127 127),Z88,Z88⟩,⟨(R Z1075 u117 117),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u100 Z2067 100),Z6126,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7146 u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4594 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨(R u62 Z2360 62),(R Z6554 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,Z7581,Z3439,Z3439⟩⟩,⟨⟨Z548,(R (R Z4850 u76 76) u107 107),Z548,Z548⟩,⟨(R Z1579 u27 27),(R Z5607 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2625,Z6805,Z2625,Z2625⟩,⟨Z3647,(R Z7808 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z811,Z5015,Z811,Z811⟩,⟨(R u100 Z1863 100),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2850 u56 56),Z6953,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4276 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1106,Z1106⟩,⟨Z2143,Z6226,Z2143,Z2143⟩,⟨(R Z3235 u64 64),(R Z7252 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4700 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5378 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6622 u98 98),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,Z7617,Z3501,Z3501⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4888 u76 76) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u80 Z1638 80),(R (R Z5714 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,Z3713⟩,⟨⟨Z859,(R (R (R Z5051 u56 56) u117 117) u120 120),Z859,Z859⟩,⟨Z1924,(R (R Z5859 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6990,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3988 u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z5059 u84 84),Z882,Z882⟩,⟨Z1931,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6999 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z2157,Z6359,Z2157,Z2157⟩,⟨Z3317,(R Z7267 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R (R Z4711 u56 56) u117 117) u120 120),Z387,Z387⟩,⟨(R u91 Z1373 91),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6646,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3517,Z7641,Z3517,Z3517⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R (R Z5724 u107 107) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2663,(R Z6847 u28 28),Z2663,Z2663⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),(R Z5105 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1984 7),Z5986,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7041,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,Z4400,Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z6418 u98 98),Z2242,Z2242⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩,⟨⟨Z450,(R Z4749 u76 76),Z450,Z450⟩,⟨Z1461,Z5510,Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z6725,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R Z7736 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R Z4936 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u98 98),(R (R Z5757 u107 107) u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6892,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4140 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5156 u84 84) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6050,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,Z7124,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4543 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2282 100),(R Z6502 u98 98),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3415,(R Z7530 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),(R (R Z5569 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2590,Z6768,Z2590,Z2590⟩,⟨Z3616,(R Z7755 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z794 80),(R Z4990 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1794 100),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4236,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1088,Z1088⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z7169,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4619 u107 107) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5363 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R Z6566 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,(R (R Z7589 u28 28) u98 98),Z3447,Z3447⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4859 u76 76) u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u91 Z1585 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2643,Z6813,Z2643,Z2643⟩,⟨Z3665,Z7830,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z825 1),(R Z5020 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 (R Z1868 u98 98) 100),(R (R Z5816 u107 107) u127 127),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6964,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4012 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5066 u84 84),Z909,Z909⟩,⟨Z1942,(R (R Z5871 u117 117) u127 127),Z1942,Z1942⟩,⟨(R u121 Z2957 121),Z7016,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5234 u127 127),Z1119,Z1119⟩,⟨Z2162,Z6374,Z2162,Z2162⟩,⟨Z3321,Z7309,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4723 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u80 Z2487 80),Z6682,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3524,Z7687,Z3524,Z3524⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4910 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1651 80),(R Z5737 u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2668,Z6868,Z2668,Z2668⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4079,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5113 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6002,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7082,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R (R Z4410 u56 56) u120 120),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5278 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z6438,Z2248,Z2248⟩,⟨Z3373,Z7515,Z3373,Z3373⟩⟩,⟨⟨Z456,(R (R Z4758 u76 76) u84 84),Z456,Z456⟩,⟨(R Z1471 u30 30),(R Z5520 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2547 121),Z6736,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R Z7742 u28 28) u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4946 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,⟨Z2735,Z6896,Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4176 u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5163 u84 84) u107 107),Z1046,Z1046⟩,⟨(R Z2052 u36 36),Z6074,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3118,(R Z7130 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z322 71),Z4567,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R (R Z5310 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z2334 109),Z6522,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3424,Z7563,Z3424,Z3424⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4817 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1553,(R (R Z5583 u117 117) u127 127),Z1553,Z1553⟩,⟨(R Z2610 u98 98),(R Z6796 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3632,(R Z7761 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u80 Z804 80),Z5007,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1850 100),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6925,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R Z1097 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6182,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z3206 126),Z7214,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2411,Z6586,Z2411,Z2411⟩,⟨Z3455,(R Z7593 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z625 u45 45),(R Z4866 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1606,(R (R Z5650 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2648,Z6817,Z2648,Z2648⟩,⟨Z3689,Z7852,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R Z5038 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R Z5844 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5072 u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,Z5939,Z1966,Z1966⟩,⟨(R (R u121 Z2964 121) u125 125),Z7023,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4310 u90 90) u127 127),Z269,Z269⟩,⟨Z1125,(R (R Z5244 u56 56) u120 120),Z1125,Z1125⟩,⟨(R (R Z2187 u98 98) u110 110),Z6390,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3327,Z7490,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),(R Z5406 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u80 Z2499 80),Z6698,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3531,(R Z7691 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z683,(R (R (R Z4918 u56 56) u84 84) u120 120),Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2687 u36 36) u56 56),Z6883,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4093,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5141 u84 84),Z976,Z976⟩,⟨(R u7 Z1997 7),Z6018,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7096,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4416,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5292,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,(R Z6462 u98 98),Z2255,Z2255⟩,⟨Z3382,Z7520,Z3382,Z3382⟩⟩,⟨⟨Z462,(R Z4771 u76 76),Z462,Z462⟩,⟨Z1487,(R Z5542 u107 107),Z1487,Z1487⟩,⟨Z2572,Z6745,Z2572,Z2572⟩,⟨Z3594,(R (R Z7746 u28 28) u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4951 u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1738 u36 36),(R Z5773 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2744,Z6900,Z2744,Z2744⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4182 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R u100 Z2057 100),Z6102,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3123,(R Z7134 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z327 71),Z4582,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5330 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6542 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3430,Z7571,Z3430,Z3430⟩⟩,⟨⟨(R Z519 u27 27),(R Z4827 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),Z5598,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2619,Z6802,Z2619,Z2619⟩,⟨Z3642,(R Z7766 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z808 80),(R Z5011 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1854 100),(R (R Z5806 u107 107) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2847 u56 56),Z6931,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4263 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1102 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6206,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3232 u64 64),Z7237,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4690 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5375 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2426,(R Z6610 u98 98),Z2426,Z2426⟩,⟨Z3495,Z7612,Z3495,Z3495⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1634,Z5711,Z1634,Z1634⟩,⟨Z2655,Z6835,Z2655,Z2655⟩,Z3696⟩,⟨⟨(R u65 Z853 65),Z5045,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1902 109),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2943 57),(R Z6982 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R (R Z5081 u84 84) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5966,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7035,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z288,Z4383,Z288,Z288⟩,⟨Z1129,(R Z5264 u117 117),Z1129,Z1129⟩,⟨Z2198,Z6402,Z2198,Z2198⟩,⟨Z3341,Z7499,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4742 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z7695 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z703 u110 110),Z4927,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z6888,Z2694,Z2694⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,(R Z5150 u84 84),Z983,Z983⟩,⟨(R u71 Z2013 71),Z6030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3092 u64 64),(R Z7108 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4452,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5299 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2266 u36 36),Z6486,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3388,(R Z7526 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4783 u76 76) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R (R Z5548 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,(R Z6754 u28 28),Z2581,Z2581⟩,⟨Z3611,(R Z7751 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4976 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u36 36),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2780 62),Z6912,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4199,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5181 u84 84),Z1076,Z1076⟩,⟨(R u100 Z2069 100),Z6127,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 Z3181 62),(R Z7147 u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5338 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2362 62),(R Z6555 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z7583,Z3441,Z3441⟩⟩,⟨⟨Z550,(R Z4852 u76 76),Z550,Z550⟩,⟨(R u91 Z1580 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z6807,Z2632,Z2632⟩,⟨Z3649,(R Z7817 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1864 100),(R (R Z5812 u107 107) u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6955,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3874⟩⟩,⟨⟨⟨Z194,(R (R Z4278 u90 90) u107 107),Z194,Z194⟩,⟨Z1108,(R Z5206 u90 90),Z1108,Z1108⟩,⟨Z2147,Z6286,Z2147,Z2147⟩,⟨(R u126 Z3302 126),(R Z7253 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4702,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,(R Z6626 u98 98),Z2454,Z2454⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u80 Z1640 80),Z5715,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩,Z3715⟩,⟨⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨Z1925,(R (R Z5860 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6991,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3994 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z5060 u84 84),Z884,Z884⟩,⟨Z1935,(R Z5868 u127 127),Z1935,Z1935⟩,⟨(R u121 Z2953 121),Z7003,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z5231 u117 117),Z1115,Z1115⟩,⟨Z2159,(R Z6362 u28 28),Z2159,Z2159⟩,⟨Z3318,Z7275,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R (R Z5388 u90 90) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6650,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3519,(R Z7648 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),Z5732,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2664,(R Z6857 u98 98),Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4058 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),(R Z5108 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1986 7),(R Z5990 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7043 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z293,Z4402,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z452,(R (R Z4750 u76 76) u127 127),Z452,Z452⟩,⟨Z1464,Z5511,Z1464,Z1464⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z7737 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R Z4941 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1718,Z1718⟩,⟨Z2723,(R Z6893 u98 98),Z2723,Z2723⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4168 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R (R Z5158 u84 84) u107 107),Z1030,Z1030⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,Z7126,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1182,Z1182⟩,⟨(R u100 Z2285 100),Z6506,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3417,(R Z7545 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5574 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2599,Z6793,Z2599,Z2599⟩,⟨Z3618,(R Z7757 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u80 Z798 80),Z5002,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1797 100),(R Z5788 u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),Z6921,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4242 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,(R (R Z5188 u84 84) u117 117),Z1089,Z1089⟩,⟨(R u57 Z2086 57),Z6158,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3201 126),Z7202,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4661 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5364 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2401,(R Z6570 u98 98),Z2401,Z2401⟩,⟨Z3449,(R Z7590 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z599,(R Z4862 u76 76),Z599,Z599⟩,⟨(R u91 Z1590 91),(R (R Z5644 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,Z6814,Z2645,Z2645⟩,⟨Z3666,Z7831,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 (R Z1870 u98 98) 100),Z5838,(R u100 (R Z1870 u98 98) 100),(R u100 (R Z1870 u98 98) 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6965,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4014 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5067 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1953,Z1953⟩,⟨(R u121 Z2961 121),Z7017,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R (R (R Z4304 u56 56) u90 90) u120 120),Z247,Z247⟩,⟨Z1121,Z5236,Z1121,Z1121⟩,⟨Z2166,Z6378,Z2166,Z2166⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4724 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1384 91),(R Z5401 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u80 Z2489 80),Z6686,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3527,(R Z7688 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z679 80),(R Z4911 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1652 80),(R Z5739 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2670,Z6869,Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R Z5121 u84 84),Z971,Z971⟩,⟨(R u7 Z1993 7),Z6006,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7084,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,(R (R Z4411 u56 56) u120 120),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5279 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2249,Z6442,Z2249,Z2249⟩,⟨Z3375,Z7516,Z3375,Z3375⟩⟩,⟨⟨Z457,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z457,Z457⟩,⟨(R Z1472 u30 30),Z5532,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2548 121),Z6737,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R (R Z7743 u28 28) u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4948 u90 90) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1734 u36 36),Z5769,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2740,Z6897,Z2740,Z2740⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1049,Z1049⟩,⟨(R (R Z2053 u36 36) u56 56),Z6086,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3119,(R Z7131 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z324 71),(R Z4575 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1203,Z1203⟩,⟨(R u109 Z2336 109),Z6526,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3425,Z7565,Z3425,Z3425⟩⟩,⟨⟨Z515,(R Z4821 u76 76),Z515,Z515⟩,⟨Z1557,(R (R Z5584 u56 56) u120 120),Z1557,Z1557⟩,⟨(R Z2611 u98 98),Z6797,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3633,(R Z7763 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5008 u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u100 Z1851 100),(R (R Z5801 u107 107) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨Z158,(R Z4250 u127 127),Z158,Z158⟩,⟨(R Z1098 u30 30),(R Z5195 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),Z6190,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),Z7216,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4676,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5371 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2420,Z6594,Z2420,Z2420⟩,⟨Z3456,(R Z7594 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z628,(R (R Z4867 u76 76) u127 127),Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6822,Z2649,Z2649⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R (R Z5039 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1895 u45 45),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z2940 57),Z6978,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4035 u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z5075 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5954,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2965,Z7024,Z2965,Z2965⟩⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨Z1126,Z5258,Z1126,Z1126⟩,⟨(R (R Z2188 u98 98) u110 110),Z6394,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3328,(R Z7491 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z4730 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u80 Z2500 80),Z6702,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3534,(R Z7692 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z689 80),(R Z4919 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R Z5748 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6884,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R (R Z4109 u56 56) u120 120),Z35,Z35⟩,⟨Z977,(R (R (R Z5145 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨(R u71 Z2007 71),Z6022,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7097 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4418 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z6466,Z2258,Z2258⟩,⟨Z3384,Z7521,Z3384,Z3384⟩⟩,⟨⟨Z464,(R Z4774 u76 76),Z464,Z464⟩,⟨(R Z1495 u125 125),Z5544,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2573,Z6750,Z2573,Z2573⟩,⟨Z3596,(R (R Z7747 u28 28) u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),Z4968,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5776 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2745,Z6905,Z2745,Z2745⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z5176 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2058,Z6114,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4586 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u56 56),(R Z5333 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6546 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3433,Z7577,Z3433,Z3433⟩⟩,⟨⟨(R u91 Z531 91),(R Z4831 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1577,(R Z5604 u117 117),Z1577,Z1577⟩,⟨Z2620,Z6803,Z2620,Z2620⟩,⟨Z3644,(R Z7767 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5012 u107 107),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1861 100),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2848 u56 56),Z6948,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4264 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1103,(R Z5201 u90 90),Z1103,Z1103⟩,⟨Z2136,Z6214,Z2136,Z2136⟩,⟨(R Z3233 u64 64),(R Z7238 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4692 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5376 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2429 109),(R Z6614 u98 98),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3498,Z7613,Z3498,Z3498⟩⟩,⟨⟨(R u109 Z635 109),(R Z4883 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u80 Z1635 80),Z5712,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2656,Z6837,Z2656,Z2656⟩,Z3708⟩,⟨⟨(R u65 Z854 65),(R Z5047 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1908 109),(R (R Z5854 u56 56) u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2944 57),Z6986,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z940,Z940⟩,⟨(R (R Z1976 u98 98) u110 110),Z5974,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7036,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z289,(R Z4386 u107 107),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩,⟨⟨Z436,(R Z4745 u76 76),Z436,Z436⟩,⟨(R u91 Z1427 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2512 57),Z6718,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z7696 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z705,Z4931,Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5754 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2695 100),Z6889,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R Z5151 u84 84),Z986,Z986⟩,⟨(R u71 Z2016 71),Z6031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7114,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4458 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2268 u36 36),Z6490,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4785 u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),Z5549,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2582,Z6761,Z2582,Z2582⟩,⟨Z3613,(R Z7752 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),Z4980,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u36 36),(R Z5784 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 Z2781 62),Z6916,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4200,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5182 u84 84) u127 127),Z1077,Z1077⟩,⟨Z2071,(R Z6130 u28 28),Z2071,Z2071⟩,⟨(R u62 Z3182 62),Z7155,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5341 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R Z6558 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,Z7584,Z3443,Z3443⟩⟩,⟨⟨Z555,(R (R Z4855 u76 76) u117 117),Z555,Z555⟩,⟨Z1581,(R Z5616 u127 127),Z1581,Z1581⟩,⟨Z2634,(R Z6808 u28 28),Z2634,Z2634⟩,⟨Z3651,Z7822,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R Z5017 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 (R Z1865 u98 98) 100),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u100 (R Z1865 u98 98) 100),(R u100 (R Z1865 u98 98) 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6957,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5207 u90 90) u127 127),Z1109,Z1109⟩,⟨Z2149,Z6350,Z2149,Z2149⟩,⟨(R u126 Z3303 126),(R Z7254 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4704,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2459,Z6634,Z2459,Z2459⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩,⟨⟨Z646,(R (R (R Z4895 u56 56) u76 76) u120 120),Z646,Z646⟩,⟨Z1641,(R Z5716 u127 127),Z1641,Z1641⟩,⟨Z2660,(R Z6844 u28 28),Z2660,Z2660⟩,Z3716⟩,⟨⟨Z875,(R (R Z5053 u117 117) u127 127),Z875,Z875⟩,⟨Z1926,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1926,Z1926⟩,⟨(R u57 Z2948 57),(R (R Z6993 u28 28) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3976 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32971 ok32971)
