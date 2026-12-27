import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 8781587015776552484896) (lf 57349)) (node (lf 26941055131661) (lf 918820092602056732) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1144024264971419720) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7674737322161552801800) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 918839882200645643) (lf 8560172049193664806954) (lf 112710479093893)) (node (lf 11437512780695877238806) (lf 94563772039212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 9371954915616207143002) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195139) (lf 7305676342096147333132) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 94561624227864) (lf 972886384317087812) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 139646433132598) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 134702523744288) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391789) (lf 8560009907512451268628) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 126450682986520) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 900825484228100160) (lf 114912455614661) (lf 114912455614661)) (node (lf 893005) (lf 1103512766159634536) (lf 893005) (lf 893005)) (node (lf 3424599) (lf 1044943972181000214) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 136347495104523) (lf 882806693040783396) (lf 1597587)) (node (lf 130303739125901) (lf 981870487385358364) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 981896875664425036) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 7231790286609372577804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 936845490254872712) (lf 112156897542155) (lf 8560172052492199690288) (lf 936845490254872712)) (node (lf 105016045559963) (lf 1035922479141126188) (lf 105016045559963) (lf 105016045559963)) (node (lf 17047478490) (lf 134701583917098) (lf 17047478490) (lf 17047478490)) (node (lf 3195149) (lf 1044936278015803404) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 112155286749208) (lf 1044953874765250640) (lf 1279039888305635348)) (node (lf 14161584323) (lf 139646433263670) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1103490771497566246) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391803) (lf 7010555462912068419604) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 1117015860944044056) (lf 303139) (lf 303139)) (node (lf 119311039013001) (lf 1035933474257272896) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976937) (lf 7305577260705321746440) (lf 7449976937) (lf 7449976937)) (node (lf 3490145) (lf 828753601236353050) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 864785690750451723) (lf 1044953871812460580) (lf 13221568645)) (node (lf 7449485359) (lf 981879282806997036) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007624) (lf 139646433149012) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007261) (lf 6493947545257412608012) (lf 2007261) (lf 2007261))) (node (node (lf 5704458261) (lf 139646433148939) (lf 1044939579503476798) (lf 5704458261)) (node (lf 35738356244535) (lf 918839882200645686) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441489) (lf 1103512759717183496) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375385) (lf 8560199054298754662412) (lf 3375385) (lf 3375385))) (node (node (lf 6936696433977169445004) (lf 102261292744728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 112163609419970) (lf 8043681238323460374586) (lf 112163609419970) (lf 112163609419970)) (node (lf 8121032807) (lf 1103512762401538096) (lf 8121032807) (lf 8121032807)) (node (lf 3195205) (lf 7674755343157132083220) (lf 3195205) (lf 3195205))) (node (node (lf 6912598055) (lf 837755296490635292) (lf 6912598055) (lf 6912598055)) (node (lf 14698520779) (lf 1144019866924908608) (lf 14698520779) (lf 14698520779)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947)) (node (lf 3375473) (lf 891813891624452122) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13422895236) (lf 119852807667723) (lf 8560172046994641551398) (lf 13422895236)) (node (lf 12886352044) (lf 7527172396562072010796) (lf 12886352044) (lf 12886352044)) (node (lf 122610245066955) (lf 1008926169741606998) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 7305631306099873546252) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84022336846697872777953286) (lf 1144040757645852683) (lf 999913478834339920) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 1117002666804314166) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 134701180551190) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 1044916484389912596) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 109957874253848) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 1116994970223034426) (lf 126457260597442) (lf 126457260597442)) (node (lf 16644907208) (lf 1103509465208782916) (lf 16644907208) (lf 16644907208)) (node (lf 3457357) (lf 1044926379994693654) (lf 3457357) (lf 3457357))) (node (node (lf 7046733833) (lf 864776896133988380) (lf 7046733833) (lf 7046733833)) (node (lf 121510062301387) (lf 1035937872303784008) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603)) (node (lf 3449251) (lf 8560081971703559094304) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548869) (lf 85763786211335) (lf 8781695102167609573408) (lf 548869)) (node (lf 59926672416805) (lf 1008892084881096732) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 981896874993287244) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 8560226073697495678984) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1008911876090232843) (lf 891813893100847152) (lf 647215)) (node (lf 2031801) (lf 1035922479140995116) (lf 2031801) (lf 2031801)) (node (lf 69825498701855) (lf 9150621008329054142554) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 8781415867995595816972) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 918828887084204056) (lf 8560226106682844512324) (lf 120409073868947)) (node (lf 9445602264933595545760) (lf 126450683002934) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798918) (lf 101166076616740) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 828752501322055700) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 123151745466392) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 8486403099391829803072) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315497005) (lf 828739306377019400) (lf 7315497005) (lf 7315497005)) (node (lf 3440987) (lf 127557845188630) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 1044936279626416164) (lf 872488965)) (node (lf 130304007577741) (lf 8486511165991677591580) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 8486511192379956658252) (lf 14698569923) (lf 14698569923)) (node (lf 9187586568371679461560) (lf 972858892767887372) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812127763) (lf 5772050443) (lf 8560199074089963962416) (lf 1812127763)) (node (lf 102816351084699) (lf 9372062976718496792620) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818464) (lf 666607519896076296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326221) (lf 8191210129628363997196) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 123151745204248) (lf 1071984269159415912) (lf 88521223397525)) (node (lf 15235342531) (lf 7379562422871689527354) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 1103509463195516966) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 882806691967041556) (lf 3522875) (lf 3522875))) (node (node (lf 827429) (lf 139646433263640) (lf 827429) (lf 827429)) (node (lf 7969930299079227113608) (lf 105559827857472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944113) (lf 8559955857719852957704) (lf 7449944113) (lf 7449944113)) (node (lf 3391845) (lf 7010528444612839030810) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 981879282806915083) (lf 972874287675736102) (lf 11074183301)) (node (lf 4228243495) (lf 1144008871808253996) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007624) (lf 1117012562409111636) (lf 136354476007624) (lf 136354476007624)) (node (lf 1810621) (lf 7305604284502109274124) (lf 1810621) (lf 1810621))) (node (node (lf 85771907383428) (lf 1035947767908483083) (lf 936856486981271620) (lf 85771907383428)) (node (lf 69823350956087) (lf 1008911876090232886) (lf 69823350956087) (lf 69823350956087)) (node (lf 8302034753247350751392) (lf 1103478675124649996) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522841) (lf 8560226075896518934540) (lf 3522841) (lf 3522841))) (node (node (lf 8117414155484147122316) (lf 900825483422728216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112163408068740) (lf 9371846811632964010042) (lf 112163408068740) (lf 112163408068740)) (node (lf 860261) (lf 134704134553680) (lf 860261) (lf 860261)) (node (lf 3227975) (lf 1044953870738718740) (lf 3227975) (lf 3227975))) (node (node (lf 15436406946) (lf 981870486713974812) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921925) (lf 918844280784126024) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 972867688592605192) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 972891879056736282) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 136347495350283) (lf 972891879862042662) (lf 614411)) (node (lf 3959873587) (lf 8265042159511796252716) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867210) (lf 123152013983830) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153061708850118846) (lf 7453223273088327909388) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 18143619768341) (lf 837755296490422296) (lf 127557845844072) (lf 18143619768341)) (node (lf 175926222913568) (lf 981896874993221686) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 16443179030) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277089) (lf 828747003763834900) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 112155823800344) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 9150566947541339553850) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906463915) (lf 1103509465343000646) (lf 15906463915) (lf 15906463915)) (node (lf 3211601) (lf 104465953177622) (lf 3211601) (lf 3211601))) (node (node (lf 1333122667527831560) (lf 9150449837458353291292) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8707854109071898132676) (lf 109957874368584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019663920054450) (lf 118759604944904) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 3187075) (lf 891813892027105312) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 105557411430411) (lf 8560036937906308562980) (lf 286739)) (node (lf 11068532857727317475340) (lf 1144000075715477532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223433) (lf 1117004865827668044) (lf 6510223433) (lf 6510223433)) (node (lf 25233924200) (lf 5682263784414951669772) (lf 25233924200) (lf 25233924200))) (node (node (lf 1450125) (lf 1144019866924613643) (lf 999900284157935664) (lf 1450125)) (node (lf 34638576050203) (lf 94564711579692) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1144037459110953056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 972874285930905612) (lf 3547567) (lf 3547567))) (node (node (lf 981886983818403986) (lf 1008900880973791256) (lf 8781695121958818873412) (lf 981886983818403986)) (node (lf 1597507) (lf 119853479051318) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 118758262661156) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473717) (lf 828753600833699860) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 139646433148952) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 8043699256020504772672) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 666607513118081032) (lf 1957999) (lf 1957999)) (node (lf 3244383) (lf 828750302701420570) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409392645) (lf 981870486713761803) (lf 972885282657959972) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 1116978477548732444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 186922681647124) (lf 1144026463994675276) (lf 186922681647124) (lf 186922681647124)) (node (lf 1007675) (lf 765688905285681164) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 126450682986507) (lf 1044953872617766960) (lf 14161191059)) (node (lf 846779546229620890) (lf 102260219002934) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025212113) (lf 1103478674856214536) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 8560172032700990390284) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 139646432886808) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 8043645209526441345082) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 134702523875376) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1044936278552674324) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 774704901438930972) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560262142083443753096) (lf 8486484164185122619456) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315529777) (lf 1044909887320145928) (lf 7315529777) (lf 7315529777)) (node (lf 3539301) (lf 972870988335497242) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 891813892429758502) (lf 188423)) (node (lf 3288719405) (lf 7379562415175108132908) (lf 3288719405) (lf 3288719405)) (node (lf 12765696389844703002698) (lf 1117015860944044116) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529118) (lf 8191048000041778364428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85771907383428) (lf 1035951066443415563) (lf 909835988728627270) (lf 85771907383428)) (node (lf 96114251527134608588390430) (lf 1144019866924613686) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9445746396616225063072) (lf 81372115025940) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277083) (lf 1071975467966119948) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 1035933474257109016) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 9371864826031473524794) (lf 56630687883331) (lf 56630687883331)) (node (lf 991337) (lf 122058139721822) (lf 991337) (lf 991337)) (node (lf 3408201) (lf 101165807435798) (lf 3408201) (lf 3408201))) (node (node (lf 3288653861) (lf 7379535384781250838556) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 918844281857867848) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987)) (node (lf 3391859) (lf 8781650062872800903194) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9887797112474035109892) (lf 102260219002891) (lf 8560289140584953397286) (lf 9887797112474035109892)) (node (lf 3422855189) (lf 918828887621337132) (lf 3422855189) (lf 3422855189)) (node (lf 15101305051) (lf 136347495727190) (lf 15101305051) (lf 15101305051)) (node (lf 17249067257) (lf 828753600296828940) (lf 17249067257) (lf 17249067257))) (node (node (lf 1261025489527685140) (lf 85767544340504) (lf 1071984267011932264) (lf 1261025489527685140)) (node (lf 106115691389089) (lf 1117004865827602486) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134568226422340206628) (lf 127551604064278) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309863) (lf 6051252713483388846100) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225564) (lf 112156897542168) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 44535120453641) (lf 9371954898024021098554) (lf 44535120453641) (lf 44535120453641)) (node (lf 15235375275) (lf 118761215451216) (lf 15235375275) (lf 15235375275)) (node (lf 3375445) (lf 127555697704982) (lf 3375445) (lf 3375445))) (node (node (lf 10994520702000933650442) (lf 900805693153017884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854107422429315212) (lf 981894676641169480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495)) (node (lf 3416479) (lf 7674701306558673305632) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 119852807421959) (lf 828759099465662500) (lf 1204357)) (node (lf 130304007577771) (lf 1035913683047989276) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206733) (lf 112156897624140) (lf 15101206733) (lf 15101206733)) (node (lf 136905775325369) (lf 6272559594774731063308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1712265) (lf 112155958018059) (lf 972881984928333872) (lf 1712265)) (node (lf 11585104751532957843482) (lf 981879283478380588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15034212570) (lf 1117019159478976612) (lf 15034212570) (lf 15034212570)) (node (lf 3227913) (lf 882806691430170636) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1144008871808172056) (lf 1044953874094161990) (lf 18143888236557)) (node (lf 5033746499) (lf 1117015860944044086) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 1103478676869480486) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408183) (lf 972868788909555732) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 1117012562409111576) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 105558888316992) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735087) (lf 6124985639985762959368) (lf 8523735087) (lf 8523735087)) (node (lf 3375457) (lf 7674566195271317061658) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 1116978477548142603) (lf 8560181053094384680996) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 900814488306368556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 123151745466452) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 1071933684510277644) (lf 2105581) (lf 2105581))) (node (node (lf 1946329107) (lf 123151745466379) (lf 891817192172601406) (lf 1946329107)) (node (lf 12953559213) (lf 102261292744758) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 1103490769484300296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 8560181039900245147660) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 102260219002904) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 9150449853951027707962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274597) (lf 1103496269726875696) (lf 7047274597) (lf 7047274597)) (node (lf 3506497) (lf 8560172037099036901396) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 774704903586414620) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 9150593972437638709312) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657385143260282928) (lf 7231844327605877866504) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3244399) (lf 7453277323980437848090) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1677795333) (lf 105557411676171) (lf 999900283486847014) (lf 1677795333)) (node (lf 401453) (lf 8265006130714777223212) (lf 401453) (lf 401453)) (node (lf 104576584825607806998102042) (lf 139646433263700) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887647) (lf 6125039685380314759180) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 47832447000599) (lf 136347495727115) (lf 1044943977549987910) (lf 47832447000599)) (node (lf 139650863194298) (lf 981894675969933366) (lf 139650863194298) (lf 139650863194298)) (node (lf 6913024035) (lf 134702523645972) (lf 6913024035) (lf 6913024035)) (node (lf 3391773) (lf 747678904554274836) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 109956800512024) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1116994970223018042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093896) (lf 118760007491646) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342667) (lf 118758261948438) (lf 3342667) (lf 3342667))) (node (node (lf 7046832167) (lf 9150422815860589019164) (lf 7046832167) (lf 7046832167)) (node (lf 12249124497688531386380) (lf 109956934828104) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 7305703361494888349704) (lf 2007251) (lf 2007251)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11611119757) (lf 1116994970222805003) (lf 936849888971980842) (lf 11611119757)) (node (lf 20669825044) (lf 918828888695078956) (lf 20669825044) (lf 20669825044)) (node (lf 15101304989) (lf 1144050653250650198) (lf 15101304989) (lf 15101304989)) (node (lf 17249018049) (lf 8560036924712169029644) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738724379) (lf 85768618082328) (lf 972891881472655422) (lf 50031738724379)) (node (lf 106115557171377) (lf 123151745450038) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 134704671178778) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 7231844334202947633172) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454621) (lf 5772050456) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 9150620990736868098106) (lf 57729259970569) (lf 57729259970569)) (node (lf 129757540335786) (lf 127557845344360) (lf 129757540335786) (lf 129757540335786)) (node (lf 3490133) (lf 936856480001851414) (lf 3490133) (lf 3490133))) (node (node (lf 12550758563) (lf 8486403079600620503068) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 8486511190180933402696) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 7305793433487435923464) (lf 8523800663) (lf 8523800663)) (node (lf 3539325) (lf 972886381901168672) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 999917875270238240) (lf 90117)) (node (lf 24741897609229) (lf 9150503880653881835548) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 972886380290555912) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835717) (lf 105558753935371) (lf 7674755355251759988778) (lf 112711552835717)) (node (lf 1573049) (lf 981879282807242796) (lf 1573049) (lf 1573049)) (node (lf 69825498701911) (lf 1035947767908565082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 837764092583575576) (lf 8560181070686570725444) (lf 102814874558611)) (node (lf 141300197630113) (lf 119852807929910) (lf 141300197630113) (lf 141300197630113)) (node (lf 56631493189671) (lf 1103473179177041956) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440941) (lf 6125057704176870785044) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 136347495596056) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 900825484362317888) (lf 119310502125765) (lf 119310502125765)) (node (lf 892973) (lf 5460866824533992112136) (lf 892973) (lf 892973)) (node (lf 3490135) (lf 118761215098902) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 774704900767711243) (lf 891813892295540772) (lf 1597603)) (node (lf 103915728511141) (lf 9150566931048665137180) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 8486484170782192386124) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 7305577262904345001996) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 1035940071326973963) (lf 7674737344151785357360) (lf 1204243)) (node (lf 105015911276715) (lf 1116987273641754668) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 16443179131) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7305766414088694906892) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 5637586968) (lf 1071975472529522768) (lf 1279039888305635340)) (node (lf 15235326147) (lf 1117019159478976566) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1103492970520854566) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 972874286467776532) (lf 3440955) (lf 3440955))) (node (node (lf 368677) (lf 1144037459110920216) (lf 368677) (lf 368677)) (node (lf 128107132035209) (lf 1116998268757901376) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 7674512142180183867400) (lf 7449976913) (lf 7449976913)) (node (lf 3514795) (lf 7453232287984164061210) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 918828887084204043) (lf 828755801064947750) (lf 10000375941)) (node (lf 3154468903) (lf 94564711317548) (lf 3154468903) (lf 3154468903)) (node (lf 15034163400) (lf 1008926169741606996) (lf 15034163400) (lf 15034163400)) (node (lf 2007229) (lf 828747003226963980) (lf 2007229) (lf 2007229))) (node (node (lf 5704491029) (lf 1008926169741606919) (lf 1071961177267748926) (lf 5704491029)) (node (lf 35738356244527) (lf 105558753935414) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622460577) (lf 1103463281961631756) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408153) (lf 8781559983183671934988) (lf 3408153) (lf 3408153))) (node (node (lf 8117288054694580748428) (lf 1035930175722176536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 918844288368394372) (lf 900822186766958650) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 134703329247300) (lf 7047274569) (lf 7047274569)) (node (lf 3227973) (lf 972891878654083092) (lf 3227973) (lf 3227973))) (node (node (lf 6912663591) (lf 864776894657511452) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 9150620994035402981440) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931)) (node (lf 3408241) (lf 936849887898239002) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 123151745204235) (lf 972886382303821862) (lf 106507)) (node (lf 1466419) (lf 900814489111822380) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 119853479051350) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 7674566187574735667212) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517438318590189256710) (lf 1144050653250650123) (lf 1044949475108126800) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 1144024264971190326) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 90168208162838) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 6051225691885624573972) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293663) (lf 1035937872303685656) (lf 53330676293663) (lf 53330676293663)) (node (lf 15436677319) (lf 1144016568389910586) (lf 15436677319) (lf 15436677319)) (node (lf 16040960227) (lf 1103512763743715396) (lf 16040960227) (lf 16040960227)) (node (lf 3490125) (lf 101166881308694) (lf 3490125) (lf 3490125))) (node (node (lf 7046832137) (lf 8043645193033766928412) (lf 7046832137) (lf 7046832137)) (node (lf 112713566560397) (lf 1117002666804412488) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 891813890416492552) (lf 1859795) (lf 1859795)) (node (lf 3473785) (lf 8781442900588476366880) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 85763786211339) (lf 6494001601647080685604) (lf 155659)) (node (lf 11068262641749675245580) (lf 85768618541084) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223439) (lf 1008918473160163404) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161192) (lf 999917873659625480) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9961593105864873558022) (lf 105559827677195) (lf 909828291610361904) (lf 9961593105864873558022)) (node (lf 16644571321) (lf 1116987273641623596) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451415) (lf 9371981937213971415130) (lf 69825364451415) (lf 69825364451415)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251))) (node (node (lf 102265051635858) (lf 94563637493784) (lf 999917877686157380) (lf 102265051635858)) (node (lf 9445602264933595480224) (lf 136347495612470) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118798886) (lf 1103489671851704356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 972867689397911572) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 6711590936) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 9150485886046581620800) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941709) (lf 7231754255613330292744) (lf 1941709) (lf 1941709)) (node (lf 3473755) (lf 6051252716781923729434) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 972881984123027492) (lf 1409359877)) (node (lf 103915460010125) (lf 9150593952646429409308) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 9445854496202495295672) (lf 8191020978444014092300) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5570224147) (lf 119852807913483) (lf 972891880533131312) (lf 5570224147)) (node (lf 855787295844221098) (lf 864793387331960886) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401457250336) (lf 74775045259272) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 6711328792) (lf 8781695136252470034526) (lf 88521223397517)) (node (lf 14161633475) (lf 7527136375461634375738) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1044926381270302758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162431) (lf 891813891221798932) (lf 3162431) (lf 3162431))) (node (node (lf 6778363941) (lf 1117019159478976536) (lf 6778363941) (lf 6778363941)) (node (lf 8560226109437932765320) (lf 1144019866924793920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449747505) (lf 101164196741128) (lf 7449747505) (lf 7449747505)) (node (lf 3424613) (lf 7305676349792728727578) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 8560081975002093977638) (lf 13221666949)) (node (lf 7449468967) (lf 7379535393577343860780) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007624) (lf 1144034160575987796) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153055660864929980) (lf 7453178237092054122508) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85771907383428) (lf 1117012562409111563) (lf 118760410644548) (lf 85771907383428)) (node (lf 69823350956063) (lf 105559827677238) (lf 69823350956063) (lf 69823350956063)) (node (lf 9445746397716005191840) (lf 909804098797781004) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162395) (lf 8781587004781436207116) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615890572) (lf 105558753935384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112163609419908) (lf 918836584202731578) (lf 112163609419908) (lf 112163609419908)) (node (lf 8121032805) (lf 114361558327376) (lf 8121032805) (lf 8121032805)) (node (lf 3260743) (lf 8560289130689348747284) (lf 3260743) (lf 3260743))) (node (node (lf 15436406946) (lf 85768618295324) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921869) (lf 918844280918343752) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 8560027915313891016712) (lf 1007667) (lf 1007667)) (node (lf 3506545) (lf 8191291202118238208026) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155085) (lf 139646432886795) (lf 8781587019075087368230) (lf 1155085)) (node (lf 12550824099) (lf 900814490185564204) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867162) (lf 1035951066443415638) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153061708849987774) (lf 972867688861040652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 13745439023113) (lf 864776894657298456) (lf 130856380727406) (lf 13745439023113)) (node (lf 106115691421881) (lf 1008918473160097846) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 12349038614) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 7231817312605183361044) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293657) (lf 112155958018072) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259987013) (lf 1008908577824047162) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878283) (lf 1103512763877933126) (lf 16040878283) (lf 16040878283)) (node (lf 3244369) (lf 114361557975062) (lf 3244369) (lf 3244369))) (node (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1035937872303800392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040053) (lf 999900281473581064) (lf 2040053) (lf 2040053)) (node (lf 3219847) (lf 936849888300892192) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 112155286503435) (lf 828755800930730020) (lf 548883)) (node (lf 11068532859376786243596) (lf 981870486714236956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502292552) (lf 1144026463994544204) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 141303956299993) (lf 5903624713299868942348) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1712269) (lf 109956800512011) (lf 1044936280431722544) (lf 1712269)) (node (lf 32439015923739) (lf 1035922479141011500) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424395685918) (lf 9150621011627589025888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3383707) (lf 8191147079233580695564) (lf 3383707) (lf 3383707))) (node (node (lf 119859250946194) (lf 94564711235608) (lf 972891882009526342) (lf 119859250946194)) (node (lf 4765294659) (lf 1117012562409111606) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 1103509463061299236) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506485) (lf 7231871355800711905300) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 1008926169741606936) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 918839883811356736) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735143) (lf 5682263782215928414216) (lf 8523735143) (lf 8523735143)) (node (lf 3277151) (lf 7231844337501482516506) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 1008892084880637963) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1144000075715608604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531270608053633044) (lf 9150621000632472748108) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007725) (lf 101164465176588) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 136347495596043) (lf 1071975470382039088) (lf 12013756563)) (node (lf 12953559227) (lf 102260353220662) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212065) (lf 134702523547656) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293455) (lf 7453376395475658784780) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230805) (lf 864793387331960856) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505183301) (lf 8265006138411358617658) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274597) (lf 101166881923120) (lf 7047274597) (lf 7047274597)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 11074289796) (lf 7379472334386467536924) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 9150566950839874437184) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 5903651732698609958920) (lf 7047094321) (lf 7047094321)) (node (lf 3359079) (lf 8191120065332397817882) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 1116987273641295883) (lf 909828290939273254) (lf 319495)) (node (lf 35737416622125) (lf 864785692092792876) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765696389844703002650) (lf 1144037459110920276) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529086) (lf 8559982881516640485388) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10470203524) (lf 1117015860944044043) (lf 936857586492899398) (lf 10470203524)) (node (lf 96114251522628260181950494) (lf 918844280247222326) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 720657312494387220) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 8560289126291302236172) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 1116998268757737496) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 102260353433658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860233) (lf 134705745166440) (lf 860233) (lf 860233)) (node (lf 3162443) (lf 118757993480214) (lf 3162443) (lf 3162443))) (node (node (lf 2617548809) (lf 837755298235498524) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162573) (lf 8486421118188385828936) (lf 59928820162573) (lf 59928820162573)) (node (lf 13651140118577370775602) (lf 972868788104249352) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3424627) (lf 828752502127362080) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9887797121270128132100) (lf 102260353220619) (lf 8781650069469870669862) (lf 9887797121270128132100)) (node (lf 20669939748) (lf 918828887755554860) (lf 20669939748) (lf 20669939748)) (node (lf 14832853197) (lf 139646433263702) (lf 14832853197) (lf 14832853197)) (node (lf 17249067233) (lf 7305658327697637818380) (lf 17249067233) (lf 17249067233))) (node (node (lf 1261021641035644936) (lf 85767678558232) (lf 7674728344649111994430) (lf 1261021641035644936)) (node (lf 141300197744825) (lf 1144026463994478646) (lf 141300197744825) (lf 141300197744825)) (node (lf 13134550210374361710628) (lf 1103472078994309146) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408169) (lf 6125039689778361270292) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516225560) (lf 1035940071326973976) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 57729259986953) (lf 1035930175722520634) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857723248842) (lf 1103509466014089296) (lf 130857723248842) (lf 130857723248842)) (node (lf 3391829) (lf 130854232637462) (lf 3391829) (lf 3391829))) (node (node (lf 102815948431523) (lf 8043681221830785957916) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 8486484168583169130568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147479) (lf 7674701293364533772296) (lf 8121147479) (lf 8121147479)) (node (lf 3441021) (lf 7305793446681575456800) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 119852807421963) (lf 972874287541518372) (lf 1335429)) (node (lf 103915460059301) (lf 1116978477548617756) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206729) (lf 1035940071327055948) (lf 15101206729) (lf 15101206729)) (node (lf 141303956185305) (lf 6493920523659648335884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1450145) (lf 981896874993221643) (lf 7305793455477668479024) (lf 1450145)) (node (lf 11585104749883086422042) (lf 9150566939844758159404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139653010940122) (lf 1144040757645852772) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 102258474139672) (lf 8560289158177139441734) (lf 15944730714125)) (node (lf 6644392003) (lf 1144037459110920246) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288167) (lf 134702523793446) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424567) (lf 8560036929110215540756) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 1144034160575987736) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 981890277923520576) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 6493920521460625080328) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408225) (lf 7453223280784909303834) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 1144000075715018763) (lf 972891879727824932) (lf 9463472261)) (node (lf 3288719403) (lf 918828887084285996) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 6711590996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565))) (node (node (lf 5704425491) (lf 6711590923) (lf 936853188446388286) (lf 5704425491)) (node (lf 12953559197) (lf 1035930175722176566) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490593) (lf 1103496267042521096) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 8781541968785162420236) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 102260353220632) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681079912863791333380) (lf 7527172404258653405242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032807) (lf 134704671359024) (lf 8121032807) (lf 8121032807)) (node (lf 3522881) (lf 7674737328758622568468) (lf 3522881) (lf 3522881))) (node (node (lf 3691307043) (lf 8043555121041219354652) (lf 3691307043) (lf 3691307043)) (node (lf 12175256455500821782538) (lf 9371954901322555981888) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1657385142991847472) (lf 7305631303900850290696) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 3285391) (lf 7674638252865355120666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899151881) (lf 112155286749195) (lf 1044936279760633894) (lf 4899151881)) (node (lf 4362477613) (lf 864785693166534700) (lf 4362477613) (lf 4362477613)) (node (lf 122610379350219) (lf 1117019159478976596) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358887615) (lf 6493974566855176880140) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47830836371475) (lf 139646433263627) (lf 1071965575314260038) (lf 47830836371475)) (node (lf 139650863194298) (lf 1008916274136809526) (lf 139650863194298) (lf 139650863194298)) (node (lf 13060754226330580041762) (lf 101165002874900) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3440925) (lf 101165002047508) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 109956934729752) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 1144016568389894202) (lf 127007083520195) (lf 127007083520195)) (node (lf 16644907238) (lf 1044939575409836094) (lf 16644907238) (lf 16644907238)) (node (lf 3375437) (lf 1044925280483049494) (lf 3375437) (lf 3375437))) (node (node (lf 7046750217) (lf 9371783744745506291740) (lf 7046750217) (lf 7046750217)) (node (lf 12249124496039062568972) (lf 981894675970031688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 972874285662470152) (lf 2007219) (lf 2007219)) (node (lf 3375481) (lf 972868789714862112) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13758603405) (lf 1144016568389681163) (lf 999900283755282474) (lf 13758603405)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1008926170010091610) (lf 14832738461) (lf 14832738461)) (node (lf 17248821441) (lf 8781397853597086302220) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 1035913683047514136) (lf 8560226103384309628990) (lf 85231410240267290920763402)) (node (lf 106115557171361) (lf 6711574582) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 118757591572506) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195179) (lf 7305631310497920057364) (lf 3195179) (lf 3195179))) (node (node (lf 15101075617) (lf 119852807913496) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 9371981919621785370682) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857051963562) (lf 134706148081774) (lf 130857051963562) (lf 130857051963562)) (node (lf 3539285) (lf 118760409694230) (lf 3539285) (lf 3539285))) (node (node (lf 102266125508770) (lf 9150485866255372320796) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449747535) (lf 9150593976835685220424) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7674728314962298044424) (lf 8523800631) (lf 8523800631)) (node (lf 3359103) (lf 8560181050895361425440) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 1044953871544025120) (lf 155653)) (node (lf 59926403964965) (lf 85767679016988) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 9372062992111659581512) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 8560181037701221892104) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552966797) (lf 105558888153099) (lf 855785096081817648) (lf 112711552966797)) (node (lf 16644571321) (lf 1008900880974118956) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001951) (lf 1117012562409193562) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293443) (lf 8191120057635816423436) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 864785690750451736) (lf 8560199085085080240196) (lf 120407060603027)) (node (lf 7121298999747529801888) (lf 123151745466422) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 65428391780423) (lf 1103478676735262756) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457325) (lf 6272631656766815633428) (lf 3457325) (lf 3457325))) (node (node (lf 6644080675) (lf 139646433132568) (lf 6644080675) (lf 6644080675)) (node (lf 128106595147973) (lf 8043681241621995257920) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693645) (lf 5682227753418909384712) (lf 7315693645) (lf 7315693645)) (node (lf 3359067) (lf 1044949469739221014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106663500726404) (lf 85765531074571) (lf 936849888569327652) (lf 106663500726404)) (node (lf 97318390243469) (lf 9371927859933582409756) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933443) (lf 9150566957436944203852) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812360888) (lf 7453151215494289850380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675923) (lf 1117004865827602443) (lf 972886382974910512) (lf 1543675923)) (node (lf 105015911276699) (lf 1144008871808630828) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 134703731400778) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 7453340366678639755276) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 5771804696) (lf 8781695128555888640080) (lf 1279038238836817932)) (node (lf 13624729795) (lf 1144040757645852726) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 1103496269055787046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 8560081965106489327636) (lf 3473723) (lf 3473723))) (node (node (lf 6778363941) (lf 126450683117592) (lf 6778363941) (lf 6778363941)) (node (lf 128107668906121) (lf 1144019866924777536) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976881) (lf 972858892499451912) (lf 7449976881) (lf 7449976881)) (node (lf 3309923) (lf 6494019610548032061466) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 94563637493771) (lf 828759099599880230) (lf 11074117765)) (node (lf 4228243499) (lf 1035922479140749356) (lf 4228243499) (lf 4228243499)) (node (lf 16644833497) (lf 119853479051348) (lf 16644833497) (lf 16644833497)) (node (lf 1941725) (lf 7010456379322219577356) (lf 1941725) (lf 1941725))) (node (node (lf 5704425477) (lf 1008926169741606923) (lf 891820490707484740) (lf 5704425477)) (node (lf 69823350956091) (lf 105558888153142) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345375905) (lf 1103473177566429196) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424537) (lf 972891878117212172) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939732) (lf 1116994970222805016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 918844288368394372) (lf 8486403096093294919738) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032805) (lf 134703463465030) (lf 8121032805) (lf 8121032805)) (node (lf 3162439) (lf 8560226080294565445652) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952352403462) (lf 85767544553500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 9371981922920320254016) (lf 119860459299010) (lf 119860459299010)) (node (lf 974899) (lf 828752500516749320) (lf 974899) (lf 974899)) (node (lf 3441009) (lf 8560172040397571784730) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 6711328779) (lf 8191246172719034187814) (lf 221195)) (node (lf 450611) (lf 900814489246040108) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 1035947767908483158) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203773386943) (lf 8781370831999322030092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546408279848181766) (lf 774704900767711256) (lf 1071971072872398928) (lf 84023517546408279848181766)) (node (lf 175926223028272) (lf 112155823800374) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520133) (lf 134701314785302) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211553) (lf 6125012668180596998164) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732825) (lf 1117002666804314136) (lf 35736342732825) (lf 35736342732825)) (node (lf 15436669122) (lf 981886980059775034) (lf 15436669122) (lf 15436669122)) (node (lf 16040960203) (lf 1103496271203270726) (lf 16040960203) (lf 16040960203)) (node (lf 3539277) (lf 118759067353110) (lf 3539277) (lf 3539277))) (node (node (lf 1333122667527847972) (lf 864776897073512476) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510062301381) (lf 1144024264971288648) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 909828288926007304) (lf 1859763) (lf 1859763)) (node (lf 3506553) (lf 855785095008075808) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 94560952975371) (lf 828753601907441700) (lf 286731)) (node (lf 11068532859376786292772) (lf 1035913683047972892) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448841) (lf 112156897607756) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161192) (lf 1044953869933412360) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155209) (lf 1035933474257109003) (lf 936849889374634032) (lf 1155209)) (node (lf 1531963) (lf 1144008871808499756) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1035951066443448416) (lf 69825364418639) (lf 69825364418639)) (node (lf 3482023) (lf 7453277316283856453644) (lf 3482023) (lf 3482023))) (node (node (lf 119857237680274) (lf 94563771711512) (lf 1044953873959944260) (lf 119857237680274)) (node (lf 9445602264933327044768) (lf 139646433148982) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214755541699262988326) (lf 882795695173042212) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391797) (lf 8560027921910960783380) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 126450683002904) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 9371846814931498893376) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941677) (lf 7453115184498247565320) (lf 1941677) (lf 1941677)) (node (lf 3490139) (lf 6125039693076896153626) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 85767544340491) (lf 7305793448880598712356) (lf 2483101701)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860928987282) (lf 1035940071327170636) (lf 119860928987282) (lf 119860928987282)) (node (lf 1040507) (lf 8559955859918876213260) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 123151745449995) (lf 8560226095687728234544) (lf 10403094675)) (node (lf 855787295844221082) (lf 900822184887795766) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556703776) (lf 1103472077786349576) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211535) (lf 7453367388276404027404) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 126450682740760) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235375299) (lf 864793388674187322) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 1103512761730449446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309887) (lf 936849887495585812) (lf 3309887) (lf 3309887))) (node (node (lf 94569074278532) (lf 1144040757645852696) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560262138234951729288) (lf 8265123235300205346880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315726417) (lf 891787497707847688) (lf 7315726417) (lf 7315726417)) (node (lf 3457381) (lf 7453250302382673575962) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 94564711235591) (lf 855785095410728998) (lf 13221798021)) (node (lf 7449600047) (lf 837764095402262572) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 123152013983828) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7674539165976971395084) (lf 2089087) (lf 2089087))) (node (node (lf 10470203538) (lf 1144034160575987723) (lf 999906881764573252) (lf 10470203538)) (node (lf 69823216705591) (lf 1035933474257109046) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397716005126304) (lf 1103512759985618956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195163) (lf 999917873928060940) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 981890277923356696) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 918836585276473402) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 16443441336) (lf 7047258185) (lf 7047258185)) (node (lf 3293511) (lf 747682203089190934) (lf 3293511) (lf 3293511))) (node (node (lf 1884327) (lf 1035913683047727132) (lf 1884327) (lf 1884327)) (node (lf 59928551710789) (lf 8043699260418551283784) (lf 59928551710789) (lf 59928551710789)) (node (lf 811091) (lf 6494001586253917896712) (lf 811091) (lf 811091)) (node (lf 3539313) (lf 8560226083593100328986) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42334217805837) (lf 864793387331960843) (lf 999917875672891430) (lf 42334217805837)) (node (lf 12550824083) (lf 8486403088396713525292) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253801626) (lf 1117015860944044118) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1153061708313116862) (lf 8560027917512914272268) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 18143619768329) (lf 900805692213133336) (lf 1044957171689521246) (lf 18143619768329)) (node (lf 106115691421857) (lf 112156897542198) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930162274341) (lf 114357464334358) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227943) (lf 7305604288900155785236) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976808796184) (lf 981896874993221656) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 40136939708425) (lf 8486511182484352008250) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040878251) (lf 118760812798026) (lf 16040878251) (lf 16040878251)) (node (lf 3260753) (lf 14497021974) (lf 3260753) (lf 3260753))) (node (node (lf 90067113590792198824411146) (lf 7527172387765978988572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 1117002666804428872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 1044936277747367944) (lf 2023543) (lf 2023543)) (node (lf 3375485) (lf 999900283084193824) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 5637341195) (lf 972870989006585892) (lf 548899)) (node (lf 97318390292645) (lf 1008892084881113116) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 981896874993303628) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775456473) (lf 6051198665889813790732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319049) (lf 109957874253835) (lf 1071957878195994672) (lf 1319049)) (node (lf 11585104751532957909034) (lf 1116987273641639980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658223678075989245982) (lf 9371981940512506298464) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178761) (lf 8560081960708442816524) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1035922479140667416) (lf 8560226107782356140102) (lf 1286173)) (node (lf 5033730115) (lf 123152013983798) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1044925281758674980) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 119853479051288) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013061) (lf 9150503900445091135552) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927759) (lf 5903624711100845686792) (lf 7449927759) (lf 7449927759)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 85768618082315) (lf 7674737337554715590692) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 9150620974244193681436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 186922681532436) (lf 9372062994310682837068) (lf 186922681532436) (lf 186922681532436)) (node (lf 25502367852) (lf 855760899175268364) (lf 25502367852) (lf 25502367852))) (node (node (lf 14161240211) (lf 139646433132555) (lf 8560289146082511536176) (lf 14161240211)) (node (lf 12685107373) (lf 981886979388424246) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 101164197568520) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 7674737324360576057356) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186381) (lf 900822184887795736) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 864793389747929146) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1103489672657010736) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440961) (lf 7674728321559367811092) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 7527046286976412385308) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 1008911876358930496) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657385143260479568) (lf 828747002958528520) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3424615) (lf 8781415875692177211418) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 1144008871808172043) (lf 936849888703545382) (lf 581639)) (node (lf 401455) (lf 864785692227010604) (lf 401455) (lf 401455)) (node (lf 12765696389844702937114) (lf 126450683117652) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902398014) (lf 8781343810401557757964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47830433718291) (lf 1144037459110920203) (lf 118760544862278) (lf 47830433718291)) (node (lf 140200686117051) (lf 109956800512054) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 1103473178103300116) (lf 6913040483) (lf 6913040483)) (node (lf 3326235) (lf 8781650055176219508748) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 1144019866924613656) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1008908577555513402) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 127555697860712) (lf 8121032777) (lf 8121032777)) (node (lf 3195211) (lf 1044923081459761174) (lf 3195211) (lf 3195211))) (node (node (lf 7046750245) (lf 837755298369716252) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 9150503904843137646664) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 8560036922513145774088) (lf 2023669) (lf 2023669)) (node (lf 3506547) (lf 972867690203217952) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9887797121271134789642) (lf 102261292744715) (lf 828759099868315690) (lf 9887797121271134789642)) (node (lf 20669939732) (lf 8043699245025388494892) (lf 20669939732) (lf 20669939732)) (node (lf 14832853149) (lf 1117019159478976598) (lf 14832853149) (lf 14832853149)) (node (lf 17249067201) (lf 7453232280287582666764) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261025489527668744) (lf 981870486713761816) (lf 972885284402790462) (lf 1261025489527668744)) (node (lf 106115691323553) (lf 5772050486) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134568224772871192612) (lf 765696607303057434) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457321) (lf 6493974571253223391252) (lf 3457321) (lf 3457321))) (node (node (lf 12953329821) (lf 1117004865827602456) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 1116994970223149114) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857723248810) (lf 122060287205470) (lf 130857723248810) (lf 130857723248810)) (node (lf 3424597) (lf 118760006991894) (lf 3424597) (lf 3424597))) (node (node (lf 11611234467) (lf 8265042150715703230492) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 9150566955237920948296) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 972881982243979272) (lf 8121147447) (lf 8121147447)) (node (lf 3473789) (lf 972885282389524512) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 123151744958475) (lf 8560081973902582349860) (lf 1597573)) (node (lf 95119232770189) (lf 1144000075715493916) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734856) (lf 1117004865827684428) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303956185273) (lf 828743704692031500) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1712289) (lf 1008918473160097803) (lf 7674728336952530599984) (lf 1712289)) (node (lf 94905178124557991190806554) (lf 1008900881242652716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139653010940122) (lf 1144050653250650212) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326217) (lf 936849886958714892) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 105557411676184) (lf 8781650087062056714310) (lf 18143888187405)) (node (lf 13356277955) (lf 126450683117622) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 101166210834470) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 6494019607249497178132) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 123152013983768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 1008911876090396736) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 828743704423596040) (lf 17114718439) (lf 17114718439)) (node (lf 3440993) (lf 972867689800564762) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 94561624227851) (lf 8560226089090658467876) (lf 10000343173)) (node (lf 3288719399) (lf 94563637575724) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 126450683002964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105533) (lf 6125012663782550487052) (lf 2105533) (lf 2105533))) (node (node (lf 1946361877) (lf 126450683002891) (lf 118760007991358) (lf 1946361877)) (node (lf 12684992669) (lf 1116994970222805046) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 118756383612936) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 972888579582279692) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 981886979388424216) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342723) (lf 900822185693216826) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047274569) (lf 118759067967536) (lf 7047274569) (lf 7047274569)) (node (lf 3547567) (lf 972886381095862292) (lf 3547567) (lf 3547567))) (node (node (lf 6912532515) (lf 774704904525938716) (lf 6912532515) (lf 6912532515)) (node (lf 12175256455500754599946) (lf 1035933474257403968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657384043480219696) (lf 972865489569316872) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3309935) (lf 8191147086930162090010) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143286557491204) (lf 5637586955) (lf 1071957877524906022) (lf 9740205143286557491204)) (node (lf 532529) (lf 8486367059599694495788) (lf 532529) (lf 532529)) (node (lf 122610379350171) (lf 1144040757645852756) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358756543) (lf 828750301761896460) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 47832446984211) (lf 1117019159478976519) (lf 936859785516154954) (lf 47832446984211)) (node (lf 17047224511) (lf 109957874253878) (lf 17047224511) (lf 17047224511)) (node (lf 1892579) (lf 118757188919316) (lf 1892579) (lf 1892579)) (node (lf 3473693) (lf 891794094777614356) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 981894675969933336) (lf 6375596055) (lf 6375596055)) (node (lf 13423403202) (lf 102261292974138) (lf 13423403202) (lf 13423403202)) (node (lf 15638249672) (lf 936856482887630916) (lf 15638249672) (lf 15638249672)) (node (lf 3391821) (lf 101166210138134) (lf 3391821) (lf 3391821))) (node (node (lf 3288637449) (lf 7379562406379015110684) (lf 3288637449) (lf 3288637449)) (node (lf 12249124497688531337228) (lf 1008916274136907848) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023651) (lf 8560081958509419560968) (lf 2023651) (lf 2023651)) (node (lf 3408249) (lf 7674638256163890004000) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13758734477) (lf 900825483422728203) (lf 1044936280029069354) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 9150503889449974857772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 8486511200076538052698) (lf 1826911) (lf 1826911)) (node (lf 1157564758855778496) (lf 828755799320117260) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142616) (lf 1044953873557291070) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 126450682986550) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 1103509462390210586) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309867) (lf 7674566191972782178324) (lf 3309867) (lf 3309867))) (node (node (lf 123158188531868) (lf 123151745450008) (lf 123158188531868) (lf 123158188531868)) (node (lf 12101532530700077023300) (lf 9372062984415078187066) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1941613) (lf 130856380227694) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 1044942872669356054) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 9371846795140289593372) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1035937872303915080) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 972885280778911752) (lf 7986798679) (lf 7986798679)) (node (lf 3383707) (lf 972891879459389472) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 1071975469308297248) (lf 286725)) (node (lf 26941055082509) (lf 981870486714220572) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 112155958083660) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 972891877848776712) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828892453707908) (lf 981890277923356683) (lf 882806693846089776) (lf 918828892453707908)) (node (lf 16644571321) (lf 94564711563308) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701903) (lf 1144034160576069722) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 8560054939110678544396) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 900814488306286616) (lf 972891881875308612) (lf 120409073885339)) (node (lf 9445602264933595545776) (lf 6711590966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 134702523777060) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506477) (lf 6493992585651732906004) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 119852807929880) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 900825485301841984) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 5903588682303826657288) (lf 7315693613) (lf 7315693613)) (node (lf 3391835) (lf 122060286967830) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 837755296490422283) (lf 118759605174308) (lf 1089541)) (node (lf 130304007577765) (lf 1008892085149630492) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1008918473428697164) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 7674512144379207122956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812111379) (lf 1144026463994478603) (lf 8560181059691454447664) (lf 1812111379)) (node (lf 105015911211163) (lf 9150620983040286703660) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818512) (lf 1103458883646619656) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293453) (lf 7674701295563557027852) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 119852807667736) (lf 1044957173837004894) (lf 1279039888305586188)) (node (lf 14161600707) (lf 1144050653250650166) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 118758396878886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 855785094202769428) (lf 3506491) (lf 3506491))) (node (node (lf 303109) (lf 136347495727128) (lf 303109) (lf 303109)) (node (lf 8560262142083443769540) (lf 981890277923536960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944145) (lf 8191020976244990836744) (lf 7449944145) (lf 7449944145)) (node (lf 3375461) (lf 828755800259641370) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 94563771711499) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 7449468971) (lf 1116987273641377836) (lf 7449468971) (lf 7449468971)) (node (lf 16644776136) (lf 1035947767908483156) (lf 16644776136) (lf 16644776136)) (node (lf 1941693) (lf 7231817308207136849932) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 119853479051275) (lf 909834889216999492) (lf 83418980732527781374738436)) (node (lf 35738356211743) (lf 981890277923356726) (lf 35738356211743) (lf 35738356211743)) (node (lf 9445746397716005191888) (lf 1103475376589717516) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490073) (lf 8191291194421656813580) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 1144016568389681176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 109964384813188) (lf 9150485882748046737466) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047258185) (lf 108864000188486) (lf 7047258185) (lf 7047258185)) (node (lf 3211591) (lf 999917874464931860) (lf 3211591) (lf 3211591))) (node (node (lf 1368226) (lf 85767678771228) (lf 1368226) (lf 1368226)) (node (lf 1679437) (lf 9372062987713613070400) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 7231862342004387381256) (lf 1007715) (lf 1007715)) (node (lf 3457393) (lf 7674755346455666966554) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 126450682740747) (lf 8560181054193896308774) (lf 352267)) (node (lf 483379) (lf 8043681230626878980140) (lf 483379) (lf 483379)) (node (lf 120410684874907) (lf 1117012562409111638) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708850118878) (lf 828752500785184780) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84023517546408279781031942) (lf 85765531074584) (lf 122060287705182) (lf 84023517546408279781031942)) (node (lf 175926223028256) (lf 112155958018102) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162520101) (lf 91267719806998) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244321) (lf 6493947549655459119124) (lf 3244321) (lf 3244321))) (node (node (lf 53328528777241) (lf 1144024264971190296) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 16040960171) (lf 118760544362566) (lf 16040960171) (lf 16040960171)) (node (lf 3178833) (lf 1044931877552914454) (lf 3178833) (lf 3178833))) (node (node (lf 1333122666856742920) (lf 8486367050803601473564) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 130305886822541) (lf 981894675970048072) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 936849886690279432) (lf 1728691) (lf 1728691)) (node (lf 3539321) (lf 882806692772347936) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 102258473893899) (lf 972868789983297572) (lf 548875)) (node (lf 11068532859376786292748) (lf 1116978477548601372) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223437) (lf 1035940071327039564) (lf 6510223437) (lf 6510223437)) (node (lf 25233924214) (lf 666609712141336588) (lf 25233924214) (lf 25233924214))) (node (node (lf 1319053) (lf 1116998268757737483) (lf 118759605272624) (lf 1319053)) (node (lf 34638576115739) (lf 981879282807259180) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 1117015860944076896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3514795) (lf 7674638245168773726220) (lf 3514795) (lf 3514795))) (node (node (lf 119859250954395) (lf 981879282806915096) (lf 8560289157077627813956) (lf 119859250954395)) (node (lf 9445602263833815416992) (lf 1008926169741606966) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777123) (lf 1103496268921569316) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424565) (lf 6494001592850987663380) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 136347495612440) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 918839882737614912) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906480301) (lf 972854494452875272) (lf 15906480301) (lf 15906480301)) (node (lf 3539291) (lf 6272613645666841002010) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 85767678558219) (lf 7674728330355460833316) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 1035913683048103964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 186922681647172) (lf 1117004865827799116) (lf 186922681647172) (lf 186922681647172)) (node (lf 1007707) (lf 8781316788803793485836) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 6711574539) (lf 999917876343980080) (lf 12013707411)) (node (lf 855787295844155546) (lf 918836583665713206) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025212121) (lf 1103473177297993736) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 7674728317161321299980) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682651) (lf 136347495350296) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 864793388808405050) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 909820591472197674) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 999900282278887444) (lf 3350935) (lf 3350935))) (node (node (lf 11544076450) (lf 1144050653250650136) (lf 11544076450) (lf 11544076450)) (node (lf 8560262142083443769480) (lf 981890278594658368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315726385) (lf 118756382785544) (lf 7315726385) (lf 7315726385)) (node (lf 3506533) (lf 7674611231267590848538) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 94564711235595) (lf 882806693175001126) (lf 73735)) (node (lf 1450033) (lf 9150422824656682041388) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1035951066443415636) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 972862191302819852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10000416900) (lf 123152013983755) (lf 1044942878038360132) (lf 10000416900)) (node (lf 96111964126363120197550110) (lf 1116998268757737526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746397715736690848) (lf 1071933685383413772) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244315) (lf 1044953870201847820) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 105559827677208) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 9150503897146556252218) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 14497022075) (lf 8121032777) (lf 8121032777)) (node (lf 3342663) (lf 747685501624123414) (lf 3342663) (lf 3342663))) (node (node (lf 15436406946) (lf 1116978477548355612) (lf 15436406946) (lf 15436406946)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 828753600028393480) (lf 811059) (lf 811059)) (node (lf 3359091) (lf 8781587012478017601562) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9887652997285959254020) (lf 918836583665713163) (lf 1044953871946678310) (lf 9887652997285959254020)) (node (lf 102266595197074) (lf 9150485875051465343020) (lf 102266595197074) (lf 102266595197074)) (node (lf 990912328639266970) (lf 126450683117654) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1148553160883421374) (lf 6272640659568023879692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143619751945) (lf 918820090991050776) (lf 1071978769453793374) (lf 18143619751945)) (node (lf 106115691389105) (lf 1035940071326974006) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568226422340206660) (lf 14496522262) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260711) (lf 7674539170375017906196) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652056) (lf 1008918473160097816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57729796874311) (lf 9150593969139103825978) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040681643) (lf 1103509465611436106) (lf 16040681643) (lf 16040681643)) (node (lf 3342673) (lf 122058139484182) (lf 3342673) (lf 3342673))) (node (node (lf 10994466657705893576714) (lf 900805693018800156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 1144024264971305032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523817079) (lf 1071957875511640072) (lf 8523817079) (lf 8523817079)) (node (lf 3391869) (lf 1044936279357980704) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771558923) (lf 8560054952304818077732) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 85768618557468) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432137) (lf 1008918473160179788) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456441) (lf 6124985642184786214924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1450121) (lf 112155823800331) (lf 7453340386469849055280) (lf 1450121)) (node (lf 11585104751532957909018) (lf 8265123224305089069100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 9372063005305799114848) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 855785093665898508) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1116987273641295896) (lf 8781587036667273412678) (lf 18143888236565)) (node (lf 6644342851) (lf 1035951066443415606) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777063) (lf 1103512761596231716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 7674593213570546450452) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 1035947767908483096) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 9371864829330008408128) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927727) (lf 6051198663690790535176) (lf 7449927727) (lf 7449927727)) (node (lf 3342687) (lf 7453205266386399789082) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 1035913683047514123) (lf 972886382169604132) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 9372062967922403770396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 47834326425623) (lf 119852807929940) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105589) (lf 909804095509020684) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 119852807929867) (lf 882809992917844030) (lf 1220629)) (node (lf 12685107357) (lf 1008908577555300406) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179297) (lf 1103489669972656136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 8191246158425383026700) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 918836583665713176) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 8486367067296275890234) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1103490772168654896) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473729) (lf 972885281584218132) (lf 3473729) (lf 3473729))) (node (node (lf 11544076420) (lf 774704903452196892) (lf 11544076420) (lf 11544076420)) (node (lf 99739700883462732043010058) (lf 8486511185782886891584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657385143260479536) (lf 828750301493461000) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3457383) (lf 828759098794573850) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 102258474139659) (lf 118759605190694) (lf 1122313)) (node (lf 4362477613) (lf 8043645201829859950636) (lf 4362477613) (lf 4362477613)) (node (lf 12765696388194831515674) (lf 136347495727188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544365527102) (lf 6051252709085342334988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47830836387863) (lf 126450683117579) (lf 999907981276201030) (lf 47830836387863)) (node (lf 12886466746) (lf 109956934729782) (lf 12886466746) (lf 12886466746)) (node (lf 6913024067) (lf 1103475377126588436) (lf 6913024067) (lf 6913024067)) (node (lf 3375389) (lf 8781695091172493295628) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 918844280247222296) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 102261292957754) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 130854232744046) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244363) (lf 101166075904022) (lf 3244363) (lf 3244363))) (node (node (lf 3288653833) (lf 837755299309240348) (lf 3288653833) (lf 3288653833)) (node (lf 12249124497688531386436) (lf 9371864833728054919240) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007267) (lf 828759097586614280) (lf 2007267) (lf 2007267)) (node (lf 3539315) (lf 8560027928508030550048) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11610988677) (lf 1035930175722176523) (lf 8560081977201117233194) (lf 11610988677)) (node (lf 169328146415636) (lf 8265060173910305767468) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305037) (lf 1144040757645852758) (lf 15101305037) (lf 15101305037)) (node (lf 17249018081) (lf 8191102043237306908684) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 1008892084880637976) (lf 8560172060188781084734) (lf 1269787)) (node (lf 141300197744817) (lf 119852807913526) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134568226422339960868) (lf 909811795379175450) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522857) (lf 828750302298767380) (lf 3522857) (lf 3522857))) (node (node (lf 15100813469) (lf 1144026463994478616) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 1144016568390025274) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857723052202) (lf 134705745428584) (lf 130857723052202) (lf 130857723052202)) (node (lf 3473749) (lf 891820483057057814) (lf 3473749) (lf 3473749))) (node (node (lf 12550774955) (lf 900805694092541980) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 1008916274405441608) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8560145008904202862600) (lf 8523800679) (lf 8523800679)) (node (lf 3506557) (lf 8560172043696106668064) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335443) (lf 6711083019) (lf 855785095276511268) (lf 1335443)) (node (lf 130303739125925) (lf 8265123215508996046876) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 8265123241897275113548) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 7010429357724455305228) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1712305) (lf 112156897542151) (lf 972885283463266352) (lf 1712305)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 17047486687) (lf 9372063008604333998182) (lf 17047486687) (lf 17047486687)) (node (lf 3178765) (lf 999900281742016524) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 109955995058200) (lf 999917878491463760) (lf 10477894764999764770828)) (node (lf 13624713411) (lf 136347495727158) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1103489671985922086) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359035) (lf 828759098391920660) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 105559827841088) (lf 128107668971721) (lf 128107668971721)) (node (lf 17047609574) (lf 7231790284410349322248) (lf 17047609574) (lf 17047609574)) (node (lf 3473761) (lf 6272640667264605274138) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 837764092583575563) (lf 999917875538673700) (lf 11074084997)) (node (lf 4228259887) (lf 94563771793452) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930377) (lf 136347495612500) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 46731190542357) (lf 136347495612427) (lf 999903583229689918) (lf 46731190542357)) (node (lf 1564735) (lf 900825483422728246) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 1103509461182251016) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 8191264172823892541452) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 1008908577555300376) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342661) (lf 900822185827434554) (lf 112713432342661) (lf 112713432342661)) (node (lf 860263) (lf 1103509463866605616) (lf 860263) (lf 860263)) (node (lf 3178821) (lf 8560181044298291658772) (lf 3178821) (lf 3178821))) (node (node (lf 3691372583) (lf 9150359765465805717532) (lf 3691372583) (lf 3691372583)) (node (lf 13758980291) (lf 1116998268758032448) (lf 13758980291) (lf 13758980291)) (node (lf 1007735) (lf 8560009900915381501960) (lf 1007735) (lf 1007735)) (node (lf 3342703) (lf 882806692369694746) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13490004101) (lf 5771804683) (lf 972885282792177702) (lf 13490004101)) (node (lf 12953460909) (lf 9150449846254446313516) (lf 12953460909) (lf 12953460909)) (node (lf 121510733373595) (lf 1144050653250650196) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388959) (lf 7231844329804901122060) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447049751) (lf 1117019159478976523) (lf 118761215950928) (lf 47832447049751)) (node (lf 17047216314) (lf 1035937872303685686) (lf 17047216314) (lf 17047216314)) (node (lf 15504007331) (lf 1044916485665652756) (lf 15504007331) (lf 15504007331)) (node (lf 3490077) (lf 118757188091924) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 1008916274136809496) (lf 6375858207) (lf 6375858207)) (node (lf 126457260597442) (lf 1035930175722405946) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080093896) (lf 118760410144836) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440973) (lf 118758396182550) (lf 3440973) (lf 3440973))) (node (node (lf 7046832165) (lf 864776895999770652) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082885) (lf 109957874352200) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 855785093397463048) (lf 2023635) (lf 2023635)) (node (lf 3424633) (lf 972874287273082912) (lf 3424633) (lf 3424633)))) (node (node (node (lf 95118293049477) (lf 918839882200645639) (lf 8191210146121038413866) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 9371864818334892130348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 9150593986731289870426) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 7010528436916257636364) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 1144000075715018776) (lf 7674737355146901635140) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 136347495596086) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 1103472079396962336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 972865490374623252) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 6711574552) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077006856) (lf 7527172407557188288576) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 893029) (lf 1103509466953613406) (lf 893029) (lf 893029)) (node (lf 3408215) (lf 936857579513495574) (lf 3408215) (lf 3408215))) (node (node (lf 26941055131685) (lf 918820091528314908) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1117002666804543560) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 8560172030501967134728) (lf 7986798647) (lf 7986798647)) (node (lf 3408255) (lf 8560226086891635212320) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p36546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136e3ca84da8f771e543de47938f761e4a374c7bb0dd11a063f586808e831fac3a046358ff218d23f7c7f70c691f5e3f786348fab1fd431a47cf8fe618d22e9c7d70ba51e963ea85d28d0b1f3c2e944db8f4a136a00bc685002d1a0e34180168d031a0400b467f8cfe005a948c29102ae091416752158152014490a528b829a4a2a92cc62f24b119563168654a34317ac8d0462b8bd618aa314c5eb0c51464e02491928c4717ac31146258bd61892313c5eb0c4d4a3e192835ca51b19cc325528b80ca029c08b80faa513138401247058e22050e3e487048283050c3248140a50f12dc0be472d896e127a186c7950e590c16186863d06091d663978758a50b1a7c365c7e90d954a0e0318207006601ba940c01f038d49fe05280e901c149f60488236a4f7008c1a446b1831606ca045c6b1011548869108072a4f30b8c0b652778e8a1a52344c04f00d21a2493447cd8f9a1cf439d82e8a4eb1d1c3aac7eb0ea9486e045921b01c549ce1bb8412a4df055c032926ea4e30b8c4ee526f815209ec917526d805201ca934c3f5009e0c64934526b809e49a61b883548d6b1ad40455267809e03b407146ab8d56022a3e8c7f10fa2174a377c08b0dde05ca909c0170116484c34046fd8f2a1bf23a1c7d90e8549960c682348e9f1cbc3a75221a442022a931c04524c3087492fc18d03591ab6356808aa4bb013c037805d24b71a6435141ed852207b292cc42708fe114a92bc47f1921495603381eca4a7095c1745251858a0b92927c7ff0e431fc4390524d8d7a1b9a925c76f0e5e1aa2924c31d06b9491e02480ce8d4f1bf43ca86a6a48b1f7c39a460d8c1a490e31a87dd0fe21fba920c7110deb1f2437a523f8846480a347c68f0ef1468e8d184a8a47b17bc306523b8ffe1e1e3f88786a3cb0974172471fa3ca1c7a3efc7e10fbd1ace359808aa4731e0c3d188048ee71fc43b9523784ce09d28f7c2e523de1c7a32ac5f90906195291ac26704e547ee13482cd052d1fee3fe87fb23f548ce13382970e3e1ff43ed860ca45b099c91646f98fd21be28cac03f23291bb63ec86eca4631b9c34cc7d90d3148be028808b2436039a916c27323a60a5a915c7fd0e3d1a863f586a0a29f174c31a914f0f9d48a63498654a44f44f43d346878ba61a1c3d346fb8fd61bea912c179061d488e0a68119011601c4910c6ab0fd21a7a01dc03b007a0522344c74f01161a2435a46af8d5e022a90fc08b06aa1abc3a4c7d90e91487690d808aa433486404546bd8fb21af290dc6bd0fb21aba90cc6b1230a038235cc7e90d711b463dd86d0a42f06a4634521582aa0382366c7eb0d991d163f48744a4271fac35652118dc605ba378c16d01161bbe90886e28d7f1afc3dd86ee8d0f1ff43e741b78d0e1bc20d7c1af003606da908c7e90d55483e0c581c6a41b062c0e447c78b6e1a3634687c6a41744fc3055209863a0d82903c01d004606b28d3c6530d271fec34987ed8fda18d28a0c5ef22811c76208854f234d1a46348871ca3a7474c38f4197832a065c2f451b1857611ec8d8520581b2070c7af5203886248063bc860f0d1f1a3c3f251ff82ce12a28fec07b07e5048607c8120a3f717bc8eb51c1a3821c7a8fcc7dd0e1b1fc4386468b8fbe1a2c39a82e4a3ef093c17251f5884210c28ecc635095647643f751f38f421a3c39c82e6a3e345dc01251ef8d261cc28f6c4a908421e748f5c775086147a62fd8654a3cf05ac17351e58d261cc417351e38e621c5e3fe8716a3c309748af51df838641a28eec4a723b71dcc8ecc7f10f35475e31686548e1f1c3c173868b0e6947563fd91d38ffa1c2a8e8c27522f318d48bc870ea39f104425351cd81b209fa8e5c265038609f23e9c7d30ba5472636d87758fc21dd28e3c6030cd1471604e830e8d8f1a3c36351c38f1a1e8c39347858ffa1e128e0c7fd0fb546fe0bc84d0a37b1a2c38d827ea37710ec8dcc7710efb1ff43be51b78db646d63f0870ea36711ec03d8177028d46c60ba807b028d46be30080d90879455e2eb9156a35b0aec32551ab8b1611cc1e083e8a35318b432885b50ff61ff43e051a78c16469625391a38fbe1f843ce51a18ce218928cfc5fb059209f28cec421085d466e00c8021068546660c7818d0561465e16a82aca32b0e940305193815e03228c8c3250789463e703836f1c0518ae33b862aa31b032400f81b2a3170ad4158472b8fd21caa8c4c675230f0ae432551858f761afa8c1c35f2303144428c85e8a2ff15fc8bec4f722f718d43d591798fc21fca8bbc18f032217a28bac603093545ce058842ca2e311dc1f746298c0a18a28b7c02101a145b623b83f2a2d710fc31551698bd618aa8b3c5eb0c06189a8b2c5610aba18142f4516388261d143f48766898b180c3038558897f131425f864a897312e4258864aa2c30c7c1ef83c4a2bf18d417287ef0fe21cca8aec58f0bb2456e23d82bd0c9545662ec91578576455623d864aa2a711448a8c6350f0a453e3fe87eca29b064c0fd514b8c1a13c48a4c7dd0f531fc43d45147841a451631a87050f921fd28a1c0810c7a18ec31c841902ee0fcc025814aa2831834329913f8fb644f63fe87faa27717cc3075139816a043289bc5f50c1d44d62c1825b0b7944ce318826905820a520e7c193039d44c6317847f084e1142897c58107ad44b612d85830419) (ReplayFast.packedGroup 6 0xf0423453358782219c468849708da177c33585d90b16192c150841925be4cce0bb84cca6630a8443b532580ca01a4992532780ca01a4238932511914c7609280c31161219e67c8866a63348ac36b531183ee15d267cc57f11ad3296393878d08a9219e98c84a300ca4c7499388c910ce223465288772622192c2f588df265e4c3c41b8107088a33e2997c6db0dc21f7c996c6350b7e183a988c06300ce4c4415a86dd10a2050c995c1a304213296318806500ce3292433c06500ce219c43b93298c6232963f6826724560a6a433d319263a4c9c464886700d20acc16a864b0cd617ac2ed88df232e235c45e84650be61514652860ca64f18bc032806922a24c9697f88b0a64307dc155531f80ca019c15b829910ed4c7698e9321106d4c7698e888d261e1b743708761263e23243178634a63b219c0328069263a21dc16a866b08fa4c94464847308ba116c4518cf7231a4c5a992c06500d218bc991d15108a94c86032806908ea11ec45888c911464bfc98b87610f154c76318886700ca01a4033931d05320afc33587d50fda11f43b0878508aa232498fd31708e6228a98ec7290c694c6e133829aa63315f498a93170b16228a98bc06900c64c5a98ac8d70eca1c242be806300ce16344289303834a0842433d3030afa180c46f85ed10ce21dc318930ba486183a433c60311be17b443393010db5219e98186470c8a15f445e860311be17b42f0806500d2018c433888d05aa465c98588c9020e20dc30787dd0e021d4c98a88510b1e228c98bc40f07b14c56323857d00ca018c033820f0246093c0b0830a90cf22f430188df10ce17842ef8069226e1f743c3913111924c3c41b810708d64c4e33182aca61f0194031930ca60722f430188df10ce1754032806900c6019c981888d226e1f7436c87210f0e44cc898887711924c443258475261d4c460328063056e4c3e41b930d82d2048a981c8bd0c06237c2f685e100ca4c0c464930ba4b24c043c4530390ce22f498188770566465c08388371162108430787dd0ee6030c21853098eea10bc983c33711ad4c0e032806704d24c0c14d530582c20c22981c72326031f7c307429d84d20b3414e52ff8846115a97ec2a705bd4bee00c81aca5f311cc23752f7863a0e0c1ae46e582da1b9403752f5809206ca979c6a10e8d4bc608e806ea5df13742b942cf847e0b8c359830d059d4bb61e7803500e54bae1e78035225d4ba623c814aa5cf00bc1b6835524ef49dc02e509fa14a0db484f51398b1e0fc2267c46322711326267863b09914b9603786e502dd4b8e0568129021548a6121818724514b8601a83d100e54b7e085810f016a11a296ec043019d4a2627192888a43113424c451f8a3e14842f452db86520c9c2f442fd86060bf432552d98f6a1e2422852d78846114296ad19903654b4e1c2835ea5a304640b652cf87f21aaa966d17904ed4b2e17c864aa59300a41bb83d100ba496c03852c78086032a962c58b0af14b0e8f182e4a4231ae490852c1857a052295fc225035d4af6148815701f54aee2cf84dd0af14ae61898352a56f05bc03886e58d421b9295ac321068d4ace332859ea563007c06752af805248a2956c26705294aae1e88070a5530e6c03052a79d6613fc76052a5804606ca951c2730e1a4a8639982e4a53f0e141ae529d8a2a0d92116c0e3230a1a0a115c22d0456192a179c2f30c954a6e08a80d0a5330c741b25297851a03ea0dad17703694a5627f929386260d52119c58d046108be1198647045d49fe2bf875ca4df0c741c28346a4db162c325526b8cca0b72933d17b09e94976054814d0d3e1a9436586e901f605b414682e105ad48ce18e8346a45b163411a522980de1a9c0f743238c6a1cec173432186460c842f4522182b21aaa90ac65b05b9459e33891668d271a4c32851fb8fde47a63d084a6a31b1d8c3f7516f81da48528b5c6210abd450600e916ea25f018c91047fd8c5a48a23fcc5f524651a261fe868883db019c0f647f7849249ba3fac06324b91fce024918c8fe3053c93f47eb829e499a3f4c3f724d51f86031926c8fb318c491647d78c6247ea3e9c04903591f2631691408f7f18b48f447bd8bd645aa02ec04f00b91166317845888ab18bc22a44518c5e114207dc06501f501ce031807283df019c0f740fd80ca03f2080c06502010d5602a835480df018c03743b980d20ee21a9c05506a50d6602a835886af01541ab40ff80ca03fa0e2c0530389039e02880e681c7014407140e580a20392070c05101c10ede03483b6877701a41dd407180c601c203ac06300e91ede207912e83e3019c0f843bd80d20ef2328c62d0ca10a56318829488af18bc22b44538c5e114a14ec63105390a6e318829a853318c414c42978c620a5a329c62d0ca5195e31686568f6b1f843e947ab8fc21ed23c0c7e10f011c6e3f0871a8d8b1f8436247a38fc21eaa3aec7f10fad1d4e3f8875c8e031fc438046d98fe21b6235bc7d90d6d1aae3f486aa8cff1fa433f473d8fd21d4a39dc73d0e751ca639e87288e2b1cf438a47098e7a1c2237bc73d0ded1b8639e86e08d931cf436447a18f461e823c6c7a30f191e0e3d187828ef31e8c3bc47638f461d8a36fc7a30dbd1ece3e487b68ec31f243b047ad8f921eb2342c7fd0d091e5e3fe87b28e5f1cbc3df47958e5e1e5a3b7c72f0edd)) (q (ReplayFast.packedGroup 6 0x503e23d83eea81b1d743ee9136a81716443294ee99dee3ba408c8e1ca8131f743869236a80f4fdc13a540589e2500e3d68710a803099405e8274a7ff099413a53fd9de2046470a5379a6f218d29fdd17924694fe63ee870d24694fde38a87e70c1d4fd62a484f0a7e7030413a93f1a7c24fb29f7c0c127db108c21851cd8c0247329f5c7130ef210c29f4c7130ef247d29f3c60101b202fc21e91b908614f9621893e384ea4f8638a877a8a1f143c2f453df8faa1a342da47c78f8e1f529eec7d527b71eb427753d98faa1a342dc44db8c621d7200bc4db002d46f68de8800a7871c549e153d784ce47429eac48108a54f4e014805d24b61f829e8c68f08614f3e08e81171c994f363da8800a7971a343ea51eba3d61f3a9e4d36f085d4f1e30587dd278b1ea43ae85c709e14f0e3f3860aa78318dc9dfc199033617a2969c31d25a54ef6054921aa77701a41ff86aaa773078c82d53b7854e042a9dac5f70ca54ece79683771e514ec610a93af831a07ea17ac2f505ad4eb62bf88d68ff71fec3ed53ab8846114a8a4c54509ee452430553a9809a4ad29d3c3cb079238829d2c25b22bd4e8e2db93a18d1a1f8a9cfd27706a54e7691d8452a73715ec2c583c4a7330a0c3135397813a023c71346a784021a9a9cac3771ef51a9e03786a724a94e4e29181c8a7231b443528070a71f1e843f7538da3224e2e2c58574a70b02cc089521b80a2486a9c0c04d03654d8e0268024a43b19cc33341ef84be0ae42c7807d0469060e11d818303fe07ba072c14f243a039299cc2a705ad4cd615381faa66346d439a531d859a44dc89f91d6a60b11ec042814a99f3237c18748e1857e4c1246fc09f09a1235e26a84f091a3142c464c7970f4d228e26a8684911b120c43bc65510cf12a441bc7a110091c7e33c864a81a702b408540cd81a6006406642a185421b7c031871f106e019498e42a1854223843168cf88e3f1c7c43b857d0542238431687ee8e3f1c7c43388c890ef235c99c88df0afe0a84470887711a211e433b85eb0c5a192c3ea8143266921de46b806900ca0a84470871f11924d2c3c2875b8c5a15fc3f6471f91ae15fc99c88df08ea1d6c2f588a30c9619e444682a111c218b403280670e3e21dc98ac2c5116318d439482988e3f4ce446f84750eb617ac451864b11ae15fc33c888d05422384316806300ce1f5438f814326611c7e083933911be11d43ad85eb1146192c33b88d10e3e01940318067270a21460fb8e3e8eb7019403382bd056e214443b826705361c940a1858326691c7e23a933911be17ac15088e100ca019c451864b0cf21d6c44681490296041c0b08877058a1c7c14c48a3a62a15f403480630b1622c446b475b88ea4ce446f82a111c2019403386770cf22344446938b10a202144518581262e1d6c9159381020e4d8a9c5d33911be19e444682a111c218b49c4c06300ce4e1e2c1825b228a083a9c2c47502624e0615093810782162c23785e32707167c2b9538185422384316806900c6228c9bfc581081e4df68c683d8a6f70c941af53798dc204929bbc58d0c950d2e13b85cf09e90d061a0801d06954dd63ea868d0b794dce18f8342a6e3099438a8272a6df1de43f7536d890212a299cd33911ae15fc15088e10c5a1d729b5c7730f5213bc2e6842e9163228c458833707b511662458458a6d310849b3c773085d4d9619791aaa6c721dc9b0c2c505314d7e0318067264d4d762c09316a6b70994164827ea6b31c8c8da9236a6af07dc8c5535582f20c2299bc473266d4d3e23a934ea6a71b7c3f753518f36129a9a7c10708d54d362d38650a697120422a53498fca183a9a3c06500d24bfc21191eb0f114cfe2f7860ea64b1f743074ca182d612b245ec40f0b020f62433c78d26490a8646b82a10ce6234465087dd0fca1e843a987a90fbe19c446f8867117a232423e857f0a8a129c3e793170812171c45191ab065e13ba433c867119222f645e87dd194122f6150867311a201943c392591179328615086711942237a984c409094d4c1e218842f016e0cbc0a583f302c210242564867854219c446f867311a219d4446863b0c7201a40318867083e22f445885f3260e228c1e093090db64c3c41b807b07de3af420b8440a6130a84338930111bd4c1e150867311a201a4031840f0b024c243af83d890cf0a8433988d10cea223431d806900c611a423583c11146103c2c083d90eca1d8437087d5261e18c499f42a190ce234498388c908e20a829a2c5810fdd4c1e31793070f1a33e667c87eea657018c033932aa6870ad43255341a48a0b9a99fc877020e20da99ac06300ce0aec15e888d26632144993c25b041d4c7e0a18724a60f219c4689327264a2324150c497266a228c15084690bb2177c2f1866b0cce219c468806900c6019c98385671d06024c04784cca60f0afc2c0886711a215e4325829f10ee18c498f42a1a66a228c2c088b110ce234424b93070cd6199c15f85650ade0a8446f85eb0c964cc498f533d81860492998c06500ce18c49988cf4a63f019403480630fde18d436f87630e520f6498f8409106e133499dc16102450a862c082a126731f74650c5510c1617cc45e42a1857e019403387210eba0a646508cf510ee0a8432553078b0201a403185ed0c06237c30787dd0ea64c1c1ed533590ce234424b9335266f) (q (ReplayFast.packedGroup 6 0x17cc900947caaa716344275551aa8215f40348063066e0f6c3af87610eea10bc2e487d4aa9f550432286390afa0194034806300ce163442288af0356084438386df0ec60f6420484cd02c205e4091882c915b55042be806900c6019c2c6884b119e06ac10887070ec60f6c19b88acaa9b125c424554b8bda181c30182a110a614ec30555498fbe182aaa3c1792891550eaa188ce912710fc44a833711254df6034806300ce451410785ab26f955163b083d8aa8355042c588a0aa87125c4635541aa861634aa055438afa019c03181ab04221c0c8da870904e6172c31a55418b16210a9fac1a927e954fe16a8668aa7b14e40d2858711ad54ee0f388d70f521bcaa9cc01f003206caa9bc57f09dd54d69cd8574aa6716f49d08610893b199424e55318ce619aaa97c04901a154b63b98430aa57151429d8b72aa5317f42f985f9193d549e2a3853d0a9e3262a92c37121fd53062a8853f1805463ea60918eaa47530470654cf97be030c4fb54c1a99e5302a90c5530aa22ffaa8fcc5b066e30caa8ed42b0b6d1a9e05a86a6aa37085492f520b8bde482c3285519862a0f241db551785be0b7415982b0aa2b14541af421f809a06c42b0821b043e186c260864b07ca1072908c0b508ce044a8b7c15501da48448b7551388ca1272a88c58b09c20efc2b9550f834606a44de550d83ee08c2a85c5930ca6200438d87ab04fa173c28548d189aa4eb42c988d0aa130c4c1fb83d1006a4b8489786a301ae1d241a9550780c200741ae55058b0a13baa81c265229d540623d814aa9ff108c21752b780624adaa7ec57f09ed53ee12e8172a71f4e3c25654f988ca0432260c4bd098153de0a7921a8983130432554f58f4212b2a79c2e9095a53c63d08738a9df057421c80e2a9db075c83350ffa1fe0ddc1bc9114a1ff43fc1bd9102827704ec32554eb8afe18d29b3c4210be6182c9b387dca9d311cc1f753498be610ec3c19348a9cf047403846b780ce061c34040c7818e1adc367528580724a1295bc11d256d37ee1b78dfaa9cb081c03954e38eaa0ee2a70c1d71c354b2e18092caa9bf1c5413c54dd9b3a3cac1b88f2ca9b7182ca6cd1f904e9535e0eb908ea9ab19ec32582fb0995534e8808379223153461b683732219533e1b8837322415336a0184f6a9971fec91e54c98c06188aa63c59d0cd153162e28274a9871f7438693fea983444c1bd91188e971d2c3a491850d5e002c07154bf8e221bd40f34dfb86d637eaa49d4931ba9488e0329222a97b1354277452d8e1a09e2294c52d0bba14a27cac14f1f1939861b690c89c9339247ca811b1cc1392608e81171c9152ee2f78650a9730f042b940e584f6092407254b78b1e02141f954b5856e0b6aa59c319076d4ef60aa93bca8131f746d9c70d04e5364e0d492349b0f50243084d859b0a36546c181191b2536166c28d87023636ca6c2c11d022e3612a58d4af1bc5468630191a0a9230adca48541d8b0e5072a57c37106ee4312a56c57f282952ae1b890d6a953030421a52a384ca4a8aa53c733294b097417452e786264b9aa51c1d103a6376aa50d3ad23d3500c13947cba3d21f2a824cdd32092403a895ce0720d2075c855511d9eb237240768fd4a2373d7c0768fdaa0930774824507381d236aa35fc6bf01da03bc76d46bf9dee03ac7a840e7838a1afc073507181da3fb2832d11b20e2419427d9072a23744ac88d84fd223944ae27f85072255527ea4d91d6a93b164c328549ba3d22012a4cc2c90f7e525e17294958e76201aa49c1d11bb94c1615e9304a92311d40838144a91f1c3413a47998f3246ba3ced1b50f39523616a948b85660c2aa44c4750c95521e7928d9b03b63c3aa42d3e1246d520e0eb81d320315206a219350a8ff129c3ccc77d0f3146e6210947d237246baa3ec0c123e951ee00d81c6a8f31a6c3a5837106a6002402e54718ade15c4292528582b2046c22792ab250a51c2a3bc47502954aa602092a8a8eb14749065473863e0f12a38c0a7023603f2369c2410d5d1a9e231811283db065c0e340078522080400380fb000a004435340078da61b4437e86a503da001c0375155856e4552a37c44f02011a9e11d86a6a8db01440ae86b2a8d70cb42f45469863e012c012546788ca4642a32c04b0691518e0bd84190999518615e814725d2517e0568112a8bb05dca24545ba8b623e40608a0aa8b702f4061897ea8b30acc32554578c0e199aa2ac5f10c15514e2a2923ca30f19ec8c343ad86ca0eb2a28c03d00c1513e2ae862286970cd41a584330b9a174427a940304e90d2e3bb877b0f5a1c541a5544d8b9e09daa25c5c30b8a4f92a24c4790999511e2a294470f5a13c42e085cf0c1647e413b54478e221f8c13b85c50c1551162bf81a904ee1c4438987ad0ef213c42e68430a88715fc2a39441866a4daaa1fc3c107e150f63b187aea877162403687d50ec20f72a1cc48108a150de8c687b6a86b0af42c78085046950ce2c381a504ae084aa18c2c905cd021e0238086a85f0c1c12785b6a85b373c827836d20a150ae3d187c4a853070c82d54278c0a19e431254258f9e46d413944ab88fa12aaa11c7710efa10f2a10c0bf23e9507e15f86689cfb081c73e541d834a13daa0dc40d0b69506626a914ea82f06948bf5415a71e12a2a09d13d0ca5504623e85910cd91e963d28779085d) (ReplayFast.packedGroup 6 0x194a983c47b0fba1f943b987a1260d56a633a8666ab4f18c49eb55a58ef21eba8fcd23723f248f2ad1d15125fd5686303852eaa8b14eca4e95451001515629d9454a3ab4754329559f8c1e56763ee870d0ee650faacdc5d108611c3e38793fea96f0b54a5b55998a8a490aacbc7dd0c2153163ae87cf0fba46d4a62860aab2b05a4093559389aa14cc2bf93dcab235324218558fa6de10caac6c7c30b69562e3108db6a93b17dca4e55899a5e16dc0e8850aa7674ecc6ce5587a36a09e2ac2c70b04e5560e2408483186d560606180c111fd55fe29687dcaaef108ca1c5523818655da8c7d18f2a4555f62458c6aaaf74dac3ee557981860304475557782d24ffc99882e8aaeb0ba4922860aa40710849015573803a06caab8c5d50c9555be12f8238a96f19d4a5b471f8bd61c7aab6d31b23a648d23fdc7fb0c1d55a62fe8684aacb0b145ba487789060b140b48876aac70cd48ce55618a5e149c2ab835ca407030c90148a38bfa228aaafc5570a4d480e2f99202aabb01341f95559867e0fcaa61d4c3226d555e3bd954d8e2a4ffaa6cc2650186536489b554ba68244daaa2c7df24794ed62c993b4aa8746d49ff5541835215248bf5525833e09e247bc0c1018623daa8dc62d0eba1f7491e55198c5a17bc985550d84ba4dd2a73c7dd0c1553960b3894ea9a7030ca68c43529934f8413c54b78ade19b2a50c0c302d23bfaa37c6030cd5518605680d0a8a706340d954479dfe3d0c2528f46a87f10c42e88274a6f3030c9bc5243a4861842a14c48324154fd62f9930aa7cf14cca5053ad88f25182003c23f000d4c762fd931ca73701341a447f98c621fe2468c53311a11b4e03186d2a71b1504a14537d8afe4fd29afc4092a494cbe2c6950ca64700cca7246b780a61ada6fdc3731bf54c7ea6894d2a62f0564a3752f188e650fa8e3c42127cd465e01892f088b3109c22c47f580521fd2449c47511254636026951aa1070fd4a8c4fc78062539a744c47b296d34be29993ac99ef0b243df47f180a21fc267ac2b3232d1ef633b87bc999719c4a6448ad8ce2471a449c10708d9207e083846b0bce0ac23b2c06500ce4c6a22ad1b704e90f6620784a6824755042be806900c6019c2c683d90c5e048c42488c7115606ac19b82110eca0f6a091c12307b233d4318862d08aa191c31c806900c6019c232881f1a5e332c744932f011e0244153830a8ecb1c243b2481faa8215f40838cf7265e4c5c45643d9824611f42be806500d24c8c2be918d0b1a048c22a847d2a82191431c857d00d2018c98b83db07b222b4204840d1d1205e4268881f112622bc42288ab11664df424b8545241622d2744c57d0c721914aa0812308aa018c03483db262e22b41ec8409081a1634744817b09a13a2640f8893105a22bc4228815116606ac05e944688ab55042be806900c63a242c684550c6a1f54384876126be0f6c98f955288ab15f4aa08e8908aa163484188ad00d2018c316862f271a0f6c7e388db066e22d27e3c4971f8e550a9c6c7650ec21c24ab1935f2a99420e98b87650dc21c24987935f104511562c68e892a8215f4034806308aa4d7caa990830faa1d841ed931f866e2112841c57d0c5e18c467a8849020e555a22ac47d2a8215f4032806900c61bfc383870902861e143b186352ac2115498b83db0c5a22b467a8cf7118e3f1e19b88aa99ef125c083887a99eb0194034806719ee15a467a4e8988fa55042be806500d2163484186ff0e0e050c3c2876308aa4c5c44388ad092e224444ac62d0fa9048e44a81231d1215f403280671f8e21b42c6826721064c7c14d4fc7a65e16347e3532f8eca1d84384955e9f8f550432286390afa01a4031931707b60f644568409098e207c43888452ac2050c9af4123aa82191431c857d00ca01a40318fc7271a0f6c1ec8409081a13342638161103e224c41688b3265e048a9c6c58d0c7215f403480670ebe1d943b087df0e12420c3ea956326be552c33385650ace34ba841c06300ce2104981888a9f8f1634aa086390afa018c03388ad081e4c5c3af87650ec21f7c3849563210655743334e898c8e1914744810708d611b42f3856905613a26aa0857d00d2018cab288ad0b1a3a2499987d52a8a15f47e387d4a66718b431788cc9f8f22b432286390812131caa0840d0afa01a403181430ec20f6c449881f2ab218b43e787df1f8d207e19b881e9f8f22bca2988b29d13191431c8e8908124cca744c63900ca01a403190830cce515c33685e10bba3a2415385691c96024c7e34e898542191c03180670af60ac49c695691d123a04283939b1cde55ae01181c8aad3191431c812b2acf024c2665565aa8218e42be840f262e1d7c3b287610fbe1c242c695652ace199c841c56700d2018c03385652106024c74155678afa018c033858d2abb552c107821104b606ac4454895aa8215f444a88ad262e1d943b087092ab955962be95638faa18b4aac555f8b1a557aab0c6310fa9557e2be87d50c62555aaaec6470c7215f43ea862d0c621634aab955905aa19b433585672ab71784155555980c6019c42a930311b5555e031806710ea4c0c41f5551849e0c2a44ac6450c722254aa7c4c7013a132a44ad5410afa553caa8881e8d1f1a3c89d481f80d2018c40f8895081a0cc41ec875f0eea467445d481f887e236440f88bb2aab)))) (q (q (ReplayFast.packedGroup 6 0x19dc21f97258aae188a9cec5f90916109c9ce8650ae4717e48d35721866a2f52b8fc337066a2f32b8ec283234158ce2119632ae37068ca045719963e02dc39f51e9a3d213c2b8bc10705595c562fc80d919ee48e691c843c8ff717bc3fd55bf8caa56fc400569f88fa5a7ab89c5f30bea2c0a3dac2650bf61ed2b88c7010e655c3e12c81e8ae1b12049ea923b0f7d5c2e9258412ae135a543ae965f09d6565a992c5f52649584e3009612ae0f4f842195705ad7a1c2ab09c0d92c252f3e19b8bceac27584c2294bcf866a2f3ab71d6e31995504ea0987c08eff09d43bf843c8f27022c3c9848ead831ec43d4873b0f860b94b6085b6accb599413957038bf2109c245939d23ad320658782c919015c060409500adff1e8c69755af84ca56bab6ec1ab2db95bf607b8144a88b1524a22486790ce475ab7dc5c308a54e3e207938eadf30304b7bc7cf23a21dd4acd56f384ba5bcab7ac0c129bd5bce2a485b6ade303ac7b255878902120c4c342118356561c108541d8356507410887090f611f363e685bc8e6f1cdc17256efa85616f2a40c411290153d60b594f4addb02540a5558da8865632b75d1e7266209d2b74c70d0d855b9e0e1850aa563006c9585613ac2610f2b72c53711ad5b8e139853128095b86060873eadbf06a4b6ec26527cd5b6e2079374adb346d4b3056798c0659e2b6bc47f09515b5696d8364ada70cdca7f96d1ab4a13da2ddc2590b754f8e06093e2ad9f10341eb56cd828a4b740a354d181825342b65c04d0359508e2109422a27f183c89f86528e6f1a3439b56c98b2211f4afb56c384b65b0ab63c799094d5b163038668ad874f648af96c18b220afc4565131ac2644c2980d3010f8a16d29d0d3a10b795816b028634ad7f09642db5533881e154412c95328f8f096c3e353d984b64f62b5ec78508a55aee3c4877529fd5ae6241949cad6f103c6a556b588fa0afca3756b3808e05228d7c42708fe46bab58c33127915abe16e82acad5b007c011842cabf70304afd56ab8f2e1f02b54c2570b6d296612c825d14b15a9e12b9498a34b103c8d256a58eba1ffc32b56a386624672b50c47d094d5a7e2c886668e7f09948e8467f8cfe1cfc19d569d88fa19aab4dc2650f9e46d4b34569982d60ba207dc0a701f548063b087768d070cc490094fe81f703ec3688682a34b46943075151a2a24eaab4bc145011e0522b4ad32d0e2a09cc2e585c526154f5621193d4ad27172c139569184b20832a85c5fb2a155a3e0dc82650bea09f2b46c25705c942be85781d120d95a2e8909005094a449ab44d67d05555a1e24191b8ad0b02748fe54d7a0ae535c6f45683a4b211fc9a85681acfa0ab2b3fc4a5215559f6135826d00494cb63f3932cacf7024c1f856798ce24e62b3bc6390cd159d615596738ada17a2b38c67505aa19aab37c483293652eab36c1750615525ea4b8652ac3b5874139566ba74648f2b34c1a304e5549605b9524accf03dc22b5587ab0e1c0ab32c7112cc71eb49be5661834657cab2fc62f2c4559763ae873305d1596eb2a8126acb301b4b2a8124acaf120c8ff514b835615142f7914a8eff1c343bf56138f021e22afbc6712bed52de15994b70cea584a8a5d23d22961f742e78db2a3d317148f456558db61b848da86350b9609d2b29d40311ad59362c3964caca3109c22855c38902570ab27c2c90ca9577e05e81652bbd51368da944cac9b06ac9b8564b89be17a2b24c48b090231b2b23c05b01e9591682a81d71bcd590e2f885f318ed55d60b49574ac831794155445584ca02f422a8124ac7f4a3c294563d82d250c2b1dc2c922bd58e68da95f28d171a2c3055637a34a48f2b1ac2c9254557e612795f8ac67109c61f56318f5a54f2b17c1a9254558b62108c66a3fb11ec8fe474d8f761d32b15c0c1086158a62c283372791589e19a842eac4b01341a3562388464f22992c2650fa24c92b10c33726d5587e2458c68ac3b098c155561b8182567ab0cc1692bbd585e19b958eac2b043416e82aeac270b54aad5611a7c610d2b07c1d11c2d58362418650ac1709942ff8684a3ef0afc8fb5609a80609e2b03c16905d1581639d9252ac0710849f593fe8d8b1cd436280f4ac03119c2f455fdabfa1fbaaffc0c111d95026a049136abdf0adc08395eeabfb1de4a3e55fba7c651f2afcc16105d157de3018666abeb06acaf9c26504e5207e23a82b7103d51ae195946aa9bf537c31a55f185661c7aaf7c46b2bdb176432555eb835601b41085371a6e218d2af4c0c32b3d579e13295daabcb500c13b55e38f5e1ec438a87792bba09daaf0c24f0461567ea25959eabbf0b2438755dd8ba210caabfc0c3289655faaedc19f04e557660d488d6abaf1c4c38a87790c6a1724219554d818655328f6c48323d957562419414aab7556c33555d3884e453a625caf70592312aae8d17b09e150261329408ab9f030c9a355cda39247d2ae5c6050a5d572691b827504ca2ae2ae3c16902ca2672abfd57f0c1d57162d184a6a9cb53944f255c38906318aae0c79b23fd56fe2f79300ab7b0ae438f55bb900e502aa37c67128dd56e6164954aab6f17f48a754f1a9e20ba29a8c78726a14c6e07b931aab3315fcacc55b5804200740675307a60e1842ad9c01f022556c61328276ab5f030413a55ad8bd619dc325523f818248faad5c5fb0592) (ReplayFast.packedGroup 6 0x75c0e9901ca02340440ee904a9b5b013c02880551b5960ce2528170b063013c11d808ab05f19143238146b05b008c00d82b72d1160ae2a28a2eb0531204a5d5827823a00c403785891f8d609623884790219608e3228649046960860d48a4ca377467421091ba852b0b341348294ac035804158581d8b1a07dc15782ab0bca02cca7c85789f2360847c8981cb0430474c0e4e3d823a045c71e4b37978a2cdc1668accb03f17fc0e19736a3df44cc16091eeadf75bec814909303a2416ab7dd6fb03be075482256fba03207648065431890244f43c296fb0ca13e4e19995049cbf5254a184e479c8e046c08b8e5e9c8f391c08e8f929ddb3bb47114ee59dca385a779ceeb02323be2776cefb02323bb2772cee502323bcac0ece5d022e390a7c8c11b1f2160662a89818b03706a40d18a42b033152429f8c98b02f160c9ba5815805a0172c09c02900dd604605480fcb01f0aec0a3580d88ca51cac05c2a725bd60267a283711e7d48c60a780ed2461601e0c998058a2e07227a5cf4b08723cfac01c44d021960069df81faafff18242b057fd847e1bbabfdc38124915fe618c83fd06a95fde014805cafeb160c2bf8a6aafe717cc56b57f180da245a14bc269052d38fe03380651c7d5fbe0748e1cafdb00fc0d94a29857a1634bae49e7945223ec0b589e6afd7151c4fc57e98cee1342bf3c193038d5f9601e80ce93d70c941b248ff91fe2eec4aa816713d523fe47f8a2d02ca268a47fc16b02d223fabf1c40707f6129abf0c05100a60a02befc471092e11aaa47c0c1291d29e62bf8a78a78f15fc8f4d3c70b8247a29e6d3cd23ad452e2c1914aafbb162c38f57db8b26235c91387a9285f0afc3e1942eafb32dac1668b14afaf0f0c2345227a76a489c697534d809a3d4a900c79b0ffe4d3425351c3a386114a3dbc7b724024672beac50709fa43628dec5fb237a1efabe9c57d0ae55f462c59154827704f409d4197832e072aab5d56b06c95f3e04a84d0af9b0ff418c8352833707ec0cd8572af6f5edc399558d882215fcac657cb8ee61d42be4d3e9246d5a7615f969caf8f06a49f357c589ba4c42be1c5f9237a1952a1bc581286d5f0608397bf8bce0ab2989c5e10bbe041c9a782b726255ef686a84ff20ad41c616097aa9edf3dbc8388deaaf77041c15b82acaf730ecc2b957b78e425eaabdac57f2a355ece1e092f8af6303e492c57af81864ffabd6d4b708d102ae05580a50861501e1329406af57099c14b57a98c624fd2bd3c421087548c60b6923100b95e961b69108af4703ac0748dbe8d0b18c41338684af43373c2838de2a7a34f44305573784d20b0413e558981b23d82990c2b52641200e26a857f0ffe200440187a90f561a34ac45735a62207dcb2053118b1a4c42468c5f711a1038e07480e2a273021489c554788ea5cdaa84c67b2a8d4cbe15a932ea5e3162c978439788ea5cd210fc397043d4866028950881cb014c072474b80a24862167c151059d0fb6028874a87d70fb432283ea81c7053c071579f86ee51e6017805ca73f03b4a3c8371230a1fac0098005273d5e7601f91f0af2b19cc2389794a7c751f413393e2af371ccc8f2472f8d6a1cbc2cd53a1a742183abccc0c3246d0d0e0258342a6834d043055407817a501aba2c53b2e895e5e21180bf086247240905795892e1332bc9c16909515e4624087beaadf01e4ab757838082018298fd31f1bfa5e0c70655298bde54a2bc7c2bb02f24ba248dc2c512355e360a58147015a491abc3d787178d5aee82681d31bbd5a0601281032d0155de24191faa0e75aecabb46bf8d7e36dc8398d9cae93099cba4578b83fe0b92bc4c1ad290541d60f592aca02718f40a54e7da0ea39f480955b3ab6607eaba4c2c5052d5cd60829748acff59fc7ef52ab806a4aaa97dc01f25f53d4e18f80249dff3d4c77f8da501da3b7a071c0a501c53d4eb9a8daf01de3d4ab9ac0e901d636f2195c32b078954a6a949734a6b717ec9ad53bd88724ef2bc3cb7d05822c9abc2c2c505cd5e0e1b58e02aed342f4b19d0e70c9e43aab16d6332c5a3122bafd75f2ed15e061628aacaeff00ac02e577d8b12084abb2c1a32ad9520ebb28dc529064032bbdc1a303c95dd61b7837b1bc55d96bba9764a1fb44a487e864f224d44fe2f7913eaed32ce41668aceab07560cbb45779a0ae409c0e98de8aeef0b148eb924f05315dd60ee81d11b9d5dce6f6909303ae416abb8c085281d5dbe16282c915655db61628294aed70b044a357699872122c6215587ab0e264c24589889337266cbb3c47f13215d9682294831bad5d8e02580ceaec32cb41668ac2aebf0b241628abcaebb11e4ad640b1815e02c42f4575b85061892b95c5ef2e5547b606091ecae875d0c82281db1bad44e623d9138aeb311d4234575784ce099455b5755a7f248f2a4cc25d29315d4e31090c8aea30b149da574f8386324aba6c5810c695d2e03c8146a75b05dc03c93acae9310ac23557478b024dd2ba2c5810c19590e305923d2c855d0e0ec81e31b9d5d062c0930aae7f163423c9186ae7b0af403c825f04695cee89e95aaae7353341395737820e11bab9ac5f718e95cce0d58aa6ae630b241725721866e5c82b97c497269d5cb6b5e87eca47317e491c8650ae5717e42fd8b0aae4f1814b935729adc2256ab09c4272c2559760b0965cae4f)) (q (ReplayFast.packedGroup 6 0x1b563329893085612821ddce17048638641258e2f0ade38941248e1f31e60a9c708828d31b2389c04480a3089e4c5c36a8759077a0eec18c93a731eb388c97b8e28b1e7385c11e8e1b0492387c1218e19003e07ec12f82d6ace71984b3958f18cce17742b958ef871e38a2c76c38b06b963ae1fd809f1c4d0c86661979f1c420c8402e836706e20dec7118e2d0a3a0d82c74c51513d545ae27c84ff1c5a0e948b558e7b18e386a1f6c3ed06a54a7e18e929ea9c7538c20958cf86d24ae294ac367074a0e6c71692951c41605626e856f0a4d55ae1c4836289bf10147174193838e385a0bfc43906ad036e0c98e1900ce062c70a8e0f31ce10e4715817f09f2330c02b956b09be389406d8e27013e633a26fc193032a137c01198152c9612842329516b02b1184a9a40db8632015401692690d121d1c06d8680aad7062c70a9815032638640c58e1500460d9471184391c5638a4332956b0e5a635405058e7832638640c58e15048e38bc11d8e1b302a55aa18ac3f5062a0ee2073c4b51c510036005800d01cd605628b8e2d302a360cc65c099012e632c71358158a2e0784716556b813e389cc7380971b06074c70b98152ad6388ac0ac09b1c26025c6c180ed029e019c027809f1c4e0dc49cf8439302a38ac34a86990d56636c1238e1f256638bac73c3f507ee38944f58e22b1cb0bbc93558e383c638b2c49c6650ade624c25058d18132389c04b8e1b07266342c70c4f90b3d637e10a8260b1bb054411f86aab1b7019c12286aeb1b308f404f8e1ab1ab199425a849ea6c70c849b158d18b6638b2b07d8d100aa0fd403480971c36634cb0798d50d5d635e15b92e8ac1f1d24be6960f1c5610e4707560fac1e63560a78e0eac1f634c02a806907ea1ab43aa86ab1c520e948ca8e152c1e388cc6a84a3255238842909082ac1f0d8c28e960eb1ab0fd43b392a91c424e9c1b48412b1a708ec11e82411c32385cc038e2eb1a30da4710804106ce0182c67c1dd1c3563360e88e14b19716cc70d40138d6a1ab43ac86cd077a004c08058c99c324ce470858c783ae360cc62c5ab0132389ac61c1dd1c2963069ac97aab17f0a7c15e81fa8a1f144c2874385870a5452b46c2bd00f2052aab2d68d266259a27c8cf911bfa0dc48834f9186d20db47034ee99f223ba25bdd565177d2cde59b8b7b05822c92c5ecb2117820b045bb5787af0e2b2c1668b34af0f0b241628ab895772cdc16482c515755dae48d976b12a9246e48d8930aebf5d7cbc358bba26e2c82564cac9059a2cca4f4cba3018627a2c5cd581130926dec5c80bd018226dac5cc90b01862392c5bc47b07d13cd69d38f349e8362dc7a083cf1c4d62de1e883c91c4962d69c9852300460d92c59c0a50e951ade35b86968693011c1a454e3a9c61da21a4c31f069149ee00d927ab163073c9068236b15f17ac1428d52aee7486c1f6974380260d4a0eac1d52052416c0e98dec83ab5d0c0ed81d51b895d0e80681e11b9d521e19583c5311217a2506c8fb01822832808d7432ee5246e48d891ca01702646e04f1b8bd20a8c2bc4f0f833e4cba6e6c2c505922ada6ccd4871b3236a40eb8f1a9b8702cc0854d999e1e07646cc4dc1a02237348058dc1202237348058dc2af030b24bc04bab96022d6c1608ba496c72d8c58682c11755373680881df03c207546e64dc183b23702af5c5852bd562b6133948ea9e305aca7884a8b1570aec06658a986e20da46ff58a786ea444ac52c34700465b2ac51c01b00460d1aaeec0c32bba4742c50c2c53095627e0cf94deacb701b4b2d589d881e12b2c4dc0c323a1470689b91c12265626623c928c9cbf397c67b589786f60de479a4f0f83b6078c7875895a6de47d29fec20304023c1a8adc58f22b54aee0cf822ea1ff160c9d24f8ba57615da778c53106e643fa771d3fd1dc5395e72b8f8b02363bc2805c1db03c607848054eed884e114a72cc11b1cb139267248eecb127127cc48c47108dd623e16687fcb11b04640b7588b85660abac20c60709ba6102a5fd4bf04ed6226011802104dd592e303964ab07f152cc1f5877857a61dac43c1f7056a49f49975883997e620c6b958859246030c473538183164e041d5588386e235a26d9cdb30b9e13cac40c465093106260c0818904e561fe2fa93c32be54a9602692a5068d61f60d481a3153945262bf9148a87b16141ee943d09ed61ee2e78272b0f3068c0d48a86a2ff15fc27b87b10e2a5a4c8bf587784be59b28f4c58723d161d60bc84ca8d0f1a1c277587397ba030c4fa587180fa08e21a4c3e3069161be2bf84d527b961b604d8238b0d715fc2c08c18b0d3030c4fd53418bea4d02919c0412465619e2a28bdeb0cb06ac4d358638182283ac30c8f3018625e24cdd5871336268ac2fc5fb0c5a0b348d3585d8b1a616e26e8574adcf17fcb735859a0b63dc413d90c0b0af4904bbd58558552133cb3a585389ba61462ce8574b09f0b0489982e503d65782c26c2c1309718c48af5849881a4dd297cc2d5060d034e06992f8a83f0b942c8941ea3d306ac8f45753aea6441aa73d36b29cd611e0f6852eb08b07cc8c558438b224f7ac20c59d0a4960fe0d491e8b07b18bc3e7583b87664bbac1cc40d0b7960de2ce95f6addf5bbc27b58358782224aa49c6070b3a149a825c47b08f211d460f5011a022524c6e55011a022) (q (ReplayFast.packedGroup 6 0x5fb2006c1bb1c5e003471183932a2a0074030400d837638bc04b8e1b31a6026471380951c26383c0a7805107ee38a41d2800d2fde5e0c8ca8e211c2a07c43578749030206dc8b58e1683e3019c70c81d1300e385a006c0991c4e0254709960f1c4a383c00681f1087238ac16780651c2253e4232849931ae044a167c0951c26383c04c8e27012e386cc698e29074a0fdc0a780510d5e1d240c09195319a385a0f8c0951c26383c04c8e27012e386cc698e29074a0fdc0a782cf03e25dca167c0971c36634c70780991c4e0fdc04a8e13029e38a41d2800f07da07c61b497831c4106ee04b98c51c3506de1fb8369252506061fb92a900c2388400d83690626072427c835482030c741c240e78b1a08e2051c1532775005604f8d831c36075c70b8d83241e630a006ccc30a22388c0808e11016602d4006840508060ff41fb8e2f1c563894713856b0bd2197c0739512801b383c1dd80a3001a005471781b70302389c9cb80991c26360c07694f683034a0470b8181002a38bc0db800d2502385c2888e231c1e01441dd8019029e4e7c3578d830e920b3a00ac00d0a22388c70781bb1c36027c71380151c264e7cc494015802a06ee94098c71c2d003670792811c2e00340a781819c2602543978d82802b026c70d400d801a06dc1de8e2e801b383c9408e17001a38740c08e1f1c520404708805107761ab437d81bb002a386c177933905ae3864146925503fa098200ac1d103ae07641868e14801b060470f8e29001a38ac2498e2f036e1994c708014830314447118e0f1c524a0470b80510776028c13d84931c5e06dc35786ad0e961d2400a83512502385c2888e231c1e01440518019037a1a0402c81f11b05005670783bb01461d2c02886af0dda1d249408e170a22388c0e298d9002a060471683551c2a016c8ca8d8289274a0470b85111c46383c02883bb0a0e0ef435787490dda631c0e28e1b002a027c1aa8e2706e2624a1dec5111c464a0470b85070b22003471581011c22019c03482a11c32389423284a10ae256821acc6650e590b4699c92fd0cea515a006c00d2502385a006ce0f001a09ec1688e1e801b144471183591c5e141c707815d08720eec051800d245d0b461688e1b06b211f470e82ef05ba57dc145435985a2386c0db83590136384a1acc2d11c36383c0ae85111c4610e41dd80a3243603b4c4942d19c1e05742888e2300a20eec00c81d71b06631c71781b70d6a1d3c167ce2903e34a5403041b780ce01a43fb8e18820314447118e0f00a20eec03281552502385c1688e1b03e213e40808e2b0872100c35a874f02fe0d641b383131c42075cbc18d8282030b3c70f81b71c5e03dc2888e2300420064332810107fa0ef47124101836e38bc1678e1f0cca383c0aa806500a20eec05186ad0d9a0b7c146810107c31134250430d9b06465471642cf85a2386c9408e171c1e09ec16742d1836e38bc9408e171c1e055403285111c460eec05180970136027c6c18e131c4e03b41fb8e1d277a1d2c715827b31ca387a0f8ce0f02aa0eec03280510d661ad43ca86ad0df64a0470b82d11c3a09ec70f81b71c5e03dc01080190daa38ac3dd8e19061a4a0470b81870a22388c7078439036e38bc0aa83bb0042330c326865b092a124c226844f1c4a0f142b281f1051a0b5c17882eb1c26192c25283e11c4d1eee2888e231c1e03dc0db8e2f05a24a0470b827b1c3e387436a8e2b087205541dd806500a21acc35a87950d5a1b3405187bb0c9a125422787f78ade38923ddc2df0ade0a3498b46d580420064332926b05be0bacb3e86d505611ace70792811c2e0b4413d8e1f036e38bc07b85111c46008400c840307fa38ac7128665077b15bc186c2df2cfa545a168ce1b2502385c2888e230f76386c1678e1f036e38bc707815500ca144471183bb014648bc21c92b31c550b3e0db8e2f2502385c707815500ca1444711805107764a4435686b30fee0b3c3aa830d087238647158e290ade389418c83bd089a128424c864d096e0b441718e12a523144471187bb87ee389c04c93a6836f4a0470b98e71c1e4a0470b81b71c3a09ec70f85111c4610140aa83bb00ca014435987bb0a0e0bbcc7982dc836f144471184051c1e05541dd806500a21ad43a786b3036e4a0470b850701461d2c0e298c7002a386c1aa805b31254a1e25a8498a307199425042cf8a22388c707806502aa028c1dd922f1c5210e471580510d660c3435686cd257a0a449488115059e0b849438e128a2363446c18e0f2502385c288814f1c261cbe04d94e08a23383c8c192811c2e387413d8e1f31a2360cc71939309f201441dd80210032330cc778e1b05de0b7416b864d0c0e59f40ed8e2d0a2214542f48e2f016a3844032872eb1df4e9cc68d8d100420d72c71c01931c6360cc688060b1c74e4c00f81c71c2e076c0eb8e2d1c361454c758e2ea72700841b2518380420d74c688d8331de385c8c18e1b1c520e3cc715183803e4e4c8c158efb1a2360c0ed98ef1c59460e70783bb01460084661809f012e026c7138d831c2603b40a780e10e96461403280030d36384402e80b3016a0d9c1bd91831c594e4ec7593931c5d63ce326859ab1b307640ed8e1b3127025c6c153a783ae360a1ddc01f038e0eea98bd3171c490eee70b82431c32092470f98f3054e092c71783bb1c56) (ReplayFast.packedGroup 6 0x7c2c62c3f7319d524e26e9492aa531934a94546388ee518a71fc0631c7d087e0c6821ea4330da490c5681856e5a02b84c62f2e114f662c193d8aac31814ab056d38b0a5b4aa0ec58728394c0e2c393028423161c10855338b0654caaf7c4752bdd518e33d9462b04706bc0d9818d304547c602491f0b0270804c0945119f22144488054b1a962434a29ac3a3073a3a221d8c4d50a6a0ec2a73c33729cd0f3621187ef2cbe1e341e68450b18710241d998b6aaf755ec30857458be25d12a79c16929e5624e12784090b79623e26a83bb0a6656946c1549f8906527ac3ac25d29e1601e241972cad3f1534300834f09aa070c28651558b1e455267ac75d08221e6c9ef969f094d19fe2f385df2ce2118c67a44d989aa136433f57ef849e036abf6c175061d5dc61c79514ae73120cc4752998a6a161c30651a381b25ce229bd1a322750ec629b919c875f0ec494c83aeaed7155ca1357479ffe18847f55739859a09a4be1572d82d2397a707c5811c1d5bf60b584a89007164c401949ca92b17e41629251292a475a67cc67b08f20aec67c56e988ee4a32b58c0f92e594e8e9d1860aa37f11e48df5691816e5bf2b42c47930e9583e2c79342ac131354b73554b8b061f3aa9ec2c1052e045caa54537ab4a13ba284c4d50a6e1422288c5112225549e24b95f6aa3b160cb4852f583224bd221ac0c30869545e02698a4aa2714fc4fc550583564f9aa01c4f12806502a99cd3390c8a18ecc78533988da11a496f85df0bc659c433793390af5451603691450425384e12c8e1281a71674977857b0b1a4532065c3c101a610ac065804b00864bc2a09d4130b69137e2c984dea9c3012c1a354b9b1124b6aa5ac25d0e664942a3ac1c3285703641404e2381b2388a0cec1f90339505616a859d1159502e133827691af582446b53bdac1234ba9ddc1a92c124df29d3cfd91eba03b46e7539f8c36192a9cbc0bd0e7d4e4e08b9414a723478c13e53558bea18329a9c2d522d54cd620797468f9b05a43e6531783524a7a97cc67505664be297ec7c50f565b9a95ec5bd0d1a1c4294fc7d50c6a1eb438a929ea56b161c0d593c4a53f61ec27845c189a61704a058574a53b0d542f197b2a52b0b1432a52938a8e15146025255873e107224ec665093a495433292918942041c16f528187ee4e7a935c14f02dd49560a3980f2969127623a8479093948be05e80c113bd174e26a85fd0ba546361339738a30b145c0e6516b8cea0c2483bc09b060d405e02595b5068d371e03582011cf900ce0148033006a371a809d2db06b9283650680c3017a260276ec047256939b633d94589c5f181c3354e2d85ae19aa5c6c2c1059a2e321e6c3c9079a47ea715c14700860512714c049008a0522713c58d2b7904869a981209c4b02b40864e23817a03c4b7493fe958b5dbc5624e21aa4e530270fc58b297107c62ea81f09c3b008c0fd491b8352246c13c4e1b89c60d5270cc03502324e4407e4e17854e1a9a70ac03f00c1384e2a485830b265474a9e4e118b1a07dc15a82369c1f103c2da4e038b02546a6c1c3372a09330e0b2832298fb0af40a2491ba80613ca3fbc57f307d1cde39b85b68fd3163c11782390c9215bc1f747bb8b025ac23a5c0bf23d51cbe06080bd140d1bee54f840f14f902260448e951cda07fc74346ed80a2015476e46d5882a45b235acf6b1e5a03ac6f346b38b0215fc610468198ca120c63e451b8cf60aec9aa45119f220ddc70144df8afe14cc26a85b5285613ba24ac0c3290a10d2105c20b0e0a09ca249c6070bbe0ef624f93368777108419b842e870b16340fb857886ab0f049624321ad0a02749a683ee861b18bc8a841c58b1e5dc20cac3f902be1aaa0c9c0cd0d7d038648d976b05920b3449940db85760c2a044c08920ee080c80e4089840e080480b40158c76404a008c2b701025a02006c58b25dd002e15393b7266a044c23a968c801300240068d830016385c11e82490486074c70d8e1f1c32385470e82ef31bd002e00480890016387c11f80e11c35002e00480890021002600a8e1b001a360c0eb8e17002a386c004800d1b06002cc61401580120054711809f31d6389c71783f501b6389470b832531b24a7471640db802a388c1fd98b51c5d005600683f7002a389a005c18b001a360c0e4800b1c36078c71694750a2e137c711400b813e63ac7138e2f07ee148c71140098016002470b80119c1e00346c181c7039a483c70a81dd03c2386c716809f013614747138e131c46036c9cf40098016383c0068d83009e075cc6c8e1b1c5a387404f809b05de389c70980ed029e064c35586af0d2a1d24bcf80111c420024002874b03861fa494f8e228327019c03298c8802300346c1979f00ba38841b898f48017383c0068d83009e387c0ad80111c36027c04d8e271c2603b40c98e1704f6076c0e98e2d001638520c9c0111c36387c070c00d1b06483c70a802d039a383c04d8e1301da027c713815b009e07840e397e71c5a065470c851b31b61a641904011801a360c0ee81d7002238540c58e16802300346c181d70325002e00586ab0d5e1d2c34a86ed000a0044bcf805d038a38841b884f925a6388a005c09f1c4e383c0068d8300ce002c70c80e1231a4614710869b2f3d0b3e3a481b683e3163c8c341bbafce483c11b400d801a632c71641818316))))) (q (q (q (ReplayFast.packedGroup 6 0x9241fb806902ae004acbfc4730b165162717d98f05aa38bca63c6752603181ca634e2f9c4214c42218cca9aeb14fc2a48bfc99df663c16a86751c5e35d498097ad19dd4c06a37862f17ea14ec5f94d75b31e0b54a37862f2602102467797ad2a122f6c5fa89f3018665fa677d98f05aa19d4a378e2f06c60accaad81cf088235d46ac8d271ace33bc21c827b15ad4c06cc782d50cea19b42c89995260259c42ef82d528de52dc2348473088210746b85301a8de16fc319862f26016656cc782d50cea19b42c8946f0b7e18cc31797ad26034c045fa57adace2177c23897aca8af1674a2b5993818647d43bd8715034609da97ed2fd1c1d456623983c10b164cdc23691590856042a265c4970ce6132a6aec3371ab9664623a9376b31f18c42e58935167e57ec59e51f3a3e612b2cc6c81f269e07ccc9f598b89ba16742ba863928ad66262ae8ccaa2a718bc8a95987854e043acc2c43925e5660e04f922cb30313742c6857b229a572abedc5332fb50ce61898338b2ff16fc2e493d0b2fb15148f450eba1aa415c28390eaa44b19ec15d9224b2f70f64707997988fa1644ad44f6183ae3d82942c1d1195d36de6db8deb094a379a6c4cd9d1b6a36246f08de5250a37aaa85c1c30a7e542acbbc58d0ae965d6317860cb2e707dcca199718bca0e12cb7d5a52a6d1dfe06c82650efd5bc6b788f22b2d702a4cb5596d889a0f12cb5c44d01f965a621c8f5eb2cf0994afd578b85825e2c89959658f521c34c3d937cb2c715fc2a2860cb1f70994c7d59618c5e4c5acafc2650c5e4742cacc2bd32b165762bf995b8c6a171c27a5959810a163c11c59578eee4f6e2bf853327b55b1633996c4a9cf1614a73468f8d1e4672caac4d52d8213c29edc4d527b54d969b2919ca8271644a0959538c0a189aca8c32f329f10248d555a189ba1674ad044d99c3e178c99b44d789ae1362ca6c4d50a6613baba5c1752e95652e0fc82b0ad67012cb5957a58b1a07dc9ab82af0bb61794325921526214d7e2f482a930014d4e1599352a22b4d7c70497a5222962a6c008578a6bf4d7cc548e04b2934064310901ab28f575c13a85cb0ba2563ab55d6ab0b6d506e2c0941a9dfb0f2c3f04ee3aa0211ec32383f29c7738ec7714e639cc6046c08c8efc9cc7002408b8e62945b287c50a848b145942ce2d385b32165629e2bf8e5781f24ca271dce57023a045c71d57739aa654862a49520870f07fc733431d863a0e1c1ae511986d6629a1f6d10d22320da4890400faee6003c1f64ff1829e056c7f84e4b80c601a4725594588c20caab81c0f92e05650e15a82aa8d771aec3a0833aa4970fd41e58413249601ca90fc31300aa101490f59419ed665047b1593f885664faca0c5ab1ee564fe2148024b27b43ac2d5908e8dab163c36a5891b1221282c9dc5a9211964e62c0840f0b721644afb847d07b164de317986eb26b01140d94f0f849e3c3ac99c07d1c213e56316863116f93d3e1a78e489e9b3d340a681551e9d3d367ca8f4cb263163427181f50ae948b615a81f7245964be06194dea5e7631497992e0a4430194910592d8aba156c1c791669b870a946e1592b97a6303c19a8c2c89e713540d484f2ac3f587c64853f9a7f2182ac94c2d505660aaac93c62d26e164960d593fa947329944838a391c4626cac91d0f12faa416a9fed3fd0011648689185a92155647e64f85331939647616c90bab23705040a5847502256466130908c8d630134358591780ce08ec3575915abae09d2740c06700c63a0293ad4b324ea5f32c89c67505aa036a920d24103d164462f085e50a4d5f2ebe58c2f0b122a8abe5c5870b0a29f2b29c1a91b2614e4b29437da33a5f2c1be590f88125e52c86c2bd056a27643188a31321715fcc805909835215248c659078b021fb2c82c3c10019640e809852e89e714e427957b781ee5edac80c549262d4e469c882e6b03f15fca0c579782ce5e5a961c2c12586607ac7fd3ff23a641c2ac6c5472b1963f60609000ac5f0974b1758fb8bea536ac7cc40f0b794aee03592ba96935e045a458f7876663d62ce92eea48b0b1492258f38f361ccc0b591e72d3a12a2bdbd7b705cd49161739245247962e62c0857f18615606ac098b9017a2842c78c1eb30b963be2bf85811699618eb8994daae0b15fc98b526f81f25c1491b51c3a3860a5a5adc9c101862ac24edc9db01862d6a7bac04d24dd055e0ab81551ee91cbe39780c312f552161e583f5225d4006a4293ec9fc73f8c05e98629fc7260c06188fc9e03164c7074ef5817a1d2c2e891d09b2b3c046ca81e31de93d5678097a31ea93f767f18fdd0b5240027f1c5b30b4e3f8ac75c0c327ad639e11781cf1b81639604c83f2a9e71044a7958e3b1c2274c06088e8b1c3030c05e89388e1f05a4061870eaa87550c36d58df96ae5ebc4eb58d99e4e3f940748f68b1af1e7491b58d38afe25c2c68c5710bd1633e124824520855e1608b9784a7c34f8413b58bd98b257a45195787af0e62f2c66c427091610eac65c2cd0ca9632616687beb18f5cac3008b26b11b0534c4656a98b065aa2069c4dd01a558862c2962082ff100c0bf560d8bf25832c54c36f3151607615a981cacdb0aecb36583180ce60c2ab7c2bb2add1ed631687b4800f055c00353b983ae4ee2a59c3fd29650c561e48314ad0b19ecb4241f188ee) (ReplayFast.packedGroup 6 0x29845e88bd30be24a623a6c65b15b61d346bec6070b3a59dcc7a474d8b02004c7108d5d0e9a357e5f18be114db17c4306474d866e29b22cdc74d0b3529b6009959322fa06ac5364cfdb26e2d1256dc1eb1abe33f46af858d31ea004c6b7858d31ea07ac56d4d5f8b1a63d47108d5f1aa32f545e88bd30afe35426afc58d31ea004c6af8d6f97e22f6c5f9971f2b25357e2c698f51ade16042ac8e210682357c6ae4d6f8026643415e974513f1357e2c698f50026357c6b0cbe31aa22f826afc58d066e35845f5864b0cb215cc269917b1b0535762c08d599c422ffc5fe8d518be222c2678c3c9308522c6009860c8cb707ac15f865b116217ac30198010b1a63d46788cfd979a2cecc538bd099e3160467e8bf119e22f6a67ec58119d62fbc678c33700261fb4ac9922b255a2d12675c5811cae2d0a458c65b057e07ac00988b119e207ec0cc8d5119fa33aa6a8d64b0c7e63d267ec1fb09c606642c08341002638842ac8cfd0ae618fcc0085ed0cc62fac3dc8d5115aa2cf45ef8be117b209a426a95d29aa3004c19b974517f933f6332967319fa35bc2278d7e99e30afc45880130b1a63d456d8ceb97e22f6c5f983372b252b6e2c08adb17df395c59e4adb8b02004c21180c32c2e38845ff8bfd0be22b6a458c013179a2cec5e880f90afe22c232dc3410cb618fc323858d300217b43038603098a198c7108bef13e627bc4fb89ed066e2faa5f7c0132d2e02dc5f78a6117a259345694bef9c42004c5f78bf117b62fccb8f986e97df38841a0801317d62fbc5ef8a632c9a2b525f7c423066e2b6a5f5d10f220a113c7e24adba7a22ffa32dc3410cb607ec0cd81990cca1674b3985eb15b5196e15f81eb002607d432d85eb0ce2192cc5f89d113da4ab45a0d22b320d196e1a0865b0bae15cc332859d15b738842ac8d6f19fa35fc6b0844f17e25c7c5ed465b83ea0afc0f58adb0cb64bbc0098b41179a2f5459d8bc917a62f4421182670be2607a5a0c0130b021fb491592ad16862cf45a09709168d2b6e009864b317e64344fb89f10afe4fd251cc2b52f4927d60fb964107091c3e15b97c12a8d0b3e16782a72f650b3e2c583c106aa15dc26e92b2853f4cdcc1a85e312c5004e31680130b962f945f795fb12cd055e15b948880271c3c0ab849708fa0b3c009998f0c6633ac14f88ad303a16745f58b8113de2f7c5ee8a6317c25e4c29981ab278a1e6a483c7c32d510a7e675870f02ae125c23e82cf0ce217accc782bf0cca530414f8907068210744fa8adb13ee28e44f64adb8b92030c67849f58c662fdc4fa8adb179e61ccaeb97ae99d7055c3878497331e0b3c33885eb2fa210745f58bdd1792103c2218d7099a322b42b382ae97d7055c3878497059e172c31985c717d6110c0d496e297d7172c5f495fb12c128e62078d5c9367180c3388443289d258e23983c106aa602c236490793de2f745e48169081e47ca387c2cf28de530415f998f02ae19c440f9837120e258c5f08bf915be1c3c4fc4963859e5304afb859112c62b545ef85330491258e167998f02ae19c440f85cb0b923544cc785cb13e227dc51c93e7311e26cc0cf993313d9241e167998f02ae19c440f98370b9633444838beb2bf6258a668c0cd17b227bc56a8959017a03646684907b31e055c1678671103e11c4afb85eb0026172c2e48ceb0aca4d0c4838a391aa3030c9f24cebb31e055c1678671103e51bc6ab84710026172c2368385301603dc4838355147254143198bd128b6596251cc5cb13ee28e49f347b997c65c845ff42cf9aa211040ab862d274613e430384dd0b3a387c6be8341083a357c6b883fb19d619a46ac8639049a4bbc2cd928f0f720b3c6b353a39c4215646bc5339b27e5f5c0124d5788e2125c2f185dd08d215ac6b64d518026055c339849728ae0a1471085591aa9224e2b3866c903f224caf78569103d28e60d589f6920f29444838a3902ca26ca064c26d019133ae009828529820afc0ab86331a9e4ce4996873b0e2a0b9c0b093a31aae3544220847119d65aac21c8d47251e0d742148468ad572b5c4f897af17b1355ea6082bf0c664cb439d82e51946055ccc7865d0cca125c6ab85ab1a960a7c20e53a3b31e172ca4880b704e94ce66a794c102ae663cb5593a32672207c44984410ade35b299ccd5117da055c67584391a8e4a3c99c859d06c55aae6518157331e19743328497053e2fec5ea841d2d6d5546c348be2a983004c2e585c7298209cc38887ad26fa2e1aa60c1a9170d4e8ecc78ae1057e172c2ee866117da4c44537825b05ca1cd438d91cd12c948762ce97c49c5f09846994d6d892e487239bc25d0e6d356e239926c99f7360cad283ba99e310c48ed9792853f11cc1e0858b0aee0a7c3254cef896e57da124c6330b8e0974b5596e682af18bc2e58be717b657ec4ae4013b31e16fc319862f0cea0acc16a8cef0026125c0ab8bf5049219a42c8859d17e614ec9d1817b2aa109266778013092e055c317998f0bc2181cc948ad917e6073ca60855f038634aa009c013093233ba0abc62f331e50545f981cd15b2070c29f855d1a55004e677998f05aa0acc33a867f1c5e4d4c14485eb282a180c456997f032e107400982af08ba389c2ae81af1ab633c468a8d2b04f6606a009c3630c6218bc2b7954730aa110c6b88d271ace35b467d8d5900a6)) (q (ReplayFast.packedGroup 6 0x2fec5f684210eba4f243cd832f329e129a5f3cae104d219d45f1801317da1084300981f28ae300a5edc58f23112f2e982809d1d112e2e5c5857f00261fb49158ae120e244cc07b81eb25392d1617281eb049e50d2531c20d13db004cacc47f9841a27b410687f90afe004c5ea87cf0eea0eec5f647f9802615142bf93550f9e1dd456983bb15ad08360908a6308e61fe44ae820d0afa5fd48c483c131ea110471085591aed1fe65318bff17be04843fc8bf72bd227dc106857d2fea0af404283c131ea2fa47108421260d1fe65ec82670242298c5ef8013167a626c4fb8673092e2ffc5c3847315ba1fe4a2b8e208ff30b042fa826729b61fe43459341016e03dc12d816118fa29aa59ec673092e11ccbfa83c11aae4cdc23683550bbe4574c05953094c72f442c0820d97fe004c1064a4b8b1e56f24aec49728c524d619b857f26d61e6c3e183d92d92383a48fc40f220d23b60d484d504ca582cac2474d8e324732123c2bd010a44e40a483b32ccd08369fa8be88243091c5e5874d041a2cf45ef89590afe2f6c0098121324a298a090c6710bd6004c15c858f22b65ba44f78bdd017a059c090420d923e091c106893511da299c4ae8267018206ac13b87110f5a050c6978bf326fa547426981eb13e7162cc2848ed8846091c5e5874d123e0834bfa88ed13a30aec23d97dc926b25849f18be8841b5fd45a18a4b0b1624d406081ab277609e49de84d30e222d1412c81430b3a08340f58574923f1d345e586710bd6091c00982b90b1e456cb7489d117ce15fc48f98eb13e5247e33885eb22b615fc21188ed923e004c47680c123d52f9e5f889f717ee5e5c4b0491f8846004c3a58be7123d27462f5867122b6004c5a189d10afe626c1328aac8e9b1d34530c9f917bd1d365e582470e9a29842a48bee97f31c3412d92a097df17ac3388bf117de456c0098b8714d62b7416090fe94c315245a1474d9796091c5ec8bf90e9a2fc45c28a67035615fc00987c70faa16442c58a608e9b108c3a697f5002618d438a8d9297d7162cc7a474dafea004c5c38a6b0e9a1f1c3f683b30b2248ac45682bf17d64ab25fcc5eb0ce2004c8ad8bf917e227cc2bf98ea97cf03e43f696b124562f9a5fcc5eb0ce2456c4fc8bef970e533c4fb80f931fe2b725f5c1eb0b1615da5f3d6b5052d2f66009990b16852f4e15f90fe97972b6ca908bca979b15145a14bcb96762f260099704967f15fc0099355116315fcbf988b096772fc45ff8add0bea48fc4b04adb93da2f7a530c1430f5a15fc89684f103d6134c2ba49ed8fee2f8a1ebc58f010a08da1dac01326a90ec62a28ae0865b097cbf6432b8b4e0f5a123c24706560cb41d88bd117a615fc2998013262d0ec64f68581048e0cac19683b1066e0ed45f9994d0f5e1de41dd8be6876b0ed41d8c581048e0cac19680f717e2004c3f691512cbe1e1423e92ff2bee35d4678432d8c0617acc1b84dd0d4e4e142f4432b94c238846a88e210b0235842c08d5d066e004c675962317e5091e12385d90bbe178c2f3832d06560ec42ce98f501a6660496d956094db2b4cb70895693db2f7c2c089ec865b0cb4530c5610d0d228eb1095968d0f6104a49919101a50cb60098e21114638842c08d61048e160420f8d5d066e004c9e44247848e191419683b109ba63d48c8868687630ec45e889f98afe27b21d8c58107622f7c4f6c01332010ec61d883370b0227b45f9994d0f5e1de48ce8be693db0ec41dac3370b02597a1d8cb4317e263f44b0432d848e1904322832d0c0e13742ce98f52322611a196c0131c42228c71082470b0235842c085591c420d040098d5d066e3f141da8337076203e4675832c876b564c5f9432d93f211e420e8bf9081e4422123c247076a180c196474d8f8e5b248a946878bd6180c2ce81ed2b950cb61e2832d0bd6521a1dac24723220ed45ea8bd10a8a15fc45885f10d0e2f4a1dac24723220ed4343c5613081196e15c830e876b004c6b78e210b02004c6af85811aba0cdcb2f42478cb60a4c1238671076a1a1c5308bd317a2160c4f64687852619c41da80131ade160414986870e9a298c5f089ed802658c43ea474d8b020cdc00996228d0f16045ef859b92c2004cb708adc8a0b15748d043b58bd6004c2c685790c96134c15e83b5179a2cec5e48bd117a62f2c211857f04ce17f4a0c43b58b020ed45f88bdb17ce5c7c2108504876b160400983b50b362cf45f08bd9320e099c21395688b37108c19b8505802633ac4fc80c32b1d0ed60098b4317be2ff45f4842304ce56da123c65b0526004c3a68e21048e2f545308bd30b0629b2123c2930682004c1238d6e852713742ce857a848f16040098e210ab235746af864d0026108c19b908117d63f1488283b507620a4414990f70cca15ec88884d309c2091c343835f220614142cd97f887630cdc5a38b4507622cfa3a6c0130b1a63d42bb8e210e9a228e5ea8bd117a617c42bf860c8e9b004c6b785810ab238841a080131ab2357c19b908117d63f1433290f7052233f232dc1eb0cb635f43a685eb0ce2180c456946f277e159c2b6847d03f6192c2f482bd04c6228c5e68b3b17a2629c4f648a3802635bc2c08adb11462fbc211833719d6004cb588b4499d7004cac948a3802627c44f789f9320e10844514adb99d627da3a6c65b1afa004c56d874d17aa) (q (ReplayFast.packedGroup 6 0x93c5c24bfda6d21ffa5f6cf6b01da379a5c2c231326a08d25c1c3e91dba0fba594d2b704252b8e2c49144955b48d4998925094a31604c1e49fd890647d43b992008b43120c2d049f5847e06522d0d2010b421d722d6c62d234d16862d685a12cdd22c621080c30f934f84218468b8b0654622d7c2b52e690ec6a9083b08b4b0244912459b85de4cba1d8c12116521f741d8801324fd0ed614490e88763548456e83b50b360ec40908b290fba1c342d2966114d5169656e82650bde536ca6784598b1a07dcb9e43b582421fdc60043b18b360ec422c868b076a15141da801313ee2e1c5ef82652f5e626c38685af0e665cc21dac3b50b4a2e1a345c121002630044fe857f04ca626c5f245a5859248f43e487e70b22164c39d8bfd2e625f1412d8a6a88b31a2c2a2868b155a0ec4090859b247a22c43ee87870b4a2e148a58a5115c60afc15b81f713ea0abc1d980f708b22e0a2d2c0130b4922c608382b7247a22c48a58a5115c60afc5c4c1f7055d2b8e91e87db227a1f249da85912f8a2e22458c7db227a041c15b8cf708fa4d3c2f396ae8d172ab41d88b870592004c57185a5859217d43e493550b4a1a2a1dac57f07690ec656e83b111612f8e07c842723852f5615e808508f6051a5a4c0d92f852d1e24087fc95c3036424591bc92cb045c3eb47b981f235422e0c67b02f2036a2cdc12112ca30145ff8ae1168e15fc13485c12aa22fb4c2f87150e5216442c98277052a300cc78859a8b832b840908c0517fe15fc5f185c117ea11d45f6872917a917060908c05059a09a42fd8be30026108cb2f914f0eba1fb43dc87ff24560a542c581eb0b812596090896517ca2f7cc3397b492cb25942a28aad2f6a25964b28aad15ba0b345a4801315c52d268fc80c112c12b8ea0685a1227d2ab6090801318022b8c5a48d5892cb004c5a18aad12ca35662bf935497db004c31a4bd5859a17ec3eb829501ee07ac2bf80130ffa1fbc23e877908d62fb42f183bb06aa2f526a8c7ed24561f5a67cc4dd27152e360bc8cf8848f11ec1234b4982424a4c6004b298c1648f42fa8ae2957f2d2455f8b49171a2ca25a4cb4905825e04571420d841a4bba67ec1671c4533c615f968e99d703647b84cd18c8a08e2661c6070b3a19ba114c5810afe2f42110c2d504520884c89812b31152fee227927497e713549dd4bcd979a2fae5f583cb07923a625f5d0c707a23a6a5e6ce9d21ba0f3c8644b3f8226052259dc289061d2b6e089980e95ab624c7444a6f9d4200a49144a61abe64ffc0cf80b714c129b60d5918c8eff18043bf4a6387822faa530d3052bf265621ebc2bd07ad27ee00a8e2c93db49f41184965979a2d1a4a4d8892025247e2f185e73205166e0d58a6e889751740bb809325d1048622589490242166c5ef8ad5035209949f3941517c11fe606195fe8b37166c09089490896110ca0a99888b3704844a482d5089651bc45686030bd60acc4fc859b099e16746689989095e1c7a225c44b15b51f1e24c9670889704844a4844b123e004c3fc87c717da25944fd857f0e9710843a5491f85aa0acc33a858b02ea59b404f807b23fa405ca80444b94c2112c48f87c793da1f1a267c4cf021a09b4b3a4a6194c204844a4851b14c62b84aa882652889298e5309521167d146e16a82890a3529860908949167627e624b97ac93e303647bd49b38b0e26ca4a4ca61002627e45c3857f129227e45c389f10ce217ac09080132fa22dfc19b954093f327e45318a6d0242004c5fb89f7299e05a45f986db0f9e049cbfa806b245a093ca918adc97e71dd48fa8be897df05a4a524ad7a99251f2536ca6313e227e433885eb0242533c536857d0b025fd49a1847717a129b600987cf236a4ffc56e4a6393e2166c4fc85eb024219c4be8801317ee2f442c087ef0eba1e843e18a628b3727c409085eb0ce2166cbe882b714d9207e24b881e94db5d742be8ad7002629b256bc0130fde1de4009833707765ca48ce8ad697b30cdc4ab459b82420adcbae857d0b352cf63e791b52be64ffc0cf80b732b24c14127965c94d34a249884a658b024e3a48fc41d06822f543dc891f17f527c64fc87f893bb494c89a8161321d26ce0d5992e92bb125c99b47f997fe1f1eb0d89608a5f030cbe4420da51e14ba090ca61041a04843fc87c712ba0f042c598f5136525263f7877913ba030c8fa8b828f8f27e43e38bd9299e5f245f447c7841a19c42f587f922b62f6409097f513e21f1c2f5915b14a2004cc9247c7929208345ec87f90ce217ac8ad97f5024227c459e847d0a92004c3ae879b0f86299415f88ad0b221f1c2db8a6905c612a259ed46f057e299612e984a93e319c42f5915b2fea004c5c38a6b2d861fbc204877926ca2fa24a4c20d02421fe45ec89491679256e7a58ee0929315242bf8603092e54c415f801314ca25245c1895b198627c24a4c603092e54c415f95270b22108400993df08125e540b0832312921d2c4ee4a658c06125ca9882bf0ce217ac009915b17de2e0c87f8a6497df15fca938013084216449ef995127912cf630184972a620afc33885eb00262e1c5f48961167a10843a589f722b629ac12d82e5315a1cca5f3c40f0b0247ea5c5d2df08d91fe64fc87f917bd298e12e99388ff32f442c0859a841b2f640908013041a1fe45318be30afe2e2c5f3847d092e) (ReplayFast.packedGroup 6 0x50862ce82d72d89258e2bf89629e9f23e44d28f4f131524f63178631127947268e49420ab1b5bfc3e745598ab20482ac5c33112e14a662069298ab0b2dec64e4ef398e247d462b4e479c8e3bcc00455798ade19a24abd0db12ad3c169fe8f04a5430cc419a8a00a3e71354285511988a259442118c3aa20314ec58e50fb873e0e648d549638b062a724aec4971aae25744b192a08a4f181c293489391260aaa87bc58b2dd137362c1857f14b52c6e2c2863495932c6c6e68ac89feb05ac8f94c8199022eb2770d8091b51136623e859109b1010e02580432af1149e26e938b229a149a6fbc2dd0555363e6fb90f706ee43ea019c5830afe2a8a016c0331cd600b46c7495f9dc2257c6d44dbd9fea3ff41bb8dbc97b325645ec8960a1e7127c5c54b2b8b0615fc4894aaf955e0b341648b2a955f2abc1628ac09c3b0de41bd90f29777041c23a8429078611ba5b1c925124624b4490988f12552cbe2708e1d27292c6e5b88bbb05822c6a562cb63158a0b34bb78b2ea1eb1b0c07946938c5a1a4a340c68121e90fb688083eca20f56142c2858714e1440688c910706de4402192c325270556165438589181955f69aa8b2097572eacbb082c505922ac26accd59323d55e620a95698b1645b2ab1c5810afe30baaa8c4a1099155062c098d29e67153c9214df59e6637d2a9acd7712a1549e28b8574aa0b0d941d454ff8c5e18c45b454a38c5e18c45b25257a4ae321a9cac3bf2589447631d8303301d446e6f68fef01da3dc287cc4dd2a69322e3188b7694f3160c2c08a788d031a04645847f18ed43d63408c949efb3df41b48f8097bb016c4b64bcf979e2f727e2cc4d0662309a7c4c333066a302a2acc5591f893d567b590bb04f64152706cf491f1238327a0c06d2ef9361671d8d849e6b44740e9911a9e6743e41bb90f49dc33d5407780ed1dc13be60e188fa9dd739246c2836d1c8e002477c81191dd53bee7a08f351e653be677c836d1df5449e0108346a2433e0c9ca8dae9c7b528c71e837506ee383271ece0706f244824afd7a31b61255e4ab840f12bd38ee71d81d31c79447e24d90db1336447a86dc411081a25ba858d4ff1b9d401633c99529d9f37f46c783d11c0d1bbe37784fd09fe436a377d05109f64172029d1272d163b3c858912120de40140a983f900c608f402986eea0bf418c82f836920d153fe828837120a953962cf8574a31b463457654cfa51215d2a64c1c31c79528e886910706f637f2824d049294637240eb901aa98353040eb96f0a9833c640758f5ea0cf0db483354b1a962374a811d02306e24092a58d05f06ee41a2a03d4071ba552ae844908706da375a28cc5192025427e84f81d7280f417c1b69062a22b0d74288402b805600a40044df99bf24452867d407219e0dec1ba8de0a19f37b41bb90cea90331c4642848b19393f167e294aa9cc352c4a408e611bcd44a68599129216216ac89054af8872436aa55cded21c60dc486c541fa83e432aa43c0d916315206a5783691bc11f2e3e585bca8ef52ac870545d8906200aa0fcde906da4352a0cc3352da2558aa03d0e31bce0de486444ef8faa1eb419a84ef0b9a4f229fdd58d32f252021bec33106f94f866df958b1b794f460bb8e2aa79b17cc30653a3ae925e1491b538f93964daeaf48afa91472ac455c88a3155d132e23884caa6cb173421946f1881e1604707989d07b216f4bf1824102a61bc2123d3ed29fe02dc123534f858247929a0c4272c154cee23284a0a66306a4af95307933e103c4b94a5584b2295296fd30525b7026ccac52cf981a103c62652c1811a5144b76522faaf248bc4a552b78396006c03052a18bbe54c294ece891ea6071256acad532b14a662088c2697cb04845f251bda37a571ca728bb4a5270ae4ba5527d8be6631a93ac5f93199200e2fb88029bf717846fd51bf8cf646fa600c1211801392e0328e4a864301ec19052518c5a4f3291fc6772eb5200e2a48802a40317d4a034dc7849e371a8fcc153259d47ae2c69886a38b054cc1951c38c624fea8dec9e511f205ac51351ad86625a8ca7f8c62923f177c48f4dfb8bce37ecbef51a7866a0ccc4b4518d866a2b927c4c0eb1f1145f603d9500a2f71f9c39d87e30d1a096ca0f96a8a16742ccc90515182f211e4bc780ad301d091e1978246a2970adc0a551458c7218f41185111884e122cb58510f8a7660aa7f6c5f30bea2c1a7a8c9a912560b244a74e5d9fda3fac72e8fe71fd266147a84f8d8bce17840f699109abb570c6ae4ee58206009272cc5f50be22c7259bd2352be62ae255dcabb166d38f67728e3d1cb23e325cbc0c112611a0634084812af92d465cb82c116a1442615b967d2e2d441607b933aa20709940618337322942062a58afaa0e3030cb084ef184ca626a700c08f04690ec630483b09bf7125c6e195309bf33bc46fd8df906ea38027e2d7751bce0dcc8694f7b81ee01acc074f4b8e161c5c8cf442f8b9210ba76ed3ff26b603a4adc4e9b80fa0fba74cc25f02f60ae41854e57808a01240a54e23810a4b0253dc5830b0229ea6c1c62f21fd0bce23c867b23590bae17582f29aff027c8e24d7d86e60dbc6d14d7793ce05940b4899e9aeb030c8f54d6f88e2192a6acc54b1ab1358663791f518a9357eaf48a869abb587c63d4d598a82326a0cdc19b0aed354615d9476980b)))) (q (q (ReplayFast.packedGroup 6 0x5c140a3555988f60204aac501fa10a407c0ee8ddea2e3162c03d9170a5b7040c15843f3810a0af42c5847b25b60f5ccac9305028e07d404f80ad281e51a41f957098cb25a42af6c103299d19662c5847b056e1964af696b08cb3041c32c533988ea0e5c99c5677882e47f2ab8c1752ae151363e7944d2ba155c615d86752cee0c221adc2df06110c961ad8324a2bb11ec2c782bb0cea5c248ab915d010a4c14c0780ad2e2e55c418557178226387c3329336ae1319d416a9876ae0f182415d867516755c160569762acef0b5403d847b057659dca805571aae219ac04f811308ca0fbab74c55b1aa55b8eab991f0ad93097c91656b18782551ab48c49f306959dec0780ad2ec64bc40895573804655cab2cd2372d225eaab04c7e50f421f8c34687dd0ea64d74378532da65a5a02affc22b2f1956fe0d78292a7ab03e49ea4e799cf2141c75c5493b0a65f9ca4955498b0e06ac8a351f7833e47daa1cc57f0f9d1366ad584d919ed4daebd789e2a65b07e4b444e9b8b1611cc1e084171d35149e2ce8526a5b31644be2513bb05259dca1c429f87820e14cb985e3053d43b60fb81ee9bef07dc6fb4e038906284a6c1c48307b133c61d9943893bb27743fb96e9140127766c187f72b7e2774678920326d6313489b81692d9133c63fb858113ba56fc6c193f5139657fc9968691144e44ec3f287a10fc61a347018531221e0f6430394930b3a11f4678866e9c0718c44eb8a2731f2096c127932f1379360e3fb8a172bd230ea4eec55113b90676135819c93bb56fcb0487f72cb2360c2c0920321da4d543178c452b7e1fdc2c096092cb2360c90190ed25b24d5431895490fee3fb430587e30d1a1f743868e0323d62774b5850ed8fee2bea6c1c7f7052631cc33990ed0a7631bca1094572d8a2a4424b82bf1b06318a876c7f70b0243b4b5bc0c3187559662c09518ac1356fc3fb89cb142e3fb414985812a3228cc33997a913ae5824887942128ae5b144de8497057e360c51056098fee4d5430595490c5e1f8c510868d23d627744de55bf852648063fb89e5159648044a7557d960e56fc58a551baa3655f2645c62d191557fea8c8a32a5b3546c96c8c5888670cdc21955498e661cd4aa4875ca3ef4c848fb932e8a9717d42a593c32661508690e9420aa6707448cf51038b0a440aa6dc62d0f9d53161998be0a93f25c44bf833112c12f668d38bd8a8bf567c840539584ca18b48e852d9818643b6a6285bf0b96536a56bc0c115ad3f1629c9608833b138c0ce49f389ba27ca7b8c4e1272916862fc85a08f7318c43dc4e198c5e4b62196c2b9065935de3d8995c95b717e4b9c4a498afe5f6a190c47b06410b3e1708d76849314fc124429f859e0a7a397c57f321119b62fc949e8cc7045439745a5829a386228dd45f02950a4e14985512d9e5962149ca49052618242ce82890cc50a4e1498a490aa2596433a86090a36169414495d30c12198e0e6855b1f8a025cb7d45a585aa2b6c14485a48a3719d4334866d0932146caff8ada8527292433a85512cb211d415d86092d6e5b8c16a82891ee2198c0ba830f012e02440a386a731023f14c7a82930c7e60027e2c55b1f893dc652486750c120a242a896592d6e11d4a2b95a90ab607342ef902920b643c47b890ed08d261f44f590d92faa10e460d953315255b8e3048a490aa219d433486070ab60734144902930b2606ab5bc1792f2a027cb5b56598fee2924b2c97051fda182c3ee870d2dc6136c7015705857219d4b7fc2d52ab707dcc0e955aacb329e4c1f96590b7e17d457689cb1486606c12c8ae2acb329e430796590fba1c34b5856c58b3a5b12701c9d72b3a2d5a524c5511492380cc5c983e9493380c52496cf31795bc6b0d8c0c9c072924b6797b51c055bb61e28384add357a46064e039c062804ace8c0cadc716045008b4d2f323032b67c58d2add5b263f287a131395b0e16f830aad6f0a2491251e9857e16442d751498ac2354a524c55114912a364b88a012cae306253fc25931f12926b5b96c3035247a45248a7f151a17d419b9148ad872c84b8d8aa497cb0cdc1998be4ad77096410956b794f2546ab58ca87137a5ebc5214fc5839a07527c4cf891f895aae0e18a0cad536224a35568f85765222b45c5ab2125506ea0d96cf2cef1644bdc442f8ee610bab3acf0d1e4a07746d44adb82f211e48a88adaab3b030ca25959d0c1559be06197072f5d599e2c098f8acbb025c11c56598c161f7438696690b96183253bc5810b0629dab26d0271bd207748474abf958a2afc1a78abaac97192411c55498b7e5522217c42f0eb9590633d8d6eac635aec80f56239bf20eac0905621882e0fca550c57f1541445695486490c8e0234c724d3da22a0482693c08d012e08d2106c4dd041932f669e8cbd03ae349aafcc25d2bf10b46cc58cc30b3a0b42b0fc53f1925585e3cd87c332f5582e2c08c26abff198c04885c0abf3096452f55ef8b0215fc5c955938c0e16342ce959331e9575e33a95d38932515aae3c54916e9564eac99188ab7356e45028427140d43e61ad90f88f9b09743e655c38836134232cc3c108e65ecc23685e30cb2387aadcc4230842284aadbc7710e2e0a02accc2c123c1565eacb8b0b0bfa2c8aacbc5ff0c0231d27ebcfd71eb603b46e5559388b656a2ac7cc51066e30aa277c54709dd) (q (ReplayFast.packedGroup 6 0x199a8c5c2bd046506c638a96588087010c8c58a35164609940d894af8afe32627bdc5af32e66074a5b859e8087462c7bd91b716f2010c15c862d193e19d4aad53658b1e105caac929ca3173dec8db8b790086462c966c58d264207dc2f294e4a3173dec021867530ed3dee64c91b716f20b5464f82bf00862c8c2c681f7035253942f285d7231603dc7bd82f3020e324c644970d18b53dee2bf862d164609947bd51db82ce476a8dbc63122af2c8c64c857f13565b8462d5151817a50040b391b6965f160c597404398b6010c51a8aa716460994cc98c749ef75cd4966427784ee578c38984f519c31de49b24b2facc2068c38881432d75010e5978ce1008601ecbc74ce198ea316c64c8c3316462a9c1dd877b0e2a5982597cc99154e2cbc619858916465ccca8f95f50e221c543d6995a965f2a9c2c18b2319325cccafa91c30e2a2de431a97090c5e32223bfc267034659a412c85831ef506c6c4d8c5a808705e433d84790b16455c64c8043010a4574876980f16f203dc0d4956d03d65392021c2bb0cf6326423c926d016e05e425181152e662cbc021877f019e007c0569151036202346704b2f857619ec64c9733016e52bc5978c5b08f249b460194e1066a06bc685477f98b61054a8489ab18ea11f4210877ea95f3264b998c5b0f762c8c644826508461f22877c62d2c750f7e1ef83409ee743bca578f72ad87237cbf996c2abff57fc0d7549ba8b61fdc7f14f818a2e48327bfd743139d3df62b097729ef3120ca4d960c9eef3ddc7bc8f7d1f093de61b5836f1ef13dde7c08f7f06ea3dda9fec16709593c169fe8f04b053023424e580b889a126ac04c0330d250fbe04f83eeaff306a40d18aa2a6334c6499e56bf8b065afabf9c17908f246fcb4284a1020e024cc074e19884e122c70c57ed89062fa2b75c26505925baa8f6c16b23d95f7e12b81a32c695f6e06098f32c571c343b9962aafaf067c14957d58a7e09640e198572cc158ae13a85d12c552fa6009990b17d15f0eab996ecaf83161c2a496be920f4ad4483551d83525474bdac703236a1e8cb3494ed8b9e4df2106c58d30ba5f9c10653a384ba58d2823c25d04b2296a719c73b0e2a1ca49d14e058c5a560466d4dd99c6609ec7384dd19bb2411c70281d91ba1411e0f194ec9bb3429c6ec81db208d45de2f4917701664d32bd6c6a30e9206dc27c855aa10b42f4c6c8099217651441d290c1012e16cc842474da91e1d32bd5c54923795e96bd2814aaf5306a40d18a5aaf4b051c05697e4ad6319e406d555188e255424f3c39d2f050b3e4f382cf02ce2eda8c2d1851df12a764de8a9d02d2296a857c1a3150d36d66f28deb089e36d26ddcc8903862c4a6aed0af1aba31ca6dccdb906d60de46dd558d8afe5632aeec2892ae145c6cb89356955b0974556481f900e4a523f8c673103d1eee15b84b98b160f04b5898350bb212e48b846bb88421eea333c1a3238510ee19b95dc86a310842fb84832c1a199c91c87ff100220143b987810f4247d421d84a900721fc41a886baaf47154cc1c494992920d72ba1c0c315fd143629c84d50a19458e1e89163036d44ee3ee87db0f0e44f489d56ad8a2a0d8a939c3f5079249caa77c2a527091ae635c87450872100cba194eea4af5ab48bb50af9aba495a70ec25904ba24126f9c25d04b2294a6f8d0af207d363e6c78e1d1be60dd46f84a5584ba2952a3dc59d04193fcea3d80609df30b5c4564db99fe60dcc6dc4be59df2239a5ebc12118022f945eb579781320254bf44e0d8136052a6edce0d2982374c0ec8ddaa24f0064893546ba8d60f12bc9c08d2cb958de04c97ce9db3070c06c8ed89f8336d47e183711f8151de7958d9d06da3ca29e7d24921a9259e4b389ad069e2642804d4771bd53ffe04a80148ba71c542e94fe18b6643927eed865122d3e66828840320b13bbe7968f2906d23caa731cfdd1ffe40242d58fe09c933274ac2970316e9391e7238e4906d2398c7cc8e63279e3bba701c4811c0550a624091dd27d94f3631693cd2852168cb1b536d88e6292a8edd1db26d95e160b38994a53311f48d451dba3b64fb25e8d299081e2f42bbec5eb2ef95e06207974aae2f5c5c744577d8ce2456a6bccd790c195dd6317847f17cd5dbe2308498aec3108c317965f23f6454c19798c2a797160c9e596beae97120c41bc4a7106e5272ba4c62d0c5e321aba2c583136d549e26e914d2a4d2fc6600848117e15ce651980c318b13d4e7a983eea36f46dc093573598b6030c51a57319516030c4df571f8b0e5c7a9eec79b07b141ce74481c5065e0ecc83953c9a3ea476cb2b45cda79217349ee572980fa0282b77c4830bf218b4aea88e10ff94ff600493fd040e3c727bdc7110e16050c91582131ef65eaaaf2d5e51a5d55de31c8647061d46ee27783352c4d142619a850897fb1034b7744ef8afe13ba3d9c62d2aed199e5fe960c8a130d3c2fe919d23761ddc23e87b30a12199a1f8d28f24920fc2b13c5c70b92004cb13854732dd5c8661a833718bd5316c95833729895c7e316971ea35746ac04992f0ae3f06aca2645098b221422a82c58b07824e0c2f183bca2df105ca824cff83ea4ce20f9c1f3305933ce041833f0da933866798cad19fe45bc670571b8b160efc19e98b6ae030d1ca709700aabb11ec040955cae2f021415e847b260a) (ReplayFast.packedGroup 6 0x16ac2d983fd20ba416c829810124e6413a200cdcf1fb2028c82a834500074e9c027876b0ece1a648fc800300b90ff605190550b5616cc82e98e920b50146051905520b20fe41a280631eba01440ae86ab07f90ffe2d9905d0202416a0cacdcf0052013c8228063014641541fc83450796492c20981fd04021d9ca419043244206549d78fa1054e41321fec76707bf104c1e8904f079f4bdc82b4345868a415a1dcc0511eb90e267888b2320a50d160519055068a0e2482d837507710e261a283672d5a0d1482e838907734bdc8274389814641541bb8dcf012e16ac822434586ce028c82a90b120a2025c046809500aa0fdc1b4836f208a39c47ec904f20b6018c18886a1043e41741208aa70d59087e04b9045014641541fb808d1ce20c4434f873d00820d1410f905306320ee210fc097208a15bc821821f0df2060a1a2c0a3068a4152188c04106220d161e383cb26e6414a188d323043f465480640a39a36027c049809d013241147388fd91b9e018c014804f0802417420280a303ba017480683670da64ee4a6b831120a250b41a2821f0d42410c1ef823b20a60ff435643118802417404f90450132373c0498e71080a028c9dc802900ba0d9cb5640a3880a100482e80991b9e02747ec80931ce2027c82284090d2a1a5c34c873d0d420e241b386d301463c445bc905918665fec827837920b61454a8a937b0622414c1e783ff077130ce1b38dcf009e00a4031942d1f32012cc6e9917209a410c619900d26464a0c1e381150232466c9db8fa098670d041e3925f03fa01ca5bccdcf20ae00a425a8b7920a250b41b9804b20b649541e3932300e640340fe820124be410a5bcd05706ce4bdc82796ad06f2416a369c6d320ad2c8e08a81191f4202b4a7c475984021aa62b790428713415c200905d013202747ec809f0da61aa41c496ad2021028e34d86e90d2e1a8434a804f1a3a04748cb982702de05b4c098253208615bc8fd80a320a51b4e0a9815120b2635482646a9a0a21a6c37484050802417404c8dcf009e02747ec80931ce2027c82286a907fa3e6482984b531aa62048268fa105c64b42354c69500c6637482698d520b21ae47ae4405813202749d344018132373c0498e71005202745918401285a10149d3805c880b100482884050da6416404f9045048202646e7804f012639c4031809d1fb21a545bc86ab029a3e82200d0570da64164591904f013e41140498e7107120d74943928f062211348298401079e0edc3ac86a904b24bb2369c09d1fb2054c0498e710132373c203809f208a090482b8b23209e013c369869903c6416c1cf8c03285a520cc76928f20a64bac0fe92069807373c5e1d3a72fed2de634a809f208a090404c8dcf009e024c7388063013a3f645bc8aa70d552de6202840120a2414ca33846508321262591d0572ff64144202809f208a090404c8dcf009e024c7388063013a3f641ca8b230d5a1a84a418345809a00a41a2920703fa01cc1e38340964702747ec8aa7829e3d721a2c34529c20f1c7e38f10920f35b408947f98bd619c4be844938a66241a07dc3c105765c2451a80fb010a4bc43fc858f154e0d549c181f509262c8c13793629647163cab74aa78bca1774271856d26c60f5a07dc08525e21fe41e08e1f326217942eb85dd01f64d8c0734a3582ea45724f7c14903d64c6a4d9c5d71c3d26ae1608b4492b3188485248dd8c4241223fcc10508565eca3f8c1a9274508ce2c682bd047208cc03f8cfe8e1f096cb1a46d5835e098480e445384c206bc80c431b8c0a111a167c7f912b202f44f74127859e54d207dc09f0389010e07d8a3518b60c6c0218bc31932114c2bf97352caa651c19783352a3e300c36a806b024e05944d54453992603ec51a8c5b0636010c5e191b716f25cd459197af2a461c4c12786df245a01acaca431b81f628d45538c5b2e6a06144d98c98830b17242e593e481f746dc5bc80fb063606146448bbb020e11d42298c33154e326464982b703564a8c15f870f22120ecca8f8e292d663434a1b418581f6324c2298c33081e0c6c0218bc3154e096c64c857f0309114e8db8b7901f60c6c0218bc3154e096c64c857f056e5c2464497330c5e55248af863503d60afc38a961c863746dc5bc804322ae18bc64482c788ea041c51c41858c5e60649ba40fb8fe2010c5e180fb193e0b2459140fb8fe252bc64482bf236e2de415b80fb0556061455381eb0c5e010c5e18c9904b655220c2d1b703ee2de207dc7f100862f0c59182c7057e565ca578c8918ea109c33991b716f20adc08a88dd0542176c2f098990cd615f423e82650c5e540c31a87ed23a2454c18d87150f0a09cc2298185006e03eaa57c2bf236e2de40218bc32f76179c591972f0592327a3f8c043178611e48db8b79056e549464481070fe243fc55394af186616041918161292238ac05b998d23a2171423e84970ffa327a3f8d1b716f218b43f88c9ea547010c5e18aa72e66096c9518b22aa4b18bc0218bc3295e30cc64c858523c152be0218bc321fe2a9ca57832322be18d40b0824f0e2a4c14a929958836318c42c09907064618d491581610361578e15f866b0cd211f42c891d905c616e2a5bc63b0c720af403c986d2d192d16a5b80b7246e1c2c386922b0e662d1495654b788f6021415e930502920584bdb46678b06))) (q (ReplayFast.packedGroup 6 0x179c1a280a320aa346c1e881951f42055496493d3023607f41038f11201a01240da4155832a3e840478e710146415404a8dcf0136411400185e10bce346c7ae905701d6055425b8f110b561264057905d06b2413411f821f03fa081c100900d2086063c8f89193177607ea10fc0a320aa013c2d5905d1eba00a490c948520a2414c4f58515277106560478e71014641541e8809b208a02546e7814d0fc21a7c82b873d096e1264c40817f889a05fa0a6c0030bca17842f38d1b03fa08040a6417fa106414a0a6d35f208504066e783452fee39c4048901080fb4aa40018dcf01d63c44057976280a32c8c78840038006415a002ce251f41000e00180a320aa0144828807d1ce2053404b904502fe413c00283a502010016051905507a20d14090800482ff05341cd8097208a028c82a805120a216ac82e85b3043e416a002c0951fb2028c82a83f7068a127c25084a3089a104c3b486cd0eaa1a8418a94b31f8e00148298f1108ca2c8c7d08f4d01f9053603e8e7100a2414400183451b9e03fc7ec809b208a05340bf948304760654827423b833e3f6404d9045014641540bf853100520d14189823b0d461d243a198c5036e0cec2d585fd23e62324697423b8136411425b80290fc201c40fe8201022a410c0be93af25f21cb20cac39902421cb20a6c00300fa014482880ff1fb2026c82283c700fa39c4051905500060f2c82999451a3616cc2d5905b20ba15ac28781950bd103fe7388dcf0052028c82a83f7068a34740b083df01424e9c35186cf0dce1d5c3b5824f2fee1a5411d904f01fe104cc4683c707963e84c06905281ff018c051905507ee01542518499089a0c541e583d320a611947d08119029a05b407f86ab0586612a18acfc700e252cc1c4423bafee1a5c3a086950e8a00a41e892e1318a3f1c19c8583312901f60288003011a02440478dcf208a4e9c06e904f008e520c0f1905b07320d0403e98a483070afc17198dd060a21f206ec08f1fb20244822808d1b9e028c82a905107ee01541a2802f25ce017427c86950d321cf42d5905d256641340a898db062a0ffc82140518146415468d805120b6037473880910b66411206ecd1b0006014482d92f7014641540c190450136025c7ec8dcf0476169c82e80dd2daa065632f859e81bb413c051905507a201ac82d8003068a346c28f819520a60fac1fa84130946127c24c91a1089a118c2a88fa1183a2bc42d280dd1eb908ee3b586990639065623099452ad212620c1c0a320aa346c0808051871e14641b140038146415468d9059000612947ec905701364114028905102fe0e3cb568363123e46020bfc0a320aa04062d9905a80a3028c82a9059081e014482980a320aa12947ec808f1ce2026c822810104020d4a080c0a320aa12947ec808f1ce202546e78029009e026c822905707f20d143f086a30e924ee412a912f090a63141ab904f09f20e642ae4051814641542528fd9013641140478e71012a373c1fc834506320f2c12c8efd0d461a7c3a4873d2f9a11fc1db40038146415482c834500a241440018e7102023f6404a809b1b9e4114014817f20a60654128924a82ff02546e7809b208a05fc051905507f20d140c184130ed21a843ac87e08307026c8228063014641541fc83c707a215bc82790430476060c37e946d1eb9060e18f818327364032080c06300aa028c82a83f9068a054c08091f90d5e1d9c1ef84131b9e0f1c1e583d1012e414c8279045008216cc82d839d26e504060bf80a320aa0fe41a283fd1b9e025c822823b208610043b587490ade414c08097cc88030d14051905508260f2c1ffc56f20a50ff60a9817f0b22028c82a83f9068a34741ef876b0f22104c1e383cb07a60f44829904f28e615bc22698cf09225c8c24743df80ae05841a283fe82ff028c82a83f9068a05fc82983190796538a0bfd05d07be411404b809b00aa05fc1fe43ff8d322f0a0bfc3df208a026c7ec8153014641541fc83450b2e16648b1904f02fe1dac3c8841309220f1c226947282ff0d143a4817f1eb90ff67ec8063014641541a291f90d2a300a1efc0a30b564152001c05120a2416405190550122411400183df0b5641721efd053011a373c051905520b20ff41ef904e87fb49cc3b4875506290f7e829808f1fb2054c0489045011a373c0519055068a0f7c821823b0d1213e42d9859f20b6415c1cc812087bf011c048808d24c2520a1a9c5ab07fd000e0478fd902a602448228055014641541fc83450006104c2d985ab078e416c82e856f2086645c1ef874906a50f7e189904f20ae011c1cc937286a70d14051905507f20d4c080c4391eb9000e0478fd9011a373c0519055068a000c048840080a34164028810120a60f7c738809107fa41121efd05900a2040482983df1b9e025c200d045048208ec1ffc6a920b90f7e080905307fa411404d80a320aa0fe41a2831d0d3a1dbc1ef431d80ae0d145e14101814641541fc834507fe1dac3b486990eaa1a8408090450122026c04b8c031ce104060519055047e090411d904d20ba410c2008e71080a413c08093b9063a373a202d083255611342278115330e3e82200c24f011a404482e80a320aa040418a904e87ff0d14051905508260f2c1e48e71209e0244822824107fd0146051905520b20144738808d0122023c6e790450802) (q (ReplayFast.packedGroup 6 0x171c9be4101af8a2d5207fcc4d0fee314207ec53b30fd038e57c80c915f2038c5ce862d0c62314c5aa80fd18a25054bea8c4e81fb1fdc62640e38b06095c07182e115f207f41428e2f2d35038e071862d18a6172c57c80fd115a0afcab240fd8c5a314c2c8859d0492313a071caf90193160cb4d40b38afe06a4c8085cb27cd005e059801701924f1c06340b38352005a057c1a31225005e82380c904c2005c2ad82852125005e27c80b3208e03240638261050a34cc30887dd215e490c2c181a7109a213c54880af2b3e06842f9842104e202ec3e88317002d02ce82381af04c202ca06ec47708f22772064c551018f0984afc81af2ff202ce1429018815f2a8c3478a908153642c5df40a79b822374a4140a3839a181c0f640759eae37140768fd280e719d4a9f4055a0d613fc88b404f807249dc95c4047814e045c063928a808309947a593fe805314cc29d89a6800b0f2c5fd40038d8603d2000c055000239c404693a7000239c40468dcf01224114020905900aa3f640519055000a410c001821d290500160a984a507f260c437494fa80070004738808d1b9e013c04890450082416402a8fd902a6028c82a84a507f2000c2f285e10bce346c0cc81fb26be0a8c7d0904d00ca0b8cbfe40018082416402a8fd90146415425283f9068a018c03984130ed21d9c3b686a10dd200148e28071000200a48fc8dcf012e41141298074800b02a478880551fb2011c08a8119000901ce051905507a201cc82740a981464154020905900aa3f6425283f9068a00c408e8051209e01ccb85807080e7011c0519055078e0f2ca39905280ab010482c8003011e026c738904500aa3c4405486cf00e607f4100814d20863e840ac819903f6046c053929680e702a4351808f1ce202546e78029008e028c82a92e11dfa01cc8279053078e51ca054c0551e22023c73880951b9e0d1434c97f701d63d7202ac00300aa06d404a807d8136520a02ac09b012a02ba023c44d008e01547d0807d1ce2046408d8fd91e22025404d80a9015f0124a4140a98006113402380551f4201f4738811b1e2202bc94d407d8006113402a8fa1008e04540478fd9022e3c4405792c680ab011c08a80a320aa010482c83f9000602cc6e1810b209a0aa40af904300aa39c40468091011e373c8228fd93062129417186e9274e05ca02ac003008e04546e1904d0166042c1549043008241640af80a320aa0fe402a90450136025c7ec8dcf009e0f7cc6d40558006011c08a80b302160aa48218dc3209a633c020905902be093c10080551b9e02547ec811d1e2200f4064405581464154020905907f2000c2f285e10bce346c02b804f00525214897948320a60f448bb904e808f028c82a804120b20fe40238e7100c601547ec80950136373c822804f005201f47ae80dd30223e840a680a900de41344fa869e81bb00a402780630da21a94045825100dd02a604d9045012a373c00183451b86053409487f501d63c4203ec04120b205747ae4055808e39c40519055008241641fc834502c212940a98f5d00a2413c02a848f0f221e5435e86eb01c605bc78893a7043e415a02ac04120b210e41e7905080a30f44b8592aa808f028c82a804120b2023c7ec84a5012241140468dcf068a3d749d3926b0dce1b8c34c86b928f2040482885ab209e4b4c28a905c80830d140aa8fd9154e0104827807d1b9e0654a3c86950d361b2c37480a91f4201540288e7102aa3f640548fa1022e3c4400180af008e4b1a054c041209e0d14051807d032a373ca3c86950e7a011c001905501660434a7c817e80a3010482783450146055403e81951b9e51e434a873d008e3f640019055023201447d0905301660434226908280fb011c0aa8fd900060234738807d023204747d08f11016600f4068407d8082413c0519055011a39c404b9045008e000c0aa8fd9154e4aac34f86cb0b56417403e8dc323063d74cb58fa080fb028c82a808d1ce2010482792ab0d4a1ba404b9045008e05547ec8aa7209a0c1417189e102da3d7406c89c2808f010482781551fb20d140519055008e3e8403e8097011a4114738982f006a0f448fe85ab20ba60a4826830505c608fc43f8b7f24460fdc82b839120a101f60238fa1022a010482781551fb22a9c1a28dcf032a51e434a869b0d961ba402ac16f0946126422680fd01523d72023c1150082413c00181551fb22a9c2f285e10bce0d1405190551a36011c6e78195009e51e496486991ce2024406e807900f641149af94672086414c1fa9916808f0454020904f02aa3f6455380a320aa025c04690451ce200d41e892ab029a1a9437485ab20ba60a482682e3047e05c420583b9225d01060aa8fd9154e0d140519055008e373c04b808d00824114738806320ae4bdc1cd905100aa0fdc07f807d043e3c440a08031029a01bc34f81830d564134120849d20b9087e1cd945080fb05547ec80471b9e01040468e7120ae03fc1cd92f7012e411400185e50bc20d140519055043e370c7ae8fa100fa4974188905b0a56544a10fd0451fb24134182927081ff045408c811d1f4251847884047808e415a028c11d00a1011e02b81551fb24bdc82880ff0122011c02b8003290606d60c781b2832b4e9c0aac155209e415c39684b7088a110c1cc91a082ab026c822808f1ce202546e780030bc2) (ReplayFast.packedGroup 6 0x389c8ad876d126623ac31882673136252a3b6c57f0a8e0974209876d0e5e364c1bb92bc8edb151c3b6476f83521d9c2a38b2b0ede13dc19a890a8edf1dbc48a81a916561ec43d1878329b624623c1c715246a240c39d96c5057e0b548f289048edf06a43b38b2b2dca1e9c3cb890d2d3e24023b6c93911d21dae19a80c30ed306a413c891b19c21c4a3b3c013321608a23afd15f238618d4127819f0e5241d4118475989025a923abc7a9035236ca3aad45b06ce0ccc19a8bd9017a27fa355c62d0f9e1c6c35590ee8e9b1044ba543dd9b720f7200ac63930da00523a4d3f127fd1cf60a8927880ff0af403f472d817e476a37ec67b1d311be601c81128ddf1eecb8444cf899e043a375c6312b311b9e02b8f348dc717e44fe46d38c8e224a368c53f25f91b3e15d991a8d9b18bc888432d8cea0cb2299c533326d1b2e2c08a7e8d7b160c993432589c20c9235cc0c3084603e4937969d31811abe5a485d12e291ab62c18f3289cb49443ff84e526d1170604b966c84532b741148bdf04ca25843a68be884532f7c35c847d0d5a2e1c1328c0100260afc1668b430452626c4fb86af17ee170404f95088d5f5fb460042298d5a2e1c15986b907622ffcbfa82290d5e4db45f88bf68d73099460085fb00261ae44fb8bdf2f5e626c38597f5227a63243df865123d22d0a35cc6b917ee1ab45c382bb07622ffc0098bdf12c21abcb7046b998021ae45a198c90ffe1c3439095c92be602dc0cf84db2fea05c411446b989461ab45c383b117fe19e42f597d104522f4400991fa8d5b1ab45fb8add18025fb4a4c46ad87622ffc6008add05921ab400990ff14d60ad48f086af8afa056411446ad96862b741348c01058a2f7c5f48add0e9a2582355c2652a66649a354d74f16311a960e68dd28d37073400046998b021a343b087ad1f260ccc269941a8d1303ac7c245e58ee61e1c0b745a5856a37da2cbd0231b89157e2a694188ab318bcaa5454b850a05fa28fc57f2c1514662c187ee8a135ed42c381ab04b6084c8bc8279023a5812282d73d0c8a4a4a265cf4506ee3ce224bcf671bba03ac7924491811a5e0cc72448f84b2068c9209668890b2dacbab80e3090a51121d0cb6b091e0e845b7448f8a962ada242c0c1127d11a69dd85c73215118eafd85cb2bf91186210959088973cb43108f42882706a412e81e932ca1bca202c3330b0a15340d494cd26610e8620283a088170304071440596d62adc599857f04ba152420285910b3a16dc5b8973b0f8110165b58ab716663be4564962e880336ac04b8f6287432db4bab97c686332b5c07140cf8b2614ecb354039892e19cca2b803881130224782854728b500e601c80cf050500e601c8319099610fc28242878a7a5fac5174039839a0c64bca84cb00720e7c2af403986325e5404f80cf050e0c64bca84cb088e0e8480840319cf23b5a015c02b006200246cf8da71b22368ccc28da0806300c401c8d8a86330c6424b95310bbe11c423489eb28de026c0678177013a0254143895d078615642ad81cd07564e6ca4143198136033c24b867308e205dcaa7809d012a023c16b8319087e0d8c090895d068215746fc4319819e48b400b40cf82f6125c2659795019e57dc20d8446819f125c3399457092e033c23889f917165e542b2841b06c6518c6ab8093013237ec2658673024203342238319068217aca3785e905d6119c35f8f4f1dd623cc478850911f50ffe0d78dc0819f5e5420d84cb057619cc24b844b013e48941cb8447019e491c310801b038e402a1eecffb1fee0db46df406d80da16042a3840d066650ec1ee85c70ebe1e8c7c943fd82ce596a120c241148d0fe615c937687eb44c48d743df933a262c4b88d8313510f4e8e18940879f459c178946e879719d4a4643b984ba62821dbd1bf2d0a102494c439ba7aa12049a843898c6a4dd439d840905d20584bf443598ce6180c21f939886af11dcb074353a5764c321a2d1dd07750ce67e288c929790c762a681a92da50c663018446862f2d6c13c4315859e28341a798608623030c47942c3a3ea52a41988be885570cc4a6942a9a49a49aa151c9752fe223f2129c6ef324509460d481a3154902be0d480ae84935fe481442478c96176c1554241834a2c7a11dc6430bb60ac210fcae515fa5e0457a421da84651f2100c5f90906108431695d5312a1ecc3f786930ffa05443c183fb049a62cc21e41b586ea367a0d3c093028d068604697a4830710648fe417f838600020b9c0c3144d05be211824682db15fc0b7817302fe060c0b641959352586c62c4183b266067ca04892b2c362bea0bfc57f030602dc0bf945a8307530ca2f8d8682ff05bc0b9826725be067c13987150fce154430841738afe160c595961b150d05c623d82bd010a27bc1eb416f8b0215fcb78954082db2504b0d8b5682bf24ac0608afa80ff01fc11a415988ee56b20aad7a11bdd05362a4814c820318b4c8540e395f209940718c4f2f8e313207fce152f25038e0aa80ff01c62a140ac936d020105660aa80ff0bd6038c5428c0b0b02389c080959308ea314c31681588203055407f897d15f219e461c80d904ca038c5428c432ba6109c629958315c248e41668591020105664be8af9272e28220aacc4d173a2be407f854902aa0b240a68c5282ab2e74b178af8829b15fc12e990b2d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c8b3883703e22c3459084d526fa1ebc3bc91f5160107c633c91690c4e17742f085df0bd6459434085930c5a20dc33c91690a6224ec0f882b9126d07c641b86790d02245449d83670b26087c8b485310c4e0d4413c87110d1a5afc0f88a4286a319e441b8681122a0d9c313981b03e307c41a8493b906e1a0410f857f06a20ae4c0d93bc922b2c1c70981a9147e0ae452443518d02164c33c91690a62189c2f6891483e3164c2bf858115da07c457d8351162924de9e58a42922b18b42d6875d285d20de41b86818cf2087c802916922ce1a040fe81af122a2c9464d825104ca161c49b49158c5a14c4b8f80c916391a0610f867922d214c480291670d022c9458e81a90c5a15fca2647bf8b3e4c42340c93b0352087cad887130ef214b43ff900522ce1a048fa8c5d020224ea340c9150cf2189c2f0900522ce31dc5498e27127a1efc340936d08ea30f460d9103143124f615f82cd26422d7a49dc21f200a555c6b049379a12474248ac21f200a19e431385eb126e15f42c08583127624545778a7b057259043a48c22922b401433c862703e22a4c5229967122924ee60781f1151124de5c6821f200a459c49d862d126e24ec316893d16123bc450c493d8c5a10849ca8d75139924ee63b8b252c06317249bc73f15f9234619b96d10865087e10f9005141a2e344689167127626b449b899e9277030462e80e3126f120c499c49f21cd234610f9005187a401410f80c1131921f60e188d0843f087c41bd0050e9b070c34d421f843e1d3406180c111cd1d3649988370c5a21f457d421f926620dc33c90050bd60aec5c6874d01c62bec10f8a4922b6606a3a6cb8d126620dc06089250e9a24a2499d00515fa03044964837a2ce2e5c580474d8906164c3a68837081e51741a8491f8186272a48dc6790bd6240c48f891b22b6157a48fd1b91486160c231491b89464db424c4903a8fa46e43b993dd15d9157e066945b1e8d014e25186790bd6067c0d795392ae6014c92387672c4a23e44cd848326da25dc4d485850abd23e67a3910b01860cd419888f922b625c2029d5732a7206bc0298557120648344d4892b134a120c0e1906c80a755cc0d7819f0cf217ac311860500a60eb4197939b233a534c8ad877711f64f6c47c40538cf2188c302920d05c2023404a8099012e014c2cf90b292070d9c2f585310aae185c481936d120a10b4bce4903920618b42e38cfb12ed24160fe85eb078e4db44cd92571c1600949e980451d99240e2108b63273623b44d6897309060cdc885490198e2392464248eb83462a42474d2370909237623f8a24919318c453248778a8a14ec88080d918dd00a601489a50a8a010a433c25d129d201697b91668f03070c575469389aa33ea2eccf1901d23d7a2d0cfdf1eca03a47914525934a23e4a64892a877b52ac00081d71bc10e6e19a94d0870718d4933871530f50e06071892915ae2c121a6ca430fee291a107c4830c5a2f9c40288dd0906083c1a685d90f361ffcb2b98c911922c721a6c64d09465412107c877077a0e6c2ab860511ba162c26e828d0c5a0d341e08e9b320a0d548a691ab0b2207ac29583830702583431194e90ffe19e4035870124fe373452d9047041d0d361de839b0aae181426e85a101f25ec49ce87890b221e04292834d24e9168624185f90b422c44166978510cd1686241862d0afe52b456d8167124d0e6e1de88dd0b160a3424185f90b420e6c26e860511d615fc474869291d70ef42d0839b0c0a237426e858b051a08a42088f7911d31644a88938b0ae655841ae9471041a549a1cdc805090617643cd87ff2cae63244648c8304523154208839a91930a842bf86cd0402311a2ecc8050c5a1e1c93f97b11905168646e8115051a193425183c108e643ca1dec8dd0b1620142d0864d0946010c46488e908e60f04c8283bd0b2217642ef85e7170610247bc48e98b42120c474879b0ffe632458f857f0d9a473c5fa48c991ba20142d08043090617e431688c911d21ffcc64990b163d23a62d0862d0f0e49fcbd88c849193641474d8591301120162c996b928ba1d343ff88050e421dcc3d09657119225fa46ec115090618b446e98c90ffe201493f87a115192376241862d1242059ca568aec8b43120c31685a127992326241842106a210c44b284a8912716042e491fa909b040c7b897d12512162cb4492150ae9032e06589408f671814b9240cb80da04044a3406d80da12144a08039127a642a036c941127224ec42688e90afe01b449e98e1312901b63d9879100da24e449a89370afe24ec210884d11d2032cc708cdf1ae901b64a0879100da155c4a188931272623c49d48938f2201b42ab8943109a23a449b887d127a43ec06598e119b921f60d4958c80db15fc3c886710c061ecc3b3806d126e33d43b38791127a298c49d836312860d3c6b386211a8d01b63b3857f109a23a43d9833300da240c2c686990faa589c49c484d927621344a187910f6621f449b89d12efa24cc4a089031656096c0d5995490fb21344a1887d127121fe15e937690fb623c4a0484d89461e4433887b309ba16744a089392ba6387c49a89368f7709642de47b38a9225022dfc40f2db616fc9d0479584ba599a3c8c9410fee25123c1c4d5266206a429c94048edf15fc2a3833317f91db63b784770bd619dcb07857f0ece) (ReplayFast.packedGroup 6 0x5f245434129819a491c8ad92fa800f40c40f88f59022a0b846e4802f24623f5417882ff027204a48159049203639ac7ce97e7000e40522fbc0d90dce36ba2ecc62f268114d667e996701c5142e2ec8fda87db06bc76f8f0b05a30364c0d415f88224ff2007c57f32c225ea005c00f0cf2181431185570a622fa40af81a90016016c49282650afe09cc38887ad09ee0cd44bc400b82be06a4285800f0cf21814311853100160fb40d78f0b0a6a0b444db43ed8cf217ac1f683f88a6b14d449243ed801e19e430286230aae0ae432280ff02be142c298800b07da23cc50280c11b490fb65f483ed0ed625e21f6c57f035202f4654944c82bf142c00786790c0a188c2ab8be90a62002c4c58a17160e016c05e940104ca1c4c24786c715220fb415c8c6902be191407f8da482bf5e5c6d2400f91ae07c400586a502be067c41b81c30bee23ac90687f3001e3bfc6e983b785fe5302007c00f076d20de492853515ce2c1c2c2883691d706bc01f80973046389a46bc00b0d4a28644c68b09183631bc05e826504ee30f241bc53911ad057e00580cd00160edc007815f143231bc05e81a91e151e5e29c953a82bf002c1db800f06ce1e5c29a80bd02be285a3cbcf0b0352073458381c31e31003e1b3800e8d4b0edc1b3800b0d4a1fcc0d782b90b1e1e5c0078eff0f7f00fca298d268f2f07c435281af0b1e0ae41db95730bee0bfc04a8235031a1bde0d9833f22dd1a9600580cd076e1a9413e83670016079c5068f0a8d4b1a942fb82b90b1e5972368c1cd20911a960e686a48bef073404683b706ce002c2fb87f3011e3bfc007c98d131614e400746a5801607c40668595124a23cc4c6898b12f2070c0d480c31e0516562ca8efe8bef023404890488b2b0bfc824400f924a2634007898a8a1b06a44b844f3b10a02f406089c4876f0d8c2868925076e070c2ca81cd17d213cca0394511e3113ce28689250b2a4ffc38887ad076e0cbc279898a8b2b143400598608a1b2fa41db800b00b6143429a81c30d4a5e0c1b18099039a417a29ac0bd138d14365f4800b0a1a0334296c05b1b49143604b94511c2a02540e685a11e320744785450b801603321dbcbe9001619e44c68b0900b60eda1f6c1672c8d0ede4c68a1928021c4c3bc86c7017a033461e87491b4a03d41618c65013205840b38c1b08e6134463542778352161419b8276863b06bc77f831c8703137428a91910ae50c7620e876721b602bc81d413d881e12b4b3381612fdd002e005813d063a0e04298855718de06a41db89d118350ede713847518ca5b4c61e4381863a04f433c85eb0c46332c2ee860522b6306c2c08c6f03521efc8e18b5e863b04f433c831d0c46332c3028c7716122a4c31680c8863b002c09e85310aae31bc13e8b09152615fcb3087110f5a274427b8c1b066e30f2168c265091d002e09e867917d2002c3118605131a2c241c082650aa6016c2478a9280172744005427d835223aa005c2bb0cf2002c23c81792d0a46fc46f81a704fa5ac4056929105aa1be2005cbe90aba0c74005892512d610144c5400b883a2fa415d805b0016191496083ec801707c40d7841d17d219e42f5968f076e02342e0945100c20bc424c801b003200740a083c505a2002c7c543b7876e485c6e4431d883a2fa415d86790bd6056c2c6968f06820c7402d83b71f1237f218ec96b1316261c18e897887db016c1db8c17081a381a1dbc4111c0d056e960864501fd04f627c813d17d2056c2ae8381857619e42f58ccb22b60e0420e847902f25b0a1c0c1972f060d8c1f64197a31e482471e415b827a13e433c815b0bbe513a0adc13d17d207c40ad805b0a860edc0cb838101825f5457a419797d2150c27c85eb147e2a040e180c11e923c6430b8196876f04f45f4815b00b6150c05b8381147e09940e194bf03522a421c0c1a304f21c4437a970e84fb46fc126c0932f1d04f61b3813d03cf079cbea8b071c265474be38b0d03d6098c13399291565079e51f8a9102bf14fc007415b924a5f54486413d827a056c66584f9012e02642cf912882b713e40f8813d039a07f41b386790a62185c1d183930a6a056c0af80b7012e0934b3682bf2a15057e29891bf02be003c13e415f93ce02340af8afb259e477a0afc1e703862bb458a815f081e112a0f3c1e7018225c44ce840f20d1079e78b80091e2a4bcc789413d827a07c430b853106ce056c0f3827d849a24940608af483cf07c409e853106ce185c0ad864d09f2542c00781e7059a134c3df8b5c849b164c2fb86790bd62c1c26a857f035214b4a0183b707021f0c55997d11c1e2b9a0f3c5930bee19e42f5950b001e0b345ae915530d630641db86d082b70aec33c85eb0b1a5a3c41b800f131631cc631977d3132306461d8c692c2e0304211952c801f070c13285ff09aa06a49be87a70f621c5c3cb86f70e2a09f4140850b0a1a079cad8815b049a1654075800e906f0aec2f58b07161a06a4bbe989907022b9c49a8af48da31b44634413d8b1a19e42f58623199613e415d81f12d1e5d748ba813d05de073441b853f09f2167c87e4837961a14fc0e1906e827b19e415d975d0bd65a3c38f915b199613e409e98e7027f55cc9cd83ac827b04fc09e8eff131626444cd88028d0307c417882ef209254e49238efe86a308e401f9822843f54e492341f18d02)) (q (ReplayFast.packedGroup 6 0x3be300826528e9014e005800f027e14c41e9813d00a615fc185405383e2002c0cb800f027e14c41d783d3027a12cc26a81a900a6185c9be87a70f5e1ec43d4913d0f421c54b5c80ef15ca073490240ef881e585cc4e8e07160203bcad844b3adbe2d8a09ec3d30016003c0cb813f0a620ebc029813d16c625c40e1840f039a41a209ec00b001e065c09f8531075e014c09e8afb0966303209ec00b032e51f43b9879b0eee1a340f8800f027e14c41d7891b09064f8c30b813d16ee65ec5a6413d8016065ca3e87730f361ddc34681f1001e04fc29883af1236120c23e86170cf20734b388681164230c409e853514650f4e0f8800b001e065c09f8531075e185c1e98c55134a240c9f1847d09062dccb388c9a87a7003c0cb813f0a62014c2ae836703520f4c5b1898112e64c1c19b91031ae2381ca1e94170fe90f4e005800f032e04fc29883af00a60f4c57e8c0f096703642078f8287a715fc0d4842101825114468826515dd0ebe071851f08420ebc6468c29133e06a406088d0875f147c2fe830b133a2c54a3e826501b2070cadb430babb21ebc3d887790e2a51f49988b6280a704fc2988197001e002c0e6805301c6147c185947d0eee1eb41d78c8d185206a419b94fc875f57649028b14861726744b78693133d014e00581f1001e065c0e68679075e067ca9c81af248e0ae404f809d06163bfc04982bf2a822d8c2598cbd07a60f2c24f805287a71084aa083d301961b3c4768a0d2f9112ce4bf8981244e470c4c283cb01950ede0f883b71dfd0ebe0e6809f209104fe005800f032e0734259813f075e3702259c341083a38f41148549221a2f3c5eb945d29890ebe04f83ae893b0e4ca8343ed945a120c46e437d839a181428e8622868737c47ac8439206d0b3e1d48d3c832f065c8df824d03e2021c3b3819708f219e40bc82bb258246fcb42800f2b6a0d0c1ae931f11be185c0d3830b012602b424e92913226241a0cbc087001e002c33c81970c0a188c1a0853106a20df416784f30eaa27c21bec00b001e021c0cb86790c0a188c2988351019a0df45e4822886fb021c00586790a5a0fb404696371c2a025c15c8cd086a30d0406687672a820d44259837d124512ce79b91a72b150df64b4840512fd0d46a2d84f3035250642028968832f021c1b180cd010e003c0058679032e28341a8837d0a5a0234b1b8e15012e19143248f0b0472157a1becbe132ce2b7a1a8ca0d0ece25cc496898104ca0cc4b084197810e003c0cb837d06820d421bec0cd032e02640bd8efe86a3021c04c8409001e002c3b3834f0a860ce40e181cd280d0ce6490837d1245065e043800f032e02340cdc3410335065e043800f0682065a0cdc5110ecd065e043800f0cf21d9c28896371c2a025403080970c8a192423884c9003a0c2c11c84a1078a0b548c1819a810f003c00581f12e4e1bdc322864908f211c4066808700ae02340cb87971996073404c89e7067206a4a2d84b3099e02bc2868351046e3bec177856f1159133e30185eb1db22bb457d8efb28d6098cafd44b3934a3154cb38b1c896313cc9028a0c867303343688f0b0c66516cac68a0c832f021c37b8645106e06ba043d727001e021cab9939b06ca106c1d440878cf21e5c0f886032e4e073437b8479019a19242f58595010e0d94b6a80212972098cb3882d509660c2cc1280911b0a1494be388fa810f07c43cb8ccb001e002c30186f708f20334b9381cd0b2a550429884710c9217ac82482ff05de51bc456847d096216441d4825f065e021c0cb84cf1c761494473833911f51e5e37b8471094205ec20d84c8832f29e40cb86d08def19e40bd95c28da33c2c2798a0d28b6070c3cb46c787da126e4db81a528b50f967a38f8701d2400a17cc58f05720562007c00f08ee292c00781f108ee17ac17c858b29a90be600781f113a206bc005847708fa03340cb8f0b136e096480d82f92fb9065e0d4950f015e606c8e390ae801f003c0d78679032e1ecc00789d10d8e126c0f881cd05de002c1f28f0b2056403c7ac827b09e5126e33c81970f66003c4e886c7075a068c4db8f2303a2073478c4197801e2744363800b035e065c24d455f834626dc79181dd03a2369495b8f1889370eb41f2d50f015e606c67e987c875b3c2c80d831584b226da0cbc6c713a2003c0d781f105fe025c0cb85311dfe2cac0578f0b1a224a7ca2d41978cf2188c30280970ece027c0cb400f93a21b1c33c858f1c4e1b4441b83ad001e188cab9860506c248341f28dd11b32376c18a43e58cf2188c30285dd1996163c10a94e4801f4db41d6855d2bae1b1c4e886d10b1e389c41b83ad001607c4ab9962526da17ac30b9257036601141ae95390a620ae433c849b07ca1bdc17f8eff120a266c47c800f0abd1bde11a97e7213e1d9a1f2c49b1c1636946d7899b01b213ca1d6c58f1c4e1b4441b936d03e217ac1d686170aae495cab986f6875b163c71386d1106e19e431195730c0a0eb41f283ae906f0ae4046809706a11b462c782b92f264db44e886c7093207c441b946f2bae0bbc3684837801619e441b8f0b035235747a34837a8b613ccac081a90c5a20dc311887d11da28342ab82cf207e372402d899a90fb109c33195b8906f13cc302887d14191dae2f586032da91b1e4e880cc8d4b033404680952f4904e60d181a93042) (q (ReplayFast.packedGroup 6 0x15fc22c932910f10d4642988d900ce547213dd73f0bb64c82092d2ff1165047e08f812504f60d4441043a7884e22fa1a8c125023e09ec46588b301824d1a13dc27b06a220541a8806911520fd442e437d8886001a1a8c06900ca4bfc3c787290f161d843c48775268e19e42f5806327de030c3b2880f10165f4445e881284f709ec45b4339a6b21d9213dc81b115651f43bd87152b5e2182092c11f11a6231445c842700ca01a422b878f0e521d94242827b10c6180cb38847d024909ee46a8863117201942458125ac26207208fc12504f6047c33c85eb0672048cb47880a86732054032806301864cf436d877523ea205a08fc6790bd60ce4091968f06a2047c41d882f2d0e209208fc06500c6059c05f811f0db61dd48fa915110bd0d46032806310c61154419433981c619e42f5806310ba048c8a8968f105900c6150806300ce00c41a88e6f1ce615bc27d8e7a80630a8419c806300ce3a1c2b7803086a3018c27e84ff1d7615bc740433980d2018c9538e7484f709ec41c812511c6234c31683391776041c37788a526ba1d8c28c885303ee5b3c9ab8e3f008a59f219cc8d9024a21e43b2922b0eb6238a18ec763268909ee09288e30c5a0194031827b063a4de4459431d8b06214a13dc12511c618b4459806500c64cf49bc86d724561d9443c829f114a161446c412580ca018c13d8125063a21e43b287270dbe0ce441c8343a67a22ca19cc31d10f21d9439287610286018c03388d92606214c51a935d11490c7633a82b305aa19fc45f831d1072041caa393132af20aba18ec06500c622cc06195cd2679049609181248617210c3fc883e824b17ac33a968f024a2094416880b0616209cad791d30ec90c2e301967108fa46e4417412580ca018c18e812506161b6a18ec0bd01862052185c775236a4ffc13a85d10862217213dc06500c6234c13d883301c6030c99e95cd117109ee2f5867505760956091948883e307dc2c69973242a15da0e0c62f261506f63048016833752440b0989c832f0af423a82331cae4ce20c8d1c3128a03045ac413f9e3e3d8c0758dd6827311cc5ed40e7a46e032a06fc0a70365035e9328238814f008c2c684e3014d03562c681b30322029e0fa80a681630094b3e9844814f0f142bc405fa11242e41718fe880a718d48e8871504ce09e40d18a4e805b3364325400fae5649f463c40078cf2014c3d980071fe6014c33c86050c46001c28e800f032e1ecc20e819a8017062cc9a4007800e014c00781970cf21ecc20e802d1c2a002c048912b12ae023c77f400b83e219e402987b3005a385430286230a62003c0cb841d0016029c4ab835122560bfc02f40a7801619e4029802d0f663854003800f032e10741a083b71b5e3b3c6d280d901822b9202fc67900a61ecc70a800f0682065c20e95731a7a001c77f8d51223e1d9a016c0070cf2014c3d986050c46003c2f5805f005a018404a8019003a029c15d85c11aa2052c0a094ef085a0f14322850f25dd029e33c80530f6600b404b800b000e18143118531001e0d4405386c70759029e33c80530f6600b415c858d01fd00b60f881970016014c05382ef05fe19e43d9805f001e0d0401680070c0a188c298841d05c2165418e876712ae0d440fe91211b7a3b1408a8ff10dc9017e003867900a618143118531001e065c3d9841d0682002c0f8808d014e0bbc2ca80b0800f19e402987b328a2087c00392dd003e02440e39048800f07c433c8053043e1ecca28800b0c0a188c298800f032e10741a08007014e017c17780b18ece255c6fa91211f2252c413d8338800f19e4029821f0f66065c0669451001e10741a0837d0a2208a40d4800680bf07c433c8053043e1ecca28800b001e065c20e8341014e0bfc37385f71d9e37f48c68ad280a7065c00585eb00a6023402f8ccb0c06073424e80d5016e62ac06697e5012e025405886a507964bd423a80e7093204e41a140d58016014c02f8ccb093a02644f381cd01be0234007813f0962002476f8f431e323cdc79e86ed00c6035c06c80d507a200d41fb831315de06f40e09212827f014c0cb813f012a02346a88498827f0aec0f8800b00a6017c665849d039a180c06f808d2ce251bc1e782ef3236142c2d081d12a720d0a02fc053012e002c0cb805301be04fc046809900be025424f81cd04aa0c2c1e9800b032e037c007957327360d941d384b10a62511c1d743d38576608c0a5430baa725f9212ac1cd032e002c24f80531be20954ada80cd2fca0d941cb83430352357212ac59f00a6026412a89e7225109560e6800b032e037c24f859f00a6025404c813f04aa0e4c89442558016065c06f8df1001e0e9c1a185a10a6207441d78fdb094a41a209fc06128a2385404b80952a0e006c24f85a107ca072c1a181d132d2418a06fc197001e037c09f853f260d04fe007819701be002c09f83ae81bf037c09ec53f0a92269206fc0df1996065c007800b075e04f44d2898112e606a419b9041221a55cc9cd413d89665d2c4d440df827a0d9c0058053011a065c007853113ce026424e83af16c6099409f86012a8214c46b88f831d8a5d4c88980df00c610dc21c84a70f961e6c3cf82550fa21a342da8501243d04fe98384b3081e25c209ec053032e003cbc180611c2a0264a8387670036072c82f89570132025c81d81d12155) (ReplayFast.packedGroup 6 0x495430b825b1bb24262096c12b00aa15a400a80b504c2005401e804b05b617ac0318131027612942d585a71cb63a54097812d273d04ee03181310b563a42098c0631d1e0f3c753412b80aa15a400a856f016a00f42f58135026e04c409580930c96012c048813b0256066430d8e6283333ff42d5967e827715bc048914d094a0664b3f94471f0603a409d41998c36187c3099815054227ac129413b901a096c408405580aa02d208fce1f2b6501560318015007a012c2b4856f00aa333c08f84090276120c42393d9110904ee44893d910a9047e2b785eb00c63b2c2528ed11cca04bc096864b2422184c9e081fa80ab005401e804b0ad215bc8a685eb026a04dc09580930c96024408f84a52246186c3099125302a0a844f58054823f398c30d9006816b02d42b7806500c6047c7288fd101263f2c04885ab1f79047e08f809f0276024c03280631caa394c2d48e408277019403180931c9e019403186211c85047e0328063023e39347e780911f7616a47e680651f9218847e1411f816a15c400a803d00961294207813b023e224444084811c3e221a09dc84310aa387c2408848823f018c033811e816b01940338e3f1f66024c7d7813b016a3ec209dc03d002a17ac0258e3f00ca019c2528f8f024604ea05ac06500ce187c7d3404b80ca018c033888911aa0e8442583ad26c100f602580b5007a005433885eb03320a94456806700ca3ea471f8565027602447c78fa505c62104bb2886c854b00f400a80b50332199403380651f6a0a940918574854b019403384dd09c60a844f58fab0a0e07247cf41998c0617acbb79800816b00f4c40804b85ae51ba01ec015007a0194034806700963eb48a681fb1f4606340488f9b03a23ee2025c015007a19c42f58135026e0f4a01ec6030bd601a403180671d06392c01e946f115a1a9c2b3856d315100f6301806300d2019c7418e4b0bd607ecc0081991c2e3afcc1b96d51d66098471b843914aa3a3200ac5eb00d2018c0338079007a005402582a51d06392c1f2946f2bee044ca7780b52ce50f9603c82a500c601a400a83e507eb0b6c75243e580d20a94031807907ca3b0c01e80150096041475f43e580f2018c03482a5002a0b6c752803d1c6e012c75f845508723acc75e92f71d5a167c6ae806300d2019c74185230a2a39d476084eb1cd24ec40ec8e8c854b012c00a803d00f217ac1528e3f07ca180cbbe946f29de51aa1f2ce3f00c6019c16d8e7f07ea0f94a1a43f580ce018c7188e8523223a0421c845487cb044c01080ad01364c141e242a58096005401e807900c615bcafb83e50c0a0b6415089eb039e0a941e843e58096005401e856f2bee17ac16d83e5270a4844c6843e5809657dc00a803d00f201940318e511caa041472242a583e6115403181051d7610e471c41f380c63aa47518e35087222e44608481116d0416327845511aa11fc466404b807a126200ac07900ca018c0338851020a1fe416e81f3020601e408282bd0bd65f442c599831d124a74aae804b0029041601e80790bd604141fa860328d607dc1f282a51c7d0fd616e8079007a04141f2ce110b5e15acbe1410580f2018c034806703ee3a0a01ec2c7007a01e41f281050b1e0af4034806300ce0f04978940f1d06027404f81f526ca08e4ab9970087cb0f04725403d857a17ac01e82558ce2095201ec47500f20af4032806307ea0f9401e814705b639141fb806500c6103c04e8e4c87cb019403383e4807b1634082847500f2127c01e85e32eb215c4258403d893e17ac23a887f0b1a041403c82bd08ce5d641e184b103ea15bc01284c925c600f40258197013e12cc2c689eb3162133a264c3c300f211d42c684b10ade17ac43f968d296e3ffc04e939b099227ac90684cf8062186c1d4855c899317ac259c60503da5582258c2bd046e08d49238e0c88cf01e42c682db00d2018c2ef85e70852119c7528ebf0ae64e0c22a85eb00d2018c71b84391d663af4bb890130a460e447608e7503b6363222ac88511820b14439431d863a4d72216c76111290fde45382c510dd0fd60328067110221b42c0932887cb235428f83a10c5a4c521e9c1230c950846514821087a339dc76a85071d6d08460848210879f193c42a825b11210ede03180670d790ce641e85fb2eed0b0e43688572d4e21ea108c3b7056e0b0c1e780c10672084441f43cf80c6019c408880d101e0ebe3b283ad8e4a0d460a186bc8587019403388452eca21c2108c06300ce0304108833910e9047e35e971124a5042608f8109079e047c08483ad06a2001c21f867b075e0ae417c82c307a50ebe0328063104620341e88846858717ac0918d6f0586202cae7881a8587019403180c1268e0b0c41883af0ef50f4e03280631056204c44c83d1a3924cf21d6c06500c60eb440a435180ca018c1a88815079e0eb6416845510b90d461a883ad079e202a1d6c35100c6019c0608211075a1dec38a95af104a0f3e15d83b782465d721d6c0c123ea22ea1a8c23b0db646d43ba80c3287d08ee032806326790426084885300c6019c45988d9075a1c1c981410986a220e408f867b00c6019c15c858d11660eb4393876510f207dc1db8d6f0476331c08492c70186335a1dbc83900ca01a403188cb25fe1e3c1d7c6e126790eb61a8883900ca018c36f933c86a30194033835111b2)))) (q (q (ReplayFast.packedGroup 6 0x4cf4455403d802a0194034803d105a209497f8789236a4cc441a403d80ca01a401e804ba5fe115c21388a8807b1e248da823b10ba4cc4457403182120194031811f024a00c4441933d0186550a018c11f0096048c018803d0ce2049402a85eb00ca01a498781690db61b7c8da87392be65ebc17482e7033e093c15f946f10e20ad49a1823908ba116c0478f96809700f401c8125023e0194031804b0e261b7c082404b80725ebc071403d824a047c0258109112204ac01e88d482574c3c36d91b52f5e22d2092c04b024a0424448811f007a235498786db116a1dd406191f5118100f602a804b10f60ad401e8030824b00e4431811f0212216442e930f01861b6c3ba91f510bd047e08480151052012c41d8039106600c43388603105a5f6c4054055802a18c402a87650e5220b431a87650e461dd400a806500ce55b4417919d09da20d202ac05500ca018c08f8039024a038a08fc04b00ca018c09288b480ab015498786d724561d9202ac01502120194031811f1051012e00a810900aa012c414812b053e21b410788848257012c08480550c5a0c744404125a6321d92025c06500ce0154025930f0dae48ac9b0913d0dba1d84370862d00d2018c45e94eb11420a7c26c885680970154316801500d2018c025829f26fe20aa025c01500aa209c025882f0e52207a02ac58d006217ac00a810900ca018c02a8829111219dc238934310da047e3b287270dbe4cf444140558b1a18b40188055056a0a7c08f889d119e161403480630faa1d841ed833701c5047e23895ac80ab005402a88270c5a0194031887126f215fc43a4105a67a038a02ac06500ce4d8439094b480970054084806500ce209c9b08828807b11c409195ac806300c4084888f002a20e40318067007a214c2c186bd0e0e050c36f930f11a600e444a88e2807b00f42bf88d8807b00c40348063007a1b7436b86e10ec248ac31a87650c5a21e4471829f0072229445e88d2807b005441c806500c60d0a018c8cb1166005441c806500c64cf403280690dae1e140924015802a01a4032804b0dfe1e140188125119500c60258143002a00f442980310072238c31685830fa9012e00a803d10a604241db888e807b042402582c7002a0154452806900c6232c01e878b0ec223642c283db066e22ca02ac04b002a0454c8680310212223c04288d90972232c01e87890f161e8c3468e11033e15fc69796f325b20a82025c01500620424447806900c621e43b287270f1a00f4465803911c60b1402588a5010a0f041fa404b8eca48ac3189906807b00540328069024900c600a8869002a234c0188853002a00f443c82650212223c16388d9119618bc08f88e3243a0a842ff83a7303d00f600a8109111e019431889ab05820a5c5a088a480630054084888f00c6019cb3083510e21005608482110096015401e86030ce2005446288ab2fb6206a00ac031007a1fe400a806500d218bc082883d10b604ac42e4105806200f400a87f90c5e041442288970b125a6a082c62f051a019403492ff0f121e348da87ef2cc21604185403d8096005401e88d510965f7c431403d802a012c02a8105266600f2095c5892b4504164248861020a0994ab2403d80c6019c01e811f270e215201ec06500d221ac01e883c823f0b240328069269648ecbc8410590c20b2446640b581825baa02ac031056e17ac12a8031002a1bbc025805511aa212c4318a7704b643ba02ac05510aa210c316831c80ab01a4031806700aa160c35e87070ec622f444a88a680ab018c03383508097005401885eb1082222402588870dde22042c4812302ae19c4448842d26b9012e42c801510820194034888325fe5b643c4403d8a321e349a54031806200f400a806900c60b640258055107e21ec42b82c91d4a096c048909680ab005401e804b00ca018c033805510aa21ac16083ad052d015600a803d0096019403393610e52201c02a8863252a217a02ac06500ce4d8439488070e4a050c1db884b2c9e211a025c06510da224444488590fae1ca440398cb110900c6032803108fa012c02a886d10b21f5c92798c880ab0054018847d0096015401e8105058501560328067067220fa025c015007a0152018c03d002a01540338031009600f405a886d05b2215c164907e816b005401e804b00ce02d40329764820b0b1408f40b580ca019c420883f06722152025c03d002a041405a804b1096120c423404b802a00f408280b5009612142418872809700f400a804b002a00f408280b50902019403382990e4a1d8408f888707824d74440411f80ca019c14c87250286018c35e40b580ca018c033889110aa02d443d4105807a005422a81050906012a082c85510f601940339764816b0eb414c405580c6019c4488855075e21ea018c0b5002a15bc8a685710062015408f812b020a0a844f59064825758fc150937b20c9047e09a85690bd604dc32580910c3a02348a693af2905015600a856f006201540318ed51d8e16ac1308e9280ab00c42b8856f016a024c0318ed5002a453404f8e930b523b4c02a811f08390156031810507160f441504031802a02d401e8055025604b404f8030820b1814aaf40318bd648440188605300100c62b882db0ade00c470f810513d607ca018c2a1242215c416d914d0bd6018c9af89eb0b2600c4448885510d6) (q (ReplayFast.packedGroup 6 0x2c3a161c66309e60a94509996711e90a964bd8af7140e14d461b42a3817a569a150d7132785095612a8c8684530254114429d856e5d7214cc4112d3253d439c4297ad520f1213dc0c12c550956c8582478b8e172c0d496648477160c0b49604840739f46e38203203108e61ca841c8453023415c80971c2a55dc11c42118aa61524114420b81821b8a0c8c1911fc242520c8c5a7327504c609880950572055e33c825f061d04c612f9427039a4042097c6070c06010c142874c825704c43038603008604ac0ab8191084e180c303804302ae18bc0978a4711da2a8a097c6030c0e010c0f985d504162c6412c81a321ee2bc47a08703236a04ba105c6030273181c08441318c0e180c021812b026204e40f9c9cf2faa26fa09cc6030c0e010c09581310322055c09c97b10f1246d4bfc923483232c2cbea8a948273180c0958607008604c40ab85e10322160c09c4191948e2a2cb98874882af2c4cbea8a9a827318bc3f7878d24b203dc1568135949e5f5455e41318c0e3dec30194ff0c0e010cb168131139e23b451841318c0658b4a7f8607008604c457f88ed18ad04c60cc80c316c24004633412b8c0e19d42ea8039026204e409a81571ef6180c3038043032204ac1058a2b03e62762095c0e30a7e2d64318812a8417180c061820b18da4fa4474420b8c0e180c021819916c207ce318853f0255066606197c923ea2af4aa6877a8323280c60e8c110a5e2d3a0abc6750baa664209dc5e1264104d609885d502720a4c0cf86030c0e17b42f0981926425a549fc98ee826304c433a85d51ab656fa098c0390c0619d430385d50086356cbe581af2ff260642ad8d152b1a1f546478aa3185e1a34365412f9efe09e2096c043163e594c55e412b881e16048fd941127bd04966e5903d06e240e2091c117173d047e57b8c450a9215fc99893170e22171cb3141178c62642a082cc9d0072323a063d1c309b64f7c3e181df0b71018e4d3806312a615fc08089af0cea031c4978265020a1e4415982d52ab63f74b1c86db0e06045c7f195e50f9e010c3178a631331045e7ee891700c6254c16a82b311fa25d415195eb1e8207ac12782af220a0f2a082c92f018e23f408089af00c6254c33a81050b3a515c3038669057e047c08b8974823f04044d781050c0e018c4a986750b3a19a415f945708fa031c47e89f314c600340f5899907664ab407c8ca4822f11f408b89a1007226645f1898e822f18c42bf840f23b2569ca7581170e520a5a082c92f04ca5f1c02140c7925e041448b80c702135f5402140c7820a245c06380cb00c6254c08089af0cea16743038669057e042432281750efd042608089af0c0e018c4a9867528ae0a24082957112ea3f74063985331ea260c0fd93af328a0cdc9df927b1a150416144806312a6040419689ae818f04044d7806312a619d416a892f04ca11647ee93e72602010a031c063134d01a629c95d880c7018c4cc862f3215019ec4d85d11ae9018e4d3806312ea16144c18337328e02dc7f1806703520642033c475056e041cb4b406380c626bc01c89a105c2260c531898f088a010c21084d50bfa019c3c8865911fa05f406694a080cf18c413386850f4a453c38584ed2469019605b817080c718b44d3806511fa142448b857f00c61e4414f89750f9e1dd421d898280cb018c3c882e1058e031a031c2c504ce559448b805512ea2d1447e91e50e661c34bcc898280ab16041dc404b8f861e5201ec5e520e61e6c98440318c8e0f9cc1797050295005601e801500621f742a89137247a21aa01ec03d002a00c43ee9455054201540318067243a097489b860f107a1714025405580621f7400a8055226e215a02ac0310fba1c6400a803d00ce01542fa973723de0764305405580621f7400a8055020a182a02ac551002900c602a8031115d0156084811f0f0e0054032806925fe048c02a87f7118d015614f8721002a1fdc02a412380d201943c392ff0e421b6401e82e100c6226c3b2933d10de0b1c415411f8e0200f4031811f024650cc4224123823e1c0401e80632866210c03480650f0e4bfc42487210db2018c3b2933d107e1bbc411411f8e0200f40318067023d0426380803d00c6019c0188109023f1af4427410980d201943c388af25fe0f1c390811f033e042208fc03d05c200544ee88c7058e0152084c70d2be6219201ec015007a183c00a85f5020b17cc42f40558eca21d201ec7dd0e4200f400a87f700aa041433a81fd2aa60ae43b2887505aa5b240fb955b311604dc12341058fba015400a87f70fb644f43a9872100d2018c43288db0bea047c43a81f70212041415f96c904f6021446788bd1141041632993b50209047e03280670539042641a87dd0db20194031933d115d04162c8985d0541015600a87f7109e160c3ee8701265500f644580318fee005600a810910b200c44208063165d005600a803100aa00f4425930f0dbe1ce45f7403d80aa0054018883d020a215401c803d1089041602a8031274606a442740558346096c03180670209005601880150212018c0338823105201540d181058416172c9c44055802a0424414803104ae208a025c1a3041500f60328063267a573c36d8861236a5eba018c06500d200f436d86d7236a1e140258031002a20c445580c327fe218201ec031002a0194031803d1062) (ReplayFast.packedGroup 6 0x3822002c007039a026c04e8095000a0bec3108dc1011e06bcab995390b1a035c9cd826f0ed6588a002c13f02ea025404e809b039a023c003867523421574c96839906ce0334a418001035e54e415c858d1c02042c183856f0cca0014b2281d71b11001684690911d16422c7db90891ec610e4002413f800e22b417a95f7013a0bc48d0855d06ce19d41cc83a5325a12dc17681cd0bd6023c24c8175019a0f44a418001179a06bc0fe815503ae3a2c09f93d282ab03346ce815514190f4622d9377035e520a06dc0db0c125774adf80db02ea0f42280c2bb0a36603a1e8c25f2e0e036e06d864d07a20d9c27fc0130c5e1fdc27dcfed032d135e1b380130c5e065a1e8c67509ae0ae4b7f80db0fee528c1e88e59032d13d60b6924289db02741e544e582da183226bc3d10fee3964090860f0fbe155426b80db0fee182458885590699135e3fb987f2a1e57a485743ef85aa1bf21e8d7ff07a21634a4943d181b6531c16a97ff0a4e1a1a06dc0db0fee0f444ee819f09c90f463fb84d71fda0f4415c858f04be183c3ee870d0772067cc3843d181b6135c3fb8fed0c1e1f7438683b93036543cbd790ae877348d4a048ab8832f05b498540db832e0ee406d858d2b7d036e0cb867502ea0ee41e880db0cca11d401c968f0bae15ccc4092932b7d0f4612f95be877311d415d80390cea0ee41e0858b07a259b403d83ee832f135c33a915909da56fc0ba82bb0b1a097c03c80d7032d13b633a84d722b213ae4ee819f0fee1396b4a84d9a812160457644d785aa0acc304828922d5133e303947a876b18241da44c9818a530a260cb2929bd12e607193e3090912ce79d8da106f63cfa1f6c3ed145a380c50e44b181c6108447b93eb246d1296241949888cf05741e943a1a46a0e8222ec0430d52070c5678169139d115e16482650e761c5434882e52a6657ca22ac1a9073510d65848265187a2634060944518dd101620e8e0882472b0c132812308690e2e15b932c82472e7c091845686ff1674303866f2d8a11f438e80e2834b06ac1bf412388aa2e040d280e308222e7c2a38405174a18b4091838b14a5048e5cf81a501c610145d28ac30bf611545c084110a8e15fc2c6812308ba2e3c34c889482472e7c0d280e3080a2e9456185fb08aa2e0420885470afe2e6c24091a90b225f140918b2c88bb0a7cc828bab2825101622a8b81034a038c5cf85eb158619c42168123165a5f442028b8e834b11545c08b9f158606945d2845d14a6547420281eb13e62e3a22ec1a528422e920d2c677173e15fc2f58ac3034a1634514845d0b22119c238934330be2cb2233c9df0c9a2e7c2bf8ac317361ee459685a5056a07dc136961488bb06943028455041906965cf84551702294c6f981a50ede2e3c2c5845d0b22616c0f5951c88bb294c22a8b810a8e5afc95a87c288af1fdc5d14455887a2e8c3fb8b9e887b10f45d085572e3a2e94316990b173d10f65cf96df158510ee30080d90e2e1df48e696b5087910b6251842c886b2e7cbe38ba0885b277c4a58b990a6a2b0a11fc47f2d8d022e0a8823f0e7a1ba404543f7a0c2419c6ea422d9cc21304a0f4015802a08b2100c01504010fd600a86f087cf005426b43e5802a1e4a1edc01529ed039600a80e487a7005490d408b802a022a1e8c665093d0f3e35f8062877326cc6ad43b7866e06a42c282770b9e174427a95a50865031e2c0840f018d0ebec8581a92d250eb6c2d804284d30b3413485fb0842120c32a84e515b50e9e12e87c32f450e562a9841107170964c0b437f8b0e4a7a1acc64d02990d463108e60869725648534339829a26540a68c4501820534631801300b62c4413280d9291e43d20a6c06d029a0952110d4210ab901b6036811f035215fc0098547066a13dc3d88715002606a41cd890f2cc2249a036c013023e06a419c8013066a15fc2a381a909ee1ebc3bc84350572095430193fb29a21cbc1a5899311ea01b405b84792b5a0884bc7433987362532150c05b0a9a0dfc3ab875082e3001cb3c40fd8c065d6a043cc451442030cc31401384aa004c0438171024203f43fb82a1294648745888c830a7661fc0cf91ea85430a8420a8c4518c6480c51081772e2d0a86610858128422c44641853b26a903f60b887f7175e31ec15080fd1842160490e8b11190614ec2df8f0f30fd03f61509933243a2c440cf80fd19050a86a518b65188a57a451082a118421604a068b10854326ac588417181de0ce43fb85510542067c58885f531f6182c05b87dd0e420a4c0b88343823e57a451042a1854248d219cc7f716c903be16a8459243a3dea043c255010e004c64280b33216010c90e94fe8027095404380ef14ce160c0438bf50026503456c432d8a7e5afa077c25501de2a6c64282592a3a15240f592b50de65dec0dc8dbb0b3a43e4ad040ef8fee2a642a881a330fe2c42043c121010e0534622814d01de0b8433886032fb60d6463d431d99065c9c63d40ef829a2652043c1210ce2021c0778007087e574c003831d124e25ec4c38421132e073429f81c31a5623b44ca431d924e155c310874d132d03be090894d010f03bcb93843f010e2ec45cd8baf01822fca077c0ef186e03045818265288a318a077c11f0ce2180ca3e93e30ee21c5c18e95d30f8e2ad40778b66863b0304563830b84ca51145d742dbb2ce))) (q (ReplayFast.packedGroup 6 0x1ab454e42378fee048cbd789e4837b02a43fb816f024217d430787e70e761f7438680f905ce0afc1bf92532f5e26f207cc0a90fee167426e816f0242163490e997731ea07ac1d9854f0c221f7438687210f0e2cdcae4819f04e227745318087037a4ab414d82bf01f2330c23e92d7141506f6c6f8b5a82df02a427583670c9a298c27f40d584d6652a054c0a9037a02c615b811501b618240fe858d058e07dc90e8079046e48342ad8551050a62bcab9953920fa3a840008243030e4abc6f6803f01aa213405840a9837a1fdc7f680a90fee011c30787dd0e1a036c71683b905465722054c0290fee02a423a816f1fda183c3ee870d0fca1e8423e828b09520584ae480b72d1a06f2151c19f016e52da145c4850a3e136a0b7c0db00521fdc0548a631cb2183c3f287a102de11f43fb83c10b16182403d91ab29d20cbc2048417094e3884071936718d105be1e0858b008e4cdc2148e2d0c7a01ec8d594e9013a105cb8040a9837a1fdca5180a90a6205b43f687ef26161e143bc85f51cb24204588816f0d0d02a60de87f72946036c2c6864d248618443ee87e70e760a2c05482a3162216042f28aec815302a42f295ee85471c8438682bd14c213640cf984f31dd0a2e38687f702462bec2c08a6118190816956848482ab18cc93f8583150d02a60099443175d00a60548155005219cc23c887f01b65084304828b2dd100a6339847910fe036ca108609051600a443b8ce882ab00e4023864d040a5c4c00982a30c161f740aa82ed153215fca2042ed81b600e4b89860b0ce665f48bd8bae82ab036c01c820505465c4c305867302a90a8e01c864d0a9e004a102c62f038313eccb185f30bea65f451f41bd81b606f2054c7f7007219347f684d70fee3fb41d8854f02da65d405486730072036c023864d2e26004c2a7860b0fba1c340e0820522f656744dd4205a6d62b1a0e0c0390c9a004c2a780a90ce6036c0aac047024645ec541412f9dd22f340c988ee8153036c3049421015260643fb80391cb20994043862f09c902a63fb938e808f011c0aa80390bda02a409787f72946065a054c5d5008e07040aa80db015219cc01c85ed0fee0a8c6318a91160e2ea43178265040a285c0b6989a840b5f445ae930b281208148e042a38baa011c01c8673015205540e087f72bd20a8c31794a32fa22882151c155049305b49fa41c182aa011c33985ed0baa070409781990fee27740cf93f7166d07060aa80a9008e00e42f68a792d2a183c3ee87730fbe29e432681c10f9e18bc61091ad002507062a281ab29ce55ec5398a75147613a4210862f264905563018607008605540598b1e82ab02a40aa860332ce018a0aac603008e00e4b16860700862c2c0aa8c708153011c01c86030c0e02a4021962d15fe055462b419988f221fa054c0470ce600e42f685d50152183c3ee87df0e1a1fdc57d8c452be660f40cf910701ba21fc4ee40a981b61fdc57d81230bda183ca0494c30fba1f9c390873b01522d5c09790ae815354f4160978b14162d1454340478c0e17b405480db0fee070407181230c1e1f743ed87e50e1a1e1c38b877d0f422bec62a8c3b27fe57cc01b82490332311423f91af2dae49642ec84272692011c2819736849302a406d81c10bda048c3fb860718aa183c3ee870d0fee2becaf9819f13ba045460693ff016e1f943d087df01c614ec967858114a2328426d83511889070605487f70bda181c30787dd0e1a1f7c15182f50b02136c0e08c8d162a121429d97af14a20bb49898248838302a43fb82a305ea16042f681c101521fdcaf485ed0c1e1f7415182f50b02136c1c38c6316ba4c4c50b438781521fdcaf485ed0c1e1f7415182f50b02136c3b9864d2aaa47d4b5180b700260e1c1a888a32626272a1a8c7db0e2e0994bf08350870f181ca959313221d0d463f287a1313a05841ec847d081e1f8c34687dd0e1a5824b3395f305da44d4127819f292208cc52642f581b617b4303860f0fce1cec3ed87dd0e1a2bb46168c27113e30645c997af09924ffc34782ed01760bd46109313269e2d3217ac5d908fe1c741f342ed93ba579c4e542a3815206643fb86070bda183c3ef816d307a320c29d82498152180c2f6864d00260d9c22084c51af1080e00283ca833317742ef8e1f0cbe4cda09fc62f08fe0c349c998948277655c8ce412f8bba17849908661262102a6301813f18ae02a4301860700862c7cbea8aa3025e0b5409d40a98c06181c0218b1f18e2323c0cc8b75146202a461786310c9a14fcbea8be72ac61aecbba96db154611f48e18013049e067c11940a98c062dd43188b1f0c0e010c2ea847b2faa2a8c5ed89ab0151055647686330f0504fe30186070166010a096cd9901d63d8424b40d38682028e1a88df8800b19d4002860709ba515c2ce866905aa0bc409685eb2ed6028c4a495ca8147034cca280a2825b036c03180050c0e19d42ce866905e20b5404d809d02f6036c0ba812d027e3072096c1610b020554ca0812d290d05565b082a3143504b609688c9157904b60968a64827f2bc46158cfd140504b606c840f19d9035e73e8203070e3a2a002c00501ae04fcc0c815505aa073406d9563008605fc096415582aa19d483b415581b60ae40d78248827f00142ad40d785120016003800526a6073404d862101de02541ff408f8d12) (q (ReplayFast.packedGroup 6 0x2794a6c8122803f138c00f81f901aa0d5408641cf8aa200a4c7d87f72e7215442fa860b08ae1f9a0dbc901146100b6145802c81a323dc071402d81a206dc6a4802d0ece073c1ba836f1a8648cc6a241cf805a17ac8a4402d81a200b411b8d52805b00b469881b70b6635220dbc0d10bae17542f581b707460e346a9827101a206dc1d18d53005a34c40c081df1a0d06de2f58f7c831b247c57d40d1831a0a6c0e7824905460e1c068828b1965034631f802d0c8606bc5c2801b046a55cca9c85eb03c6075c6928d290ac2034410f8cd501d63392068c3671a5213e40688d1f2f3e1a543a281b71a4214542d58d2c81a33dd41a4939b1a42348c042926901a21d3c66a869d2efd06360e78249005a17ac17681af031a498c0fe81b3009a0bd469c8cb11a32332469a81d925c20ddc69f97ad0ece34dc1c78d3a85eb0bb40c681b3009a06bc0fe92630536073c12485eb05ea078c0eb8d25198a347c69492e10ac25eb469085ab0a2a0e3c6bd42f584920bb4931818d036601340d781fd0536073c2f58cbb195e329c65b81d90b564b8465f8cc12f5a145465c42ed839e0a8e15182ed05ea32b2176c1dd25090a8e0168cb106a2341214dc1cf005a17ac2ad9819053632fa0e7c02d0bd60dfc2ad9819039e32fc69f82ed005a190c31f818b05450dfe1c3837f04920eac1bf83b1072a0e1c12481af0712145c1764389835e0e221d8c38706fe092428e85231ae616ac6c04395870e0dfc1248395075732fc65d85170b5633021cac38706fe09241ca8d651ad2145c2d58d6a872b0e1c1bf8249072a145cc41876707561ac4176439583fa0e1c27c8249072a0ec41dc8d63036e1d1c35092e103ba33340058d16877316ac1c343b18bd60a246a443958d620e261c481dd1a1d0e262d581dd1a2d0e1e016828b1a610dfe01683871962092469c837b0ece14c42d38d410a460eac01686b106fd0e1e0f182490b6632ea1bfc1e11a090d460e98d1885eb075c68142ed83ba344a0ecc02d03b6076465842a3970a06ba14dcd3f03ae34a2124c28b04910a66ab9835c849317ac65982491aa615841cf8d4c849300b40f18d30846f0e946a6402d81361904321802d034200b414c85eb051217ac651823700c6341c0d4824913150a663208643257e5e32016c0cd0c82190c31b85eb0c7e0a64144802c853317aca4d428b8bd60a22138c52b303108de11b8ce8823304640374237996603b4680422d8b262c82113c2bf01ee5c32111c0bf279100f6240803c844305ac13d94a6837b06f4a5241e789f21d320ded27f0e65057e0cf958c82b749140b082c52cb10486afa91b5307903f67708d7d096503e631096ad29b902a621f812105c201b48d081a9015203f412e80f881fb10fc09085eb012e027c07e90250b2e37144028377204103f60909573044e088c1ae9625045903e6ca49573232a0d74b1294aa815337cc2294087819a40843aa8f0880db01b40148c57010e2a1c05481212e4e3154bea8afa8153021c543858304b206bc857806d00723114317802918ae154c07c84790152048c13086d5203218841c440a980da03e423c855306ce021c5438259035e42bc0148c57000e0aec4bf92c115f6016c0548dca81f3154c04381af215e01b401c802918ae03e40918007019a516c78486211e1903e62a98a870b0609640d790af05c203e413086d50c424062043cafb00da00a462b8047010e048c12e80fd02425c9c62a816f25860afc5ab8a29303a54c207ec06d0052315c0238087247e0d9c11040f9988a18bcc24838908ee3032054c02918ae188461d897f01b2016c200408784ca01b401c8c450052315c003843f12fe30ec090805b01b2109c21d86c107de03cc9d6945a80db00a462b86710bd6038c57d826501f201b41b384110aa625fc141805b02be001c2478a0b0c422a1c15d815b22b61012036c12115f601b462a81c30052315c0e680f90a7e25fc14180070c42562461d406d95f6038c0148c570ce217ac023855701fa30ec0438a0b00da0324543915b181a16040548b57018e136c0de85a92c2d02a60148c570ce2155c07e80472ce211f405441bd8b024d143ea87a10d1a64e207cc02918ae46840de80f90aae048207cc97f01c60d9c07c8b5726a6048c12e8298837b2bec3a68c5482df17fc8f291e3239503e607181210c6203e41ca8a8681f325fc31884110052315c33885eb01f211f4afb859115f6057c505915b018e30320afd4010f3a057a07cc6310052315c2538be70f363034386977d28b648da054c02918ae038c4bf80a916ae18c45f38c0d0cce2a1cbbe8a0b28b6635c8ff40a9987625fc0148c570ce217ac071808714165f4457d92cf181a224cb63406d800e02a4326862f05c217ac33c85c90c0659c423e80f900da110c1b382b30b9618cc07794151ab606bc0e680050796025c0de823702de079c21a42378f0626020ded7c715f905be06c8ce319ce074c65540f98566038c4bf8c4515f6356c61d92cf2d8d02a63188b570c6224e42e585c90b8e2d4c558937d08761e9a043c97f0a6a2bea014c087015200a406d87f701f2038c0918a0b18aa15042f8825d2ae903e606d87f70c1202a404382852bd2272c3a68a2e810f02a43fb938f01f2036c05487f7005205bc09085f528120994307819f0fba27743868a63046e06f42a780870c5e) (ReplayFast.packedGroup 6 0x364a4786c3006e03ca08fc08113a200d205ace610ecd02c604080070026110a01bc01317ba1d9a009c081002610fc00380152e4e2ec401b96df158d004e0168081016219e41b38013006a02d45878b03124e2bdc241947d27c61dcc55a879b2fa2129c2078ae8816b02c401b83670026099405a8987186e0304a2240b5805a09940408679006a02d4ac384832b06030425c97d104ee307a05ac5fb016a038c4c980d9043902d60408679023e5a1c05a8269019502d60169687084218b401a97d12c5225b2058c367002600540408ba7175a2b1c241894d237210f201bc367002600540408baf18c6001c21f899518f63114b438b10802b02c4326801503fa00dc25180b4817714f43b34037806e054c57b4037806e02ec00a80b1059231145fc95ae82a700542c18037018202c431696f681770054058862d006e161c0d580bb02a65bd400a80b1188e164c2494153810200540d580372e4e1d9c1cd811e817700540d580b10e1e2c3a055c5490825005605580bb0162005458740bb815602c401b801515ee47b458140ab81562a3c05880ab14820b241328037239a1c64a478a82815700b40408677033200d201bc081006e09541ac8994806f00dc48797df124d00de0408035145200dc040803504aa004cbbe896d02de25ea01bc927002b0994164815303f225ec00a87190e661ffc9ad919f05ca0b9c67b964f047a121c1ed80ab014a555a00ac2c90c5a00d438687210eba57cc9ff857d002a067c05d803705ca093c104890f057a08c4c2781f7019500de0b182650e6a1cc439c871b227a1e849ad919f2b56593cbf1824b07a500569ff80bb2be600dc40c82c90bf6099472f9391111a0b9c24481890e6a1c6c9ad8015084a1ed4273899483f30b24316816b23ce0c8c398913d2b56168c7fa41538592230c071899332ce56bc060870b0e1a010489e87332b5633dc173824b02a6101c1f240b584aa18b405a858321fe1aac62596f9124d02d65208a83121e02d454b41a5858a1d7a0b7c581066210bc1d340b18672020604087f702de005c5888081226e1f9c39d816f175e02c49a78b64816300d4588816f175e0204058845704a905be04087f702de2c4454c808101b609542f7860f0fba1c34b30416f9622020406d82550bde183c3ee870d006a579cb674081990a06a40408c25190a0694199816e834b02046128c850b0a004c3168b1b0e2a09cc2e79267066e31220b7c54722fd020664282a50a921f0c2bf82370c5a00d4040816f15aa067c5e580b7289905be11b862d034a2a6a040c32f01021cbc5b440818f8600d415b8271058205bc0358081010a0f8c54d81f91ee24b14b3e92db251107e619781eb283905be16082ed02de18e401a940f1c222a6c1df816f0c7208dc326803505f207e414597c085f30adc17c867d22863b948d942f9856e46c40ba810328d25402176c32f0afe08dc20491610b6a137c2c8800d00850b0601a857f15aa2a6c16084090f750b060b7863923fa00d2145c5910b260eb2138c16f0c7200d415b847b04e2006c00c83211cad09c60b78639006a0adc3e182711536497c7b8967d0562040ca6785912f8109c60b786390afe00d404281f7245a3dc4127967d0b6e4d5c2c895ec846f3124009836723763212106c583066a151c536416f805a5f4401a40b9881a1d9a01ac23705160ce401a862d32162c4201ac035067202e43554035806a08dc5d98339006a2b1c13289e3017218b4c4d8122817302e42bf8583153102e611b80b902de19dc2bf8c8482df02e40b782c30d6505be01a816f0afe2eba0b7c23702de2da411b8a2304e248dc3898c670ef247d4624416f8172128c01a857f14422c445b282c118c618040b7831d19061814a1082551c6656ec106416f96220b040b742db866a1d9a0a6c43b0e1503d63b3825d29e502e607a82ed017200d45d68c7b06b23204b1740b985da0b6c01a80b9085a030c18540b981ea02e40a682db05da05a417c870d2f5e311205cc62d05b60bb401a80b932162eba05cd5df2c32601cb1e972d01721cd439884870e3644f49ad95ab0b32119a17cc7330f360b9c15f82c904aa004ca37841109550bb616d8035158e0bb458742f5856a650c157826301ee0d4c13942ed97de1ccc1528b1081eb0b6c17680f516250bb61768035039d0bb601a82db176631fc12e952318910b6e01a89c905b6073c51142db806a278c4e482db059258bc51042db829a2882161c02d06ad0a960d49964854709ec3cd429b9b3a12744f380991ddd00d601a82370517288c1388b131892580c633427181863122124d1d504e908de3fb834281eb57a457b4035806a1d9c19c862d01ea047c11b996709de265211bc4ef162103d607a83390c5a2c0c61b89872dc2160c2c08a8f05f2305207ac37d006b001c1b3843f00260b0c152803501ea08dc50f40f5884210c43b9879b0ee244f431684832c1a5714c4a4035849207f4003843f054a0d9c009862d05862c0c6308a13130e09948a881671dea09eca0090710d861c4c1ea803501ea1de43f084310d4610943a1857f06750926003843f06ce09240094237846e264a124c24904e20b0c152960308c2068c520427198c2284c61b898704f65702124c64d0c5a560c1f6899b046e2c0c0648a8e846f088c16d42358c5a5d020ecd5f30e2a5d320e7c7f7039e))))) (q (q (q (ReplayFast.packedGroup 6 0x57dc016843f0ece028433b81af01121884b568e6100ae514404a829b099a512424d8477010d02260b886032a6200b421f8767014200e48d0923f2ce2542417882ef021e0d6405180610112006c0fd4089819a06bc3b3808d2a0e391c0448f7711ca26e406c89b0805b039c01c802d02e256d48b980cd096a57dc3019531097a130c15b829d034e53bc2b1820881cf00b40b886030cee033425a9531097a130c07380ad025e191c0d3412f85e60b5a073c0cd00724b742808e2c805b180c0b884b5005a093425e84c30126052c15b89fa805b05c4261843f0ece04bc04c8217005a154c4af402d82e2180c25a95312bee027c2c882bf081210fc3b38039002618bc07393d9245e59c406584190aa609640d187d9005a42a422790b481cf180c04f822f0456039a117c171096a57dc2c88409087e1d9c388868d0aa616ea10bc0a1042e05c405089b7013204bc261843f0ece00e4009822f04de151c4af426f81964004485422f8c0604bc04f822b89da48fa10bc913152201b4cb38a42825f05c425a95f7087e028431096ad025e1d9c04c809f29560c54a3b412f82e212d4310843f0142026410b9517068e05c431084b52bee006c0974217813257dc01196cb025f027cc029482821b40b41038eaa81a700e4c1286f922960432050c0a102e102a628883a90ecd0286050843f1c2a028406984c3097a19dc1158219019a00e421f84b50c060a64afb837f0ece08bc09786211f02085c04f865b015248b40878eeb25420ef210bc0d3096a028426184bd0cee08ac10c8603087e00e41bf822f0532085a117c4bd0682449c1ab82f904dd086615e978c825f034c050920f087e0a643b381fd025e516c2a380cd098610fc3b383f712be0f443aa809f1bfe075c850412f81a604bc050421785f2043c10c412fa41e033404f8d9881a7028421f8299014210fc3b38677025e08ac23b80d2825f028401c860306fe10fc3b380a30682013489384770b1e3d4a050c1fd0cee028404b809b013e02440b8843f025e11dc13b858f07e2085cc2980cd087e1d9c2a9855d01fa257c1e8412f82e210fc0508091013e026c04b825f045e4924947835d004256d409784792d1904be01c810d2e3a1884097422f82e210fc3b380a1013e025c0694219819a10fc3b381fd1dd660dc10c83d50c421afc1e8947684330a1c3b342178432085c15540a182e20c841f183b907c610fc3b38321045e00e400986030142001426184b702ee54c4afb99870ade0a0c8d096ad20123f0422790dd1bca0dc486840a187c60c8401c80a1096a0f9c31083e487cf60dc05381c929050f9611797e71b810f8e21f8321076a00e43018061003a0f8c1e2858d046263d42ae923e87c7163c24840a98152048a1edd0a106de426a1dcc4192e521fa4677432182e20ee425e843f08ee023419041b587b6625c0da8da287b7132c6d443d5819a00e4009895f01960f44800895b12f10f4621f876d28b50ee60b8808d0c0619dc1dc82f9061648fc310918529050ee60b8843f011a024c190c3410ece028c1b1860305da0ee419083cb8c421474a4143b987721454c5a8dc087731d9c2ae83631bf10ed6322964a87631db448943ada8b613cc50696dd136d0eae0a0912702250e9e5d4824732162ea2032d235246e067c032439b818250a214bc039002500b60168296833300b40cc4129805a04a21cac02d29710e3601683f8871300b443f40fb805a03ea1c3c02d2bfd0dfe016925686b300b44a44357805a4ea21aac02d2dc50d4e016968e86a300b4b204349805a564a1a1c02d21ed0ce60169488866b00b49364333805a6262190c02d1f190bae01682ea85e700b4179431d805a356a185c02d17b50bf601697d085f300b4b0742ed805a404a173c02d1cd90b060168f1a855700b494642a1805a580213bc02d22b509c6016979c84d300b49a14255805a4b2a125c02d230d08f6016945883db00b40f6422b805a08aa11bc02d05f908c60169188843b00b425f420d805a192a104c02d0bd107e6300942a832b121458a98c9192106260e78d5d13962c545838acb02d214da0b7cb1f191e31c467e8a3082c75c24009415581260fc20a9c4730025036e3fb8035806a00a408f87db0e2e1f7438680db02aa054c57d8edd0245055608f87e71256115c4a741538052047c13d87dc81b700a40ca4035806a1fdc06d81950c5a17bc0a98b2b2615054e06d87f7023e1f74a8c827b02a9047e99f98ba81bb00b41798179006102c66398081a63a2d7201ac0350c1254842b08449076900d601a8037805a5cfa01ac02d0cf60ae43fb80db0ece16349bb964108ee0374009819f006a17bc01b8a0b0d06280201bc02d0cf60ae49bb80dd033e1fdc304957f15f65484c3f4035946631641558c30802b43640ed8de2802700b40098767006e00545d78081024602c401a840d08222e445d6904b0cee5f44598887f041a295a058c037002a2ebc01b8015129a02c409140f38ece016c1418dab1eda445496040b180261d9c19a82a0806f02c40168037002600d43b380f3124e25ec4c396a30ef61c54b30973f121d03ce0098081006a11e415d800702f206843b380f315ee047c61b40f3806e004c3b38331018252a43bd86c908aa016c0798c6301b22c4208fc05b01b236ac31085531b6100de08f8ae9181230544b682650182) (ReplayFast.packedGroup 6 0x191c322817901ba068420c802c817f0cc43b340a3b0fe2c82050d5a716b100e621f8006803f028c58f8039154600cc00f8c9d0c5a5a6a01ccc7100722efc00f8c9d0c5a2c7c13280a1017e021c01b80f8817f004c2c681f7003e32742fc8c8f017e16442bb83b32622134c70c40bf884e58349ce87ff01ee1e1c67891708143007c0694039807200f617080168073007c64e8105003e327463885f9017e52048eb87ff100e1c3439d82e5049e00e4997819f2be62c7a01cc01f017e0b8464e8b752b0a099c63894810bf252548eb824f0ffe201c38687211c6648d4bb68a31033e07ac0ff918b1545007e031803d146202f458f816f0072007ccaf8012807b02840318267007a004c9f98c56814302845ba410f8cea11ec15d833481f328c4ab1989b18ad034e031803d1462315c0698c9d0c5a1d2c63840bf81f2327201ec03d0272028a01ec03d01f22efa01ec0bf057619ec18e80bf007a058c09740bf817e00f608780a308ea0c2c64e8037191e00f44d3410f80c6558c62b80c101ce043a05fcc8f017e018a00fc9a718ae007c09280d380660a7cab1401f946215f44d3801301a62dd40199563056a43b423b82ab177e007c64e40d398ae28c405e900081472dd4051923701a61c4a0b1c0372ac62a8c58f9661236a536c09cc0a1193904be5ba866715450446a488012821318b42408b470fda170cb5e40fd83ee0e142bb84dd0b3d034e3bc8ef2817f315c251810901fa28c40b380bf0066044464e80d3019a05f466996f88223044462b40d381a6043a092cb7527c631c2088c22318e103f662b803301fa2dd4086c63101824f5a07ec109094603f40b1410998ae5f2c0848c9d01820434050810fab4e2dd2086cc5715460304be58c2f07fa28c2084c1090c5a2f9c6174109890631c207ec0a1193a120462b803301fa30bc2c5976081fb103c1cd40e7820e07dc28282c6807b11ec01e8013020e4a4a01ecc570e5a00f451840d3963e19d4159803305fa28c418e8c570026030ccaf401f85c2113408a80d316ea0ad42c781f7003e0a2c0828c0501ce525a07cc0f905c2005c07e810585922c7a07ec62d23ca1cecba6829f185d03e61708b7516f603e41708b7b23c903e631887310e7644f4ba8804309ba03e41e095630c6903e663885f90ca61644be9863481cf17e463840d38c9a0a340db40a3934e030462b40a18c9a034c55180a1177e028c00980392e122eec0828c2f163e039c39987390e1a1e849ff80b70335039e12d8475020e0adc92982e502c20afc71591088147034c55180a1177e31c415b862f014618ec3398583191e18d43f7847f0e761de43c68eed24a603dc0b08145016e3bca069d21d00f25b2402181cd0a962c7a051c62f01422efc5e980a1177e31c417e8c2f0b1218bc15b99070eba1e14399925301460584199847901a611f477680f72e320512069d5310bc21b4a051cc712eea323a050cb1f027219d458f82d50cd21674084408980f23842043c58f08ee092a016c0a30142188433b802d099a11c423b8645289202240438367251e034c1c0836081a70334009802102224ecc3aa90cd218e113c7df40a1811237e404380a11bf20d9c1ae40a1872a37e2044c6150c32433a043c36706ba0d9c9478677005a1334322832706520b040108677005a51248a0801d099a11dc324836700460d8cc128087036a363cac084f3059248bca45825f01f1021e310851d06121afc96a9631010e06a47a8402d86ce008c33b84af0112433c6fc8619251e0d7419395b5036a0bb41ac802d2b0213cc0508d8f059248bca4582550b1a03e2050cdc33121022631083670112028c1ae9141276655cca2d81a9204237141bb9024811318541b3802301464a3c1ae832705da6224016d5470941008e0b8843f0ece00b407e810d014602240868171087e02841ae8023003a0c9c0698603035a07b46e040d382e210fc1ae801d00460d8c044810d0142188428e978881130224048810d01fa05c425b802d087e1d9c05080a306ba0084ada80d3028203e40b8843f01fa0434016876701460d74ada80e7014218849d981af025d043604b8171087e023407e80e7011212bc25b802d0ece028401c810d0c42465424e810f28a2035c7778125025f126c0434125811a06840a082b72b65043e0b8810d0c4205c421f808d01fa022425b802d0ece028403094511dde006408789b6821b05c421f808d01fa039c04484b7005a1d9c050803923423854092810d00c2514400c801d01a60f140a08e47136e3bec4da412582e210fca83410d824a04341ba83691d7240e4103834a821b0f6c086836f1d62081c8194125824a04bc1b5909d205e081c757412fa15a40f41038ec8824b3ad485182072069043e069814081fb05c4073843f0681039e0b8802d087e022425784b70072039c03d80fd00620a74a07831f29c20eaa07ec58b0305039e07e81710c4200b421f8767014206bc073810f06c64bdc94783eb01220f2a087c1af019a165c24d94dc81fb05c4066802d087e1d9c05081af01ce03e497b80fd28b6126c2a6812481f306bc06681b528b6126c2a6903d1b960ddc81940e7a22a0d0a044c1712bee180c016843f0ece028433b80892552545c80b834101ce48fc1418e2d2d5a03e42cb82fd0935039e0168677011205c421f834108ee05ec266408982e2)) (q (ReplayFast.packedGroup 6 0x4a17bc3c100250bc61e1801285df11940094107820e004a176c42900250b9e215801285af11d400942cd88e2004a027c36d009d0b1e0368c5881430adc050404f81d6013a160c0cd1c090aae1a495d682bf4874021993302be007a150c57f003d0a7e2ce860700e50a7615c858d03ee27b214dc5470ecd06960d280b085333fa43108ff885270f743b3428d89622852145c26704ca034a11ac2352ba1028613692da801b0034050401f801a007a143c00d051509be006845c826b003409a412b801a04aa0f9c00d03e509ae00683ce849b00347bf4063801a018a007c00d001d014e0068052848300341204237801a5cc2021c00d008508d600697f884670034b90422f801a587a116c00d2b8d08ae006958e84470034ab14033801a00ca10dc00d1f29085e00695f884130034c864207801a1bea0fac00d2ebd07be00689e883d30034b2441e5801a30fa0e7c00d161507160068b608383003463641b7801a2ce20dac00d177106b60068c10834f0034578419d801a29f20cdc00d1839065e0068b94832b0034615418f801a28aa0c4c00d137d060e0068ace82f7003457f4171801a2a2a0b7c00d153d05b60068a5e82c70034554415b801a2c6209cc00d178d04be0068c34824b00345be411f801a31e207dc00d192d039e0068b2681bf003462f40dd801a2d3a06dc00d149d034e0068abc819f00345ac40b1801a2762051c00d146d020e0068a94809b003450d4035801a273a014c00d141d0066af191e480230e5c009400d805200443fb8c8b0162034c00685512c861f743868721003200d40268013010662e43ae4083802200343fb808316e663bc59a825d019d020e05884750aa2034c15e800d0fee48d40ad819f177a57bcaa280cf08fa093c119404d805200342a896430fb644f43ef80110fee060c5288c31185a5d445c94035857a11ec04283f301be54e40d9804d0092020c59f40198162034c01b8029001a1544b2187e30d1a00443fb80190526067c051813916e600d4242401981b602c40698037005200342a896430fc61a342c6801101f605b406f801901ba06cc19e8ad48033021423d82bd00320cfc59f924715a9037e2cf993081bb021413b847b004a06cccac8237223a02b498240d3805200443fb8c8b03810046014800d0c12034c2ad81cd01ba09842cf81af01620adc149819d05fa11eca88830105ee0c0c00897a503a9037600681cd0c12156c06981af05125bea069c1f70b1a02c408a800d0c1260642ad80e72c861f8c37a80d32d9e0374a1a807f01bd03760cf81f703fa093c11281e503d24b341778a6f20f9034e304800d30321fdcb2187e70ab6073414280dd271a08b42cf90f0816300a43fb800d0c1262f4316981909e9029eb5b8a16810357cc91a831680ab096412e8a5c806b3c045a6400d806a00340bd40358fee00a47f680351916065a028c58b2ab25c6c1c54035801a182400b80550b1601440149691006901563fb80292e9213ea028c47705cd00d600687f70052034c34598bc801b00340fb805103de1374014800d00a20e141df829f056a1fdc01a91eb1bee54e42f385e104d659f49a6835519e62f2c0c44051801a137415a81f7025e483c3fb8fed005255ccb7680e700a2073c590823515d9014626e95732dda07dcbe28385056a163412f922d170a0234022818f01aa5a240b7845f05d6144c808400d8fee00a401a805100aa021c08f87e50f4202043ed913d032a129c20487dd0f0e154474d801322320ecc00681c50b22482c5bb8c732f6228ca040c7f7005200d40288055010e3a6c6ae40558052014415c858d052601541a880810aa21fdc0cf80a30b1a0ae41a8819f0fee029c241987f1629029e0cf87f730fe2c1a040c7f71fda020405387fb0aa2182c3f287a101620b341ec8aec81631fdc1ec8b4c814f1fdc2a897d9299502063fb8c31234a324202ac0290fee322c02a85513172546a02ac7f71fda004c2c684dd014e0154040848b0aa2182c90587dd0b221e1c09240818fee2d7450b986b0f71015600980a70fee014401480371aba020402880370026029c3fb8fed0052163426e842700aa1544242913b0c1501562c682cd00a9029e3fb8fed00a2163426e8ab915da2c1c2c0860f084e1b3489d89cb006e2c52028c029034e01443fb80a7038e5e1c0cd87f71fda004c2c684dd32ee15cc0f583b3232214a4298860b0fba1c843c391190162122c0b88b0681631f9c39d87f716ee2f049a78b2080ab1fdc00980551aba02c408f842702c5069e02880290c12069c13b93ad0cf9069e00987f72f0e073c55c8b2113965c0c58340518fee00d474d80290fee5e1c028819b8b2244fc3fb8bc10aa262e439b4171874e44cc5ae40558fee55f4590405180520b643fb978700a2073c9008ab916420154576405189ba16342b983c332ee05c401487f7006a0d9c304811508ea0ce433e84a302ee106c03c968d28ca0a1485b90bb21863a5c1fd8050830763bcc1e417b8c1256fc00b417184360af44ee416f856a0e140fb82a082c71f943d087db227a1f743c387f70026357422883b325de1644a5d8c9107b230c209cd23d0fba1c84386975500ca5f5a097c58d13d90496bdc9650810704949788083036504960fa8e1a820b0d4c00940f9955e2d4206ecb1d177a115c64d40d39abe26f2016c0070ece) (q (ReplayFast.packedGroup 6 0x65cc03b980305e259f2090c15305ee0fa208dc37101bd042685b833d2171022674e8fc302363cb2042d0c91bce0cf4869407f8e765a6203cc0b10186033a00cc2a1010a11e416b862f00fe00640448079079a06d203cc2d708f218bc03f808500320224186802500f204241e68484821318bc147834b284901e631786350e761924322807905ca049412b875f02c5022603f802505ae033c09180df058a01e200cc47905ae18bc31a873b0faa1a3431d804701120424091801901c5042623c82d70c5e021404487ed0f0a01fc32292d7076663d408481b5045e5432084c62f0799022623c82d70c5e1fb43c2807f010a022496b83c92cbd022620780e2810b0b5c31786350e2a009423d80dd1b26007a03cc7fd2a5218bc3f6913d0ffa170c03c407f80fe11e416b847b010a065423f819a810b160431d847d008e19ac15f847905ae18bc32280250c920214044847f036a1d7c242408985ae18bc32280250c9207143af83a6810b18bc31a87150fda48ac042847f036a08141d0816f03fe457a042c3a7274a020a03fc47903d20b5a03cc64522a6195c2c8983a80770cdc2994025810a009400f803300fe162c00982fd0cea07a42c3847b007603dc186807880ff00cc00f808900fe03f62c382b7165e11a4090806b016e041c16b814880ff01fc15287c2811300940ad801f006606ac04495f281f70a7c0214089804a007c01981ab0e2a08ac6bb407f834e15243654025801e005c03f80890c9a00940bc83e12a12027c144957681130224007801701ab0a7c1bd4089803e00cc0d5807f0b16161c012862f04660e0a028c5930085009623c82b7020e004c01282b10ad20c0417381772d99009615b810701aa11e4044800f04da00947158179002d00ce0078033002d00f6cb68f8a8067003c019835705e6162c00f819d076e05c2019c0fd0812003c084803302c603ec0b8803d069a05bc103831708f60144113803a81fb003c0b780fb021200cc0b18481007a05c407e819d08f600ec07b9351275503f600f800f01fa03ea084c0fb001e162c0ce8207003e03f60b8816f010611fc1a240fb801e05c40b780130b160674103801f066e020c1dd87b70ee60ecc3cd96a106050286213823e807b003c0b6800f007901e601980df001e05c400980790086164c19687c1227a527424581e480f301e403fc2f3010901e626e803301be004c0718481001e05c42c1862f0fda44f403c83b30ae6164432885fb02f501e600781710b0600cc009862f0c6a1c5406f80e30902454c2e896688027041c009403b8066004cc0582b702ea051c046803b05d600cc009806303d23dba01dc2b702ea0ab413696cc80270adc16b820d006600ec17980d50112004c17393d10049004e15b82d70112035400984bb1c560b74b40403b856e0b5c106803305ae022415b80d5007638ac012849f002100ee0ba867c80670adc199807f0066041c16b80d5041a022405089eb00f25acc715803b013a111416740a185ae041c15b830306021974bdf408985da0bc41804033801e00cc317800f00fe010c00f84d5303208d2042c00f002d01fe007829f002d01e61c580250cba0042007c00f03fa045490e81f700f260640e6855b245a03bc142800120fa3a841218187255e025c6f6400f80fe00dc16e932100fe003c08380f7006e02143c488010b1a03f42d783b30b224bfc06f81232b5605ea042d1b504c6576c044400f856e2e2403f8479056e003c2c7808517aa08740a495b522da5accb3e9356801f01fc0bb807f08f231f405b82b71c560afc01b96af04da003c111801f26ae29a413185910492037c119994680ff01fc16b838908b219f203fc07f003e15fc050862d056e16340fb82af050e0afc22c87590709028603f80f70142007c0f481c110064e7496c8042814301fc07b862d072a088c07d85af0b22028207dc395044601fc07b82bf02110286a1887ec80ff028416b807f0cfa0e2203fc0a105ae01fc94940a18c5e01fc00f8395025e161415b858d03ee4d5c1578263057e1164a128139033e57848af407f872a01fc08381f709ba16342bc807932da55cc708407f803e0e5409785850086135407d838d1ab201fc3e187a9046654da03fc1f7014216342da96670b22093c03f8a68872b021417e96c90cf90e3620780fa869f0d3c86e4303820e0b5c181438581f606d4355815a87035bdc2e4959084970b34125437f83a63c221bdc043003e0d5c5f94379843604e40fa90fe86ef2f64a4f437386e63cc21bacd9d067a3caa1b9c3731e5248247958327067e367404c8f2c86e70c7c1b18f2a86e3030c051436fb216007a1b6c7051e810dae166838c86af0d5c1b4d49b00460d9eac0862d06c3642ca2d4357816e0d5c33d817908f2559cbc74357816e05e423c82bb028a5e3c33d80912cda0d5c011929086af0aec0bc867b016e5e3c0488b3a86ab068c0b8435381220c3a1a8cf6b01d23faa1a7d0e1089e3f0a1a5c1a9003d0d2624182c90d5d0d1e19c90e28637111c18d862483d307a407d847f023d0cee1b3833a80bb0d9c02e434386d21d9a19fc36f0ecd0cf61b6876686730dc43b3433186ee1d9a194c37b0ecd0c9e1b9876680b7016c3b3432186ea1d9a18fc36b0ecd0c761bc8766862f10443b34315869e1d9a089c44d0225004e2358012860711b4009430188de) (ReplayFast.packedGroup 6 0x10e12e816b29e25294241873304f60b1a01dc54901c631a45da93e308c657ec13d8319090a258c131873323ed005e00b97671345005e2458016806709744aa4029886a2c5c2418b24804b58c480f851d038e027cc5180b4803f0ca4869401580020054808809f038100661928364802f12044c44013801a001c0be91671cba5da447f400f9bd2432c19e90d4801b005c150800f0096006400f807901b6037400691b5002660f40df401f8052007c00782a10c6a1c5401280e3031e5ebc0ad4025801e0a8401487cf0eea1d743ff8017004a03bc0fb858d00a20a1cb0681e5009a030cc4f8194804b00a400c82a126de0092014c01705660064316862f0052058c02180128053006401485cb0b9218b4007801701de046c0ca819f0f9100a6316801702e203bc06f40198096003c00b81fd003200a406783550566096401d862d0c5e00cc06f81ad008719d40a9833480770064064817a8033012c00c81c50032003c00b82a1009a073c06197d501f600ea00cc01f0096005c00c8053090a056c14f97d50085014e00c80130b16005c33a81fd001e0a84029829f047a010c0a9813f03e5014e0fe804b001e01e40bb4019884207f400782a103fe35d400c401f802e007c029867b0c5e0daa029c01706ae0a841a594de803f007c00b835700960a8406a8297019e07143179894803f005c1ab82a1003e058c9ca834c803f014c03180df01ce099408f88b10356007a031c62d002e0d5c15094df0e7e0902029c00f0542028c316801880a3003c0a340358572163c12f9870804b003c0b8823723ea020a00cc0350311003e00b810f0542003c1a591c2801f009400c800f019e030403140258032003c006c2a1001a086cb7b4019804a006402881630cce0492028c01706ae086c02880db0192034a028c2a10cce05c40b7810d0402020a00cc21b003100ee0ec803a80330a840294017802e014400c81ef024605b41d3801f03561182028c019002e07bc15081830e7e1634316862f0c6204e40db801305ee054c0f88268802f005c0288019054201dc2c6821b00ce028c10481a480cf0a8402880770436019c03840518026162c00c807300a218bc2e582f731ea010c05893e7003d02c600986310162067cc9981a30311014600c807300260f1c3268071054218d439d80c50312096c87f9253034618d438a923526e20142062c01302be006415086350e2a0d2c095407380e20dbc061818480e301c4039819f018a004cc998354818b01cc038807706a901ce12e8071003200a4150807301be01dc31681710c6a537c8af823b15c61cec38480bd059613041744073854205ec9b895f30c5e1c3414b87332c0e038a038c0cf04ba0a84c26817a80cb0b6c039405182a21f540a194df228e084c062824500e20b4c395869e8033009415080650032037c09186ab02f50066150828b026a01940fa801900a204bcab2834c825f07d402886ab06f2058a028c183027205b42fd812f032e17ec10180510b5904be31886350faa16b439487610b22164c956804303d613742bd801f07660cdc1959416803301940fa81350c620a8400c8183027217ec31a85ad0e5216442c992ad31e2010a00cc06503ea04d400c812f02762d140d3413b857a00640d8412f857a0a844d586ab036204ba032c013026a18c415087ed0c6a48ac38a813b040a01940b642058cce04d209dc135054218c431a87150faa050c00980190dd604ec0f5932901ee081412082a10c6218d438a87ed245601940094205a81644b405b8e23069904ee00991c3033e0f5c1204135854206dc10280d30276036c00980d30b1604d4c7a82f70c5e032209ac135008504ee00980cf0542163c59e801f0c5e0bdc0e298f52272010c197813a840b06dc06986ab0249080e2fd86310fda16b49158591052a07ac67c420195b608020ffc62d0b960764cc980a283b318b408f419d865e04820ccc2670842174cbcc417788c25f240d180da825748d403c8278821f043c00940dd875e007a039c29b0b9901a60bb968c8027004c025c63106dd00ce2e5836d04e5004e009804b0066067403485c70b9659a438887ad26fa007a034c033033a03240d34033802e009403982230066171c2e5829f00d2010c2c8853f0b6e1f0c3e2870d0f5609d4b73824c806704ac01980dc8257068c5718035ad3600d206ec1d9069900ce12081a304ca00cc0c4989b02e101ce1278203042d01a615982d5025601ca025c01301ba036c0d1801f045a45fc19b80ce80771cfc0e74013802618bc01d921d0086088c3ea87ad00d2007a01dc0dd0446004cc1e8775019e108c01d84850ce6066403c8433003d00ee067801301ba163400f862f066e00eca1b98f70085004e14b858d0096004c15a921d03ee0734c0c855b01de0a14000826f1fde026c700404b803e0a5c11180dd090a08b4025823105ae01e4234404b835206dc9e2804a837f054c18540eb9b8a3d5c0758f0882bb434c22590e11ed61ad4201815d087202941e981bf124907a615d817522f9062e5c2818b228905560aa841c83830704193833f1bcd07061a38dec836b06d46f08339218906d61a183311bc5066e1ba8f28832b0a7403b4147823e051c06f41878b1e054cb10414786e247d203bc2dd001e07dcca180771c2248b48c9809701360a14135407783ee650c13682b5055e)))) (q (q (ReplayFast.packedGroup 6 0xf4b9c80a700ca0c5c812800d2ed619e40d792a52ae60ae4b77857d0f7e0d74042406586ae05cc071403d80a2012c01680170202276c318803c80a30034026976b009600c400b805100ca06bca9c92a52a5e3ca419882291b39019600b80cd1e1101460069427002e40943f9844a809b0034bb5804b006200b400b81a30352322c026805100ca0c5c03980b900f2021c5a68c1927c625c203cc91315224f8cc104073801a322cb7b848530fa147c80081531c4d01960069427002e03342254051858e2d5c50590af246e1c54ba68c0d010e038c1078c3a809b005c0d4945a80970034bb5802d002e012c0d181a9009a0d5cb9c80a700ca030c51380511379019607190af00a30c5c96c8f78809b003402581a92ed6005c028804d215e03344bf82290189013600681a92ed6005c026981b162a021c1a08aed019a02fc794404d801a06a4bb5867904ca4ffc3a496110e2602fc3bc843108420194c3e804d184d019600681a9059a09f45258c1880a301443cd870d0ee64ffc13a959b15f50146006976b062e067c15994270a6200b433c84a7095a0584187824f00a2097c1284051801a18b424093750afa57c40a9829d14f101360a982f88097003402594272ed6005c0668f09035e4a9470a819b0a2a5f12025c00d284e14c4bb5801706ae012c07180c3144e28542bf82db2da24672025c02d002e012cb9c82470079012e00b862d0096642c053404b801a5dac18b82b3284e14c400b8679090619b425382bf0f360c1c386824f0f9615fcaf9818c807b00b400b990b2e7100c604e8030806b005c1ab80cd06e500c601682df013e0c12016c00d005a06bc9a991a10062157401a804b0c6234240d19820806b15f4a9384ce8063003401681af2342005c003976b074a03340e683ad00f20dfc000402d801a013401693532342005c00380510062103c18b976b074a00f401a8005032625cc065897112d606644b44035a6a6005c0df8065307a46d4040819f0069019600b80cd0afe16c4a2d825f1e3d00c6006804d005a468429880171a9600c42bf806d018603347964051801a19e404f809d0cb501360269353002e014403289d70afe118c0654065801a0134028802d0046005c31893e32f9201cc032804b0b02160c50089bd037e0aac0518a2e80e7003400b976b11ce019e3a68a0c80a34d4c00b806d022e274a026c01726a6285c50289d50afe0434479404b801a00b48d08531062e00c201ec017019a18c4c718cda806300343018082805b003400b802d00464d4c1468484805b00340119353090a099c07180c32f321c4c3bc8431084200b4bb580312f8e10d2018c00d004631a2016c00d00464d4c242800d0046038c30186790d72125419782db017e309c2c5812105ee054c026401782ea005a015c9d10019005e006867905760c3c04b800d002e00b41a082bb0cf20c3c04f8091000e02d4221835d2b6a4ba2010c3772191005e0068021002e0aecbb58039005a19e41878115000e35fc04b8091301e050416b95b525621484cb687d3039236d41a780010056074c03a402b800207540e983991cce4b248104021801a0aec0ab4017801a5dac01c82bb0cf20c2408a800700424d4c08382a7301600c40fe81cd026200041d2838f07320e7c01e81370266019c015801720f648a474f403d801a389c018c00d0cf20aec1848021054e041c9a9976b005a00f43228030807b5394270803c8063003401682bb034219e401093530072041cc05810306a635fc0a595b52ec665b45e6803112e2248407e8908806306bc03a80511edd008600680f7007200b433c82bb06120c3c15f8007006246841d2825f012206bc0108645029602dcc6080cb090a01d4039981b3042012c20781ab1831008600682bb0cf20c3c048825f2ed600c40e68001000e46841cc83a5325a027c01c802d01aa1c7c0898521026600840ae86bf32da2fac4b989212faa2422018c00d0cf20aec1ad402d801a19e415d8309061e0afc23d802d00725dac17e91b101ee105c1c3809703d201ec38f80b7256202b401898c10392044c1f580cb090a0004177807503a636da016c00d005a0df206ac00d0cf20412025c1af00960364c3c8f5680e714c41d2839f00e5034e0068399073e5d4a031c05b00c5033e00686212a0e02640678f3f06423cea067c31f06863d12062c05b1b3900b600682bb005a0562058c00d0cf209da051c31708fe17f418a947f2f4d020e9ef997923f501962bf82db2c4e019203cc1af019a367424d8dc480ef367419c8f2a80e70034ba38bed0c4238240768f8480e365b41a74067801a19e435f80970cb5014e00682eb04aa57c4ade871f05f6014a031c2111b51014e066806300a6019c24280cb02ce3652033c053019a019c0d7967503c6077c6cb40679b325f9c7928d9b1e423c740f082911e0e3b9c97d810a80c7018c029d8e30c62014a031c063019a09949ff870b0e2e019c50288f103f206e46cc4067801a4ffc3898779019a001c30c8431083e07b46cc4063938a2704be489c680a713cc4db97452d35007e0e09209003d0146128848130f90136b3d841c803f378c0e0801f21b1012e006860101b2099433c80c1291e1b0c38c80f111c209fa021d4ed2889000e060827b000500ee01d800d0a6246842a48043074e088461d40438a92010c091820b1781) (q (ReplayFast.packedGroup 6 0x8c2cf81cd05ba43947aa89310b2624b2019c0051c3a6462018c00d019a11e4ada867704ee0af4a3286a521920ddc21f972706ca02a2010c00d087e00c4846809b004100c600284a30066096470e8031011a02540308e9d1fd6009c08e92e5029e3daa018cde72c8a078c0ee90e300620d0405a851d06c500c600680050cee0b0c13b80cb155a48ba010c005001a02dc221826103fa008498283d080430d04010402b800a016c01d8dec8013003414985310c420a649f0833d1fcd001e0048031000e001409180e3300e00ac57d4007806e00e40038043800a0034b8e855700da02cc57e4007800a003401b80310072048c07181692e3a155c0e680068073001401880e301ea048a01bc0051602048c01880e302d2001409194a7006b1c3499882c6806300c4006802316020b1c002800d0246097413280230a9215fc99881a9054a5f1c05587110f8631743d685bd2e4e0cc427b4031806200d400281232bbe25fa01ac00502461fc4018c10115f500b602d86c52949002661d800d005a038c0118009188100b6002802d0062048c01a857f0a921f3201ac005001a0c5cb8e8557016610d2018c0050afe048c0b481bd294a15243e6862f0b8e1ccc204840f0f52304ca9b858b033900b6002862d024605a40de402b800a18b40918169287253ac2bf8509236a1cec3708e33064628f41748ab1057e093c0fb82f48013001409187f115e9001e002817d019a0a0c77b96ab0001001600680050012001c3108031005a25fc0d485490afe470c01580cb262e11a468a8051035d00b6018802d005600dc006857f0a924c5c0808469075e17242e59581029a13ca016c00d0062001401680e30cf20b1c61d8afb234614d45ab82fd141500c60028031005a30342bf81a923862d2c5728969180e14d44ff80fd08b229c2018c0050b0200c401a81a923862d4c01b8af501fa2a0400285810352470c5a9810101de310201bc005009a11a201ac031000a30ea018c005005a038c207803112fe0b1c57d862d0a6a02840648a0b01aa16345434031800a00b4071840f0b0206a48e18031019600dc01a84a6806f0034002802d01c6001c004861908fa120cb388984806b0a943cd4031801a15240d48009000e18840188035207a026404e8fd6806b003400480070c42087c01a8f45011e03a404a9746806b003400480070c42026404e895e806300342a481a90012001c3108031043e3e1404c8db112be483c17f812c8063003400480070c423d6a016c00d001200c401b80cd007200b41a08357000e18841088f39019e018c1bb4031801a00e4016834106ae001400480070c4206bcc3c821100620ddc819402d801a001c0048621010e00e41ab8005035e0844c3c8d150062248c06483b0802f1ddc3d68042800b003433c802d0c5a18bc3188185018200d405b80cb05760b5c08382fd002e05140a4800500d624645978930806b00b40c280c10c62638c01a80518c5a03bcac04035801a00240168633000e18840d780af070234542a4945a805b014401a802d01820d5c06182e101a223bc404945b066e15243ab879b0f860fd2028c00d006a00b406080092a820d5c003861900a626744b880510196031c26d8be70b221e6c23e95a907bd014e01680c10352470c065805188b2003401a8009005a03041ab80070c4206bc057804b0192244c48889090a92103c19b903d047240ca025d90b125500d601680c1006a012c0068679015e470c06582fd06c1012e01680b106c100d6060857f165602c4a2d402dadee160c2bf802d006a290c006857d000e002431086790e92041453c81530e3e44540294035801a15fc2c0857d2b7a00d43a4815312e200342be95bd0b0215fc01a874902a6659cc35403580122bb40a9900127da1dec38a827504f2098c0cf8ab90b364c82016c00d0b0215f401c82f3019a00d415c808704961d240168920806b2cac0068009000e18842be82f3019a00e453c84770922018a018c00d0072001c00486211e1a0334a2881791fad00b60068009000e188407f8062802f003433c858d02090026018801700122834279806502fd0026039800d002e03340258f2b006200d40288039001200b421c849f1e5d01ce00b80cd1db5019601881cc809700340038031002e033401a805107220e3c6ce8f3103b61a6a01ac00900961084018802d002e00d421887710ef644f43be8715039a00045f297af289624b449889292c1a120c28397a6806b00340048421002e03340188007007200d400e8d9d00b23cac1ba831511f659bc4964059a5a655ac79483311e59012e025803113021d34491404b801a002400b80cd006200b4028803901c6012c7978483142233f4580404b801a00c400b80cd00a200e4016849e80130024025404d92f202f45024009802e00240608310801300b400489910202262a004c00d009a00e4016801705820334003806503fa04c4298839f074a0e3c1cc8f2d1b3a3cac7948059318a4bcc189874700121d040398f090352077490b9335067501ce00b80cd00624834048800103ae3c7a032c017019a06bc13e8f0880a30074062404d801a005c0668031000e110c21a8357017600746ce805b007a262a00ed783013201847948f2d003a0d0c1af8f2a809700c421a81e715e900f616d876880630034bb5802d002e012c018804d00a2) (ReplayFast.packedGroup 6 0x385403092c128a251240a08ee3006201a400d82b7267607ec5e680d7019e42144844009801e002400580a301120bf41a04009801e002c0518009002202d400980190016028c044835d06c60c6cab9851d00f90066006808928920f840884009801e0adc0058479022a028c00684b50986027c00c8009006204246ef401986ba56d4049814a80130afc00580a3001a00246d6801900b6007c84490d700be022c013848d00dd007e19e9087219a100c04540199b5637ac6eb8de305c610e4013400f80160454051800d003e12d4261800f00320344061805b0d7e3dbc6d595b508720d746f14019801a01e400580a31bbe42dc19e831d21720064860400f8016130c25a800d00f2128cbfd800f0d7e030c6ef8f69217e3c9c85c8fe5014a10e415487ea803f003403c800b08f2028c00880130042007c9528029004a0d0406880c325be03b416880ea8053003403c800b014648240148de301d2377a014c00d00f2002c051805b0672030c85c401f8016028c044831b003d0086008800b014602240da802106360d8a010c00b014600440da8019810e0d62009c00b014656d4007835d0369003e00580a3202d002e055800f0152004c005841514f214c420480190c5a4f7c05380130812002c00c862d0b2601549ba85831541004e0538019001e00a401080128053002c0d7805304fa037480c4021811211f424580208027002c0d780530032004c01490193036526405f40138016014c00c880300aa06a480c400b806e002c00994d6806f02ac05e809b013e003c04495512b85004e04b800f011202ac01b83a3002602341da97ce806f004c00596fa8027015c04180ab073a00fc1d18393014e07f405e808d012a167c01898230432134424f8012801700dcbf38091039a0214027800b228900de0e68085009e18e431e81ba8033003c00c85310151006605580bd21d200dc00c859f00a600c485e80a10b5e031a050c0ab003202f40e6859f014243aa055c00f011202a402780850ab900de01b80a7810a013c041c089001d00de05e80370092097484740578152003a01bc1cd017a00040e194d700ae2c84055804c803301ac053400f80320214053804f00d618e431d8037010664f4008809902aa003ca6b86b12c99020e00c80a700d6027c008809701de4f3c07840378032029c035851521aa00dc04f8011012e03ba01bc019014e145c0008085009e18f431c908f29ae00dc0e89026803302f44998019017610d405e847d1a9e03cc0418c8d192a0a94b19979a81e7120cc858c9a8033006405dc0bd0b3d006600c81cd21d5006600c90e9039a02861b18365072655ccbbc40198a62028431c80bb017a073400c97bc81e3432c1988de881df0ce46f440cf81de033c579403b8c7618f43524005800a00ea011c00514b10036011800c80ab001402a40ef800a03e2076c00501e503a60028abe81cf10ec00640e1800a049a06fc00d000a5c7206ec00514a9036e0028e1c81ab1fe400640d3800a3d42068c0051589033e0028aae8197001491740c9800a46f2063c0051575030e00280e0817f0014bd440bda2ce003205bd6c1001902c6a37800c815b468400640a98c560032053c6290019028e21f800c814345a4006408f8ce20032044c6770019021e30a800c810b18140064083800a2eda040c005158101ee002812280f3001416c4073800a05f2038c005129d01be002895480db00144a8406b8aae0032032c0051599018e002891c80bb00145654053800a0982028c6250019013e313800c809b00145684049800a2f12022c61b001900e60028aaa806700141414031800a0b72017c0052f5500a60029046800f001c4e24027800a0e9a010c2cd098d004600680050022352c010802701ee00a4812802f0a62155c01881a910ce014c846802322ce26741cc809113165a0c99a81870a1900be8718029204a077c0f0908d012e379a014c00d004200a42ab862921c600bc1c88de703b6483c000402f801a00842ab802f03024e02017c00d0042155cab9953921c61814000852b03b6178c1388de6805300340108011005246848b3992d2a7206bc06983a521a6491c1898de7009a3dac796802f211a073405282150002017435b9078805300a48718f6b0066437c0109539071e034c1d2924721a6379c79684030872013a019c00d0042438486f843f093d00a60068005004214c43de920d0002167c87282dd093e13f47aa802921c1009e7e180210022014401c8033006207f415a8053035240948cc81b3007e009c02280491bce3a74044806f24b60172029c011135226942c9859f21c900ce00680050072008400886050aae1894019863b147100e67e1803900a3003400880212342459c01980d3074a07f46f3802f00a23fac02e86970d420134846809102323a72026c00d0042459c8d083a51bce155c0264051801a00848b391a1074a379c2ab809b211a0136b2281dd241a409201cc00500220384c8e40378f7e06ba010d0df0886004401040318066004600880311bcd004686f800d006e00e4046809525520e948d083511e5a5f94ada80cd015a60bcb3b849f00e2004201bc095006d00e6006809521be10fc01bd45106a23cb2018c0371fd6026c018908c806f015c5f6403180ae59140ee920f2049008600680230cee00cc0188f2d0042189c302800d000a))) (q (ReplayFast.packedGroup 5 0xc0318027002e01ea001c001001a001c001800f00160c5c10880110132107404f8015008a09dc00940159bda404484981dd241e40a2007c06b015a01bc080807080070004003800f000a000a007c00d000e002c18b80110132107404e800f008a00aa007c6bf04ee04a405f8074800701ac6758026800300340038015001e000c013807b000246e4010400180ca018c2fe93e328fa00e43b88773039a44f43be879b00025e9c283960d009a03541ec80808007001c00a800f000600643a68981086a0d240144019b0ea248a001c007002a003c00184350e9a249415196fc8007001c00c8015001e000c00d9499004a073409e801f003a00042e38633196a06a40eb80b709e1007ec85801d8e9a269200dc4210f325bf2001c007001e000c00f4015800e0054007c01b01c60074494840b001d00763a69967133d006e21a874d1609003e18c81a9001d005623e801b002a009c03d801d00c6005ea3e80c1002e017200ec01d00431d34036401d84ca180421080d928fa523c3b8871901ce0a040e18048802b005400e8021005300a4023808f2fb600d4c7940298e9a10d4cb38c5c80430084012c74d135900860e680b102fe0afcb1789a4803b007400fc92d016624aa00ec01f0006007200fc0431601000e0b5947d15ae000c3bd81dd00fd00765868af5124a011c04797da8037120c01384350e9a2bd41108924802b001c00a841d0022006c34d4015801a00640e6800b003a09dc02281d5002a55cc1af401d80a61574808401b81720c5c3c08c288033025c0058019074a157200cc0190036072c01f96fa8033002c04c8011000e01841d2839101be073424f859f04a610d47b981912d15004e0d780af01b64062006c009001a001c0058073019a006477b8edb19b6038406485391e620e7c1c783a500223cac6ce8193250210dc476804a801b001c005800d011e0114066836700e63cc40178ef6801f2c54b018c68801b0214028806b0013001c221800a800f002c00680a300120334160801d000e012c0078f090352262cb01897e801f3854ab992a506ba066a003c00b00120334007801d1db6028c044831b0a620034009801f000e008479482db139601740b2802c8043002c05192a90189007e06c8027059231cc01e8c408027007400480cd002500760048368801f0024007801980ce13ca007c009019a003c009cf27001a00c2007c00b00120334051800d001e0dcc00e8d9d00b200340058009001e03340518edb003a3cac03b8011096a130c79786bf1dee10e42018967004e24940728040801f560427982c90195002623c800b0146003404480090132025404680972552) (q (ReplayFast.packedGroup 2 0x40440ea809b044a5e32005c63d0c725f9c90789ec800b014c0d7987d00464062001c00b000e110c003800d000202140358051001e02b400180110062026c0098005002a152449540158a92262c25289a8802702b46aa911b2182642c06940118c7a18e480897e70316004c0028014801f023401d8ffe8007) (ReplayFast.packedGroup 0 0x33000e00340008085000600240358051001e18f431d80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36546 : (runProg 6 (evenMask 217) (s36546,get4 s36546 0) p36546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,Z7482,(R u1 Z3 1)⟩,⟨Z1079,(R Z5006 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5697 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6864,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z291,Z4427,Z7665,Z291⟩,⟨(R Z1365 u28 28),(R (R Z5268 u106 106) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z5822,Z2404,Z2404⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩,⟨⟨Z625,(R (R Z4769 u76 76) u91 91),(R Z7799 u44 44),Z625⟩,⟨Z1650,(R (R Z5472 u91 91) u106 106),Z1650,Z1650⟩,⟨Z2625,(R Z6310 u28 28),Z2625,Z2625⟩,⟨Z3528,Z7080,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4863 u76 76) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,(R Z5588 u106 106),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6710,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3719,(R Z7276 u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4043 u76 76),(R Z7523 u28 28),(R u65 Z32 65)⟩,⟨Z1112,(R Z5030 u114 114),Z1112,Z1112⟩,⟨(R u57 Z2086 57),(R Z5726 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,Z6893,Z3117,Z3117⟩⟩,⟨⟨(R u72 Z386 72),(R Z4531 u114 114),Z7710,(R u72 Z386 72)⟩,⟨Z1476,(R Z5298 u114 114),Z1476,Z1476⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z5907,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3373,(R Z6999 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4802 u76 76) u91 91),(R Z7844 u44 44),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5498 u91 91) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6422,Z2656,Z2656⟩,⟨Z3591,Z7119,Z3591,Z3591⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4887 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1862,(R Z5612 u106 106),Z1862,Z1862⟩,⟨(R u56 Z2879 56),Z6741,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3762,(R Z7322 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4203,(R Z7562 u44 44),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R Z5214 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5760 u106 106) u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3205 126),Z6921,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4619 u107 107),(R Z7739 u28 28),(R u26 Z456 26)⟩,⟨Z1554,(R Z5432 u91 91),Z1554,Z1554⟩,⟨Z2497,Z6026,Z2497,Z2497⟩,⟨Z3432,Z7025,Z3432,Z3432⟩⟩,⟨⟨Z699,(R (R Z4820 u76 76) u114 114),Z699,Z699⟩,⟨(R (R Z1759 u106 106) u114 114),Z5524,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u20 Z2675 20),Z6530,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3633,Z7158,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z924 20),(R Z4952 u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u117 Z1905 117),(R Z5642 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3826,(R Z7355 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4339 u91 91),Z7610,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5247,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2332,(R Z5789 u107 107),Z2332,Z2332⟩,⟨Z3255,Z6939,Z3255,Z3255⟩⟩,⟨⟨Z514,Z4707,(R Z7760 u28 28),Z514⟩,⟨Z1606,(R Z5452 u91 91),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6178 u75 75),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,(R Z7051 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z758,(R (R Z4843 u76 76) u114 114),Z758,Z758⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5557 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6622,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3675,(R Z7225 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z986 20),(R Z4982 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1952,(R Z5667 u106 106),Z1952,Z1952⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3861,Z7442,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3973 u76 76),Z7488,(R u1 Z7 1)⟩,⟨Z1089,(R Z5014 u106 106),Z1089,Z1089⟩,⟨Z2030,(R Z5709 u106 106),Z2030,Z2030⟩,⟨Z3071,Z6876,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4443,(R Z7690 u28 28),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5272 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2411,Z5830,Z2411,Z2411⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩,⟨⟨Z644,(R Z4773 u76 76),Z7810,Z644⟩,⟨Z1655,(R (R Z5476 u91 91) u107 107),Z1655,Z1655⟩,⟨Z2634,(R Z6363 u28 28),Z2634,Z2634⟩,⟨Z3534,(R Z7085 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4869 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,Z5593,Z1849,Z1849⟩,⟨(R u62 Z2792 62),(R Z6721 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3737,(R (R Z7288 u44 44) u75 75),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R Z7529 u28 28),(R u1 Z36 1)⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z5733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3121,(R Z6897 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4555 u106 106) u107 107),Z7721,(R u1 Z398 1)⟩,⟨Z1490,Z5312,Z1490,Z1490⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5959,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3380,Z7006,Z3380,Z3380⟩⟩,⟨⟨Z679,(R (R Z4806 u76 76) u91 91),(R Z7851 u44 44),Z679⟩,⟨(R u65 Z1701 65),Z5509,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z6442,Z2662,Z2662⟩,⟨Z3596,(R Z7129 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z4893 u76 76) u114 114),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1866,(R (R Z5619 u107 107) u114 114),Z1866,Z1866⟩,⟨(R u56 Z2885 56),Z6746,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3776,Z7334,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4223,(R Z7584 u44 44),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5221 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5766 u106 106),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3209 126),Z6925,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4631,(R Z7743 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,(R Z5436 u91 91),Z1560,Z1560⟩,⟨Z2502,Z6058,Z2502,Z2502⟩,⟨Z3439,Z7029,Z3439,Z3439⟩⟩,⟨⟨Z703,(R Z4826 u76 76),Z703,Z703⟩,⟨(R (R Z1763 u106 106) u114 114),Z5531,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6550 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3645,(R Z7168 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4958 u91 91),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1925,(R Z5653 u106 106),Z1925,Z1925⟩,⟨(R u57 Z2943 57),(R Z6802 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3830,(R Z7388 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4363 u91 91),(R Z7623 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u125 125),(R (R Z5796 u107 107) u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3259 u125 125),Z6953,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z547,(R Z4737 u76 76),(R (R Z7764 u28 28) u44 44),Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5456 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R (R Z6194 u28 28) u75 75),Z2570,Z2570⟩,⟨Z3472,(R Z7058 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z774,(R (R Z4849 u76 76) u106 106),Z774,Z774⟩,⟨Z1819,Z5564,Z1819,Z1819⟩,⟨(R u117 Z2755 117),Z6646,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3690,(R (R Z7248 u28 28) u75 75),Z3690,Z3690⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z4989,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1971,(R (R Z5674 u107 107) u114 114),Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6844 u28 28) u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨Z3866,(R Z7446 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3999 u76 76),Z7499,(R u1 Z15 1)⟩,⟨(R Z1101 u30 30),(R Z5020 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2047 56),(R Z5715 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6885,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z4467,(R Z7694 u28 28),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1461,(R (R Z5279 u107 107) u114 114),Z1461,Z1461⟩,⟨Z2425,(R Z5842 u114 114),Z2425,Z2425⟩,⟨Z3339,(R Z6988 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u69 69),(R Z4777 u76 76),Z7817,(R Z650 u69 69)⟩,⟨Z1659,(R (R Z5482 u91 91) u114 114),Z1659,Z1659⟩,⟨Z2642,(R Z6387 u44 44),Z2642,Z2642⟩,⟨Z3568,(R Z7097 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4875 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z5600,Z1853,Z1853⟩,⟨Z2825,(R Z6731 u75 75),Z2825,Z2825⟩,⟨Z3753,(R Z7297 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,(R Z7542 u44 44),(R u1 Z40 1)⟩,⟨Z1124,(R Z5045 u114 114),Z1124,Z1124⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5742 u114 114),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6905 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4571 u106 106),(R Z7728 u44 44),(R u65 Z422 65)⟩,⟨(R Z1498 u125 125),(R (R Z5421 u91 91) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2482,Z5986,Z2482,Z2482⟩,⟨Z3386,Z7014,Z3386,Z3386⟩⟩,⟨⟨Z683,(R (R Z4812 u76 76) u91 91),Z683,Z683⟩,⟨Z1723,Z5513,Z1723,Z1723⟩,⟨Z2666,(R Z6494 u28 28),Z2666,Z2666⟩,⟨Z3614,(R Z7135 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4922 u91 91),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1870,Z5627,Z1870,Z1870⟩,⟨(R u56 Z2894 56),(R Z6762 u75 75),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3783,(R Z7339 u44 44),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R Z7590 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1183 20),Z5235,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2316 u46 46),(R Z5772 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3232 u64 64),Z6929,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4655,(R Z7748 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1578,(R Z5442 u91 91),Z1578,Z1578⟩,⟨Z2506,(R Z6103 u75 75),Z2506,Z2506⟩,⟨Z3446,(R Z7033 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R Z4833 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,Z5541,Z1779,Z1779⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6559 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3653,(R (R Z7192 u28 28) u75 75),Z3653,Z3653⟩⟩,⟨⟨(R u20 Z971 20),Z4967,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1937,(R Z5657 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3835,Z7396,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4383 u106 106),Z7630,(R Z269 u8 8)⟩,⟨(R u26 Z1296 26),(R Z5258 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u126 Z2377 126),(R (R Z5805 u107 107) u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3291 126),(R Z6961 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4741 u76 76) u106 106),(R Z7768 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1638,(R Z5462 u91 91),Z1638,Z1638⟩,⟨(R Z2582 u58 58),(R Z6227 u75 75),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3505,Z7068,Z3505,Z3505⟩⟩,⟨⟨(R Z782 u8 8),(R (R Z4853 u76 76) u114 114),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1825,Z5571,Z1825,Z1825⟩,⟨(R u117 Z2764 117),(R Z6675 u44 44),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3707,(R (R Z7255 u28 28) u75 75),Z3707,Z3707⟩⟩,⟨⟨(R Z1049 u53 53),(R Z4993 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1975,(R Z5681 u114 114),Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z3875,Z7456,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u76 76),(R Z7512 u28 28),(R u65 Z21 65)⟩,⟨Z1106,(R Z5024 u107 107),Z1106,Z1106⟩,⟨(R u72 Z2071 72),(R (R Z5719 u107 107) u114 114),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3107,Z6889,Z3107,Z3107⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4519 u107 107),(R Z7701 u44 44),(R u72 (R u71 Z367 71) 72)⟩,⟨(R Z1471 u30 30),(R Z5286 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z5855 u114 114),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3353,(R Z6993 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4783 u76 76),(R Z7828 u44 44),Z654⟩,⟨(R u1 Z1672 1),(R Z5492 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z6406,Z2647,Z2647⟩,⟨Z3574,(R Z7103 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R Z4881 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,(R (R Z5608 u106 106) u107 107),Z1858,Z1858⟩,⟨(R u56 Z2834 56),Z6735,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3758,Z7302,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4115,Z7550,(R u1 Z44 1)⟩,⟨Z1128,(R Z5210 u91 91),Z1128,Z1128⟩,⟨Z2207,(R (R Z5754 u106 106) u107 107),Z2207,Z2207⟩,⟨(R u126 Z3201 126),(R Z6916 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4595 u107 107),(R Z7734 u28 28),(R u26 Z446 26)⟩,⟨(R u126 Z1541 126),(R (R Z5425 u91 91) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,Z6002,Z2488,Z2488⟩,⟨Z3422,Z7020,Z3422,Z3422⟩⟩,⟨⟨Z689,(R (R Z4816 u76 76) u106 106),Z689,Z689⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨(R u20 Z2670 20),Z6514,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3618,Z7150,Z3618,Z3618⟩⟩,⟨⟨Z917,(R Z4928 u107 107),Z917,Z917⟩,⟨(R Z1894 u53 53),Z5636,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6785,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3821,Z7347,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4319 u91 91),(R Z7594 u28 28),(R u20 Z155 20)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5240,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2321,(R (R Z5778 u106 106) u114 114),Z2321,Z2321⟩,⟨Z3245,Z6933,Z3245,Z3245⟩⟩,⟨⟨Z503,(R Z4687 u114 114),(R Z7752 u28 28),Z503⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5446 u91 91),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u57 Z2522 57),(R Z6130 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3452,(R Z7040 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4839 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5549 u106 106),Z1791,Z1791⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6587 u44 44),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3670,(R (R Z7211 u44 44) u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z977 20),Z4977,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1948 u46 46),(R (R Z5663 u106 106) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2952 121),Z6832,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3854,(R Z7413 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4415,(R Z7647 u28 28),(R u72 Z287 72)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5262 u114 114),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R Z5816 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3303 126),Z6969,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z609,(R (R Z4745 u76 76) u114 114),(R Z7787 u44 44),Z609⟩,⟨Z1643,(R (R Z5466 u91 91) u106 106),Z1643,Z1643⟩,⟨Z2613,(R Z6278 u44 44),Z2613,Z2613⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩,⟨⟨Z800,(R (R (R Z4859 u76 76) u106 106) u107 107),Z800,Z800⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6695 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3713,(R Z7267 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R u117 Z1067 117),Z4997,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),Z5688,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z6856,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z3879,(R Z7470 u44 44),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R Z7483 u44 44),(R u1 Z4 1)⟩,⟨Z1082,Z5010,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R Z6865 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z292,(R Z4431 u106 106),Z7673,Z292⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5269 u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2407,(R Z5823 u114 114),Z2407,Z2407⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨Z631,(R Z4770 u76 76),Z7801,Z631⟩,⟨Z1652,(R (R Z5473 u91 91) u107 107),Z1652,Z1652⟩,⟨Z2629,Z6350,Z2629,Z2629⟩,⟨Z3530,Z7082,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4866 u76 76) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,(R Z5589 u107 107),Z1846,Z1846⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6713,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3722,(R (R Z7283 u44 44) u75 75),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4055,(R Z7524 u28 28),(R u65 Z33 65)⟩,⟨Z1113,Z5034,Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z5727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,Z6894,Z3118,Z3118⟩⟩,⟨⟨Z387,Z4535,Z7713,Z387⟩,⟨Z1484,(R Z5301 u114 114),Z1484,Z1484⟩,⟨Z2454,(R Z5915 u28 28),Z2454,Z2454⟩,⟨Z3375,Z7002,Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4803 u76 76) u91 91) u106 106),(R Z7845 u44 44),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5501 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6426,Z2658,Z2658⟩,⟨Z3593,(R Z7124 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4888 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1863,(R Z5615 u106 106),Z1863,Z1863⟩,⟨(R u56 Z2881 56),Z6743,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3763,Z7326,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4211,(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R Z5216 u91 91) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5761 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R Z6922 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 Z459 26),Z4621,(R Z7740 u28 28),(R u26 Z459 26)⟩,⟨Z1555,(R (R Z5433 u91 91) u106 106),Z1555,Z1555⟩,⟨Z2498,Z6030,Z2498,Z2498⟩,⟨Z3433,Z7026,Z3433,Z3433⟩⟩,⟨⟨Z700,(R Z4821 u76 76),Z700,Z700⟩,⟨(R Z1760 u106 106),(R Z5526 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u20 Z2676 20),(R Z6538 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3635,(R Z7163 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z926 20),(R Z4953 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1914 117),Z5645,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2940 57),Z6795,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3827,(R Z7357 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4343 u91 91),(R Z7614 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5248 u106 106),Z1235,Z1235⟩,⟨Z2334,(R (R Z5790 u107 107) u114 114),Z2334,Z2334⟩,⟨Z3256,Z6941,Z3256,Z3256⟩⟩,⟨⟨Z515,Z4731,(R Z7761 u28 28),Z515⟩,⟨Z1614,(R Z5453 u91 91),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6179 u75 75),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,Z7054,Z3469,Z3469⟩⟩,⟨⟨Z768,(R Z4844 u76 76),Z768,Z768⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5558 u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u117 Z2746 117),Z6626,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3677,(R (R Z7238 u28 28) u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z989 20),Z4983,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1957,(R Z5670 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z6841 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3862,Z7443,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3975 u76 76),Z7490,(R u1 Z12 1)⟩,⟨(R Z1097 u30 30),(R (R Z5015 u106 106) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2038 56),(R Z5710 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6878 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4447 u114 114),(R Z7691 u28 28),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5275 u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2413,Z5831,Z2413,Z2413⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4774 u76 76) u106 106),(R Z7812 u44 44),(R (R Z646 u69 69) u79 79)⟩,⟨Z1656,(R (R Z5479 u91 91) u107 107),Z1656,Z1656⟩,⟨Z2635,Z6370,Z2635,Z2635⟩,⟨Z3563,(R Z7091 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6723,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3738,Z7293,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R Z7535 u44 44),(R u1 Z37 1)⟩,⟨Z1119,Z5040,Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3123,Z6898,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z402 1),(R Z4559 u106 106),(R Z7723 u44 44),(R u1 Z402 1)⟩,⟨(R Z1495 u125 125),(R Z5418 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5963 u75 75),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩,⟨⟨Z680,(R (R (R Z4807 u76 76) u91 91) u114 114),Z7852,Z680⟩,⟨(R u65 Z1703 65),Z5510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6443,Z2663,Z2663⟩,⟨Z3606,(R Z7130 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u26 Z882 26),(R Z4896 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1867,(R Z5624 u107 107),Z1867,Z1867⟩,⟨(R u56 Z2888 56),(R (R Z6754 u28 28) u75 75),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3778,Z7336,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,Z7586,(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5223,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5767 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6926,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4643,(R (R Z7744 u28 28) u44 44),(R (R Z488 u76 76) u106 106)⟩,⟨Z1563,(R (R Z5437 u91 91) u114 114),Z1563,Z1563⟩,⟨Z2503,Z6079,Z2503,Z2503⟩,⟨Z3441,Z7030,Z3441,Z3441⟩⟩,⟨⟨Z704,(R (R Z4828 u76 76) u106 106),Z704,Z704⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5532 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u20 Z2681 20),(R Z6551 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3647,Z7170,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z4960 u91 91) u114 114),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1928,(R Z5654 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6804,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3831,Z7389,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z247,(R Z4367 u91 91),Z7626,Z247⟩,⟨(R u121 Z1279 121),(R Z5252 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u125 125),(R Z5797 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3260 u125 125),(R Z6955 u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z548,(R Z4738 u76 76),(R (R Z7765 u28 28) u44 44),Z548⟩,⟨Z1633,(R Z5457 u91 91),Z1633,Z1633⟩,⟨Z2576,(R (R Z6195 u28 28) u75 75),Z2576,Z2576⟩,⟨Z3475,Z7060,Z3475,Z3475⟩⟩,⟨⟨Z777,(R (R Z4850 u76 76) u107 107),Z777,Z777⟩,⟨Z1821,(R Z5566 u114 114),Z1821,Z1821⟩,⟨(R u117 Z2757 117),Z6650,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3691,(R (R Z7252 u28 28) u75 75),Z3691,Z3691⟩⟩,⟨⟨Z1023,Z4990,Z1023,Z1023⟩,⟨Z1972,(R Z5675 u107 107),Z1972,Z1972⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3868,(R Z7448 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4007 u76 76),(R Z7502 u28 28),(R u1 Z16 1)⟩,⟨(R Z1102 u30 30),(R Z5021 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2052 u8 8),(R Z5716 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3103,Z6886,Z3103,Z3103⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4475 u106 106),(R Z7695 u28 28),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1464,(R Z5280 u107 107),Z1464,Z1464⟩,⟨Z2426,Z5845,Z2426,Z2426⟩,⟨Z3341,Z6989,Z3341,Z3341⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4778 u76 76) u114 114),(R Z7823 u44 44),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5486 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z6394,Z2644,Z2644⟩,⟨Z3569,Z7099,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),(R Z4876 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,(R Z5602 u114 114),Z1854,Z1854⟩,⟨(R u56 Z2830 56),Z6732,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3754,Z7299,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4095,Z7544,(R u1 Z41 1)⟩,⟨Z1125,(R Z5046 u114 114),Z1125,Z1125⟩,⟨(R (R Z2161 u46 46) u58 58),Z5745,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u62 Z3181 62),(R (R Z6907 u28 28) u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4583 u106 106),(R Z7729 u44 44),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z5422 u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2484,(R Z5990 u28 28),Z2484,Z2484⟩,⟨Z3388,Z7016,Z3388,Z3388⟩⟩,⟨⟨Z685,(R Z4813 u76 76),Z685,Z685⟩,⟨Z1724,Z5514,Z1724,Z1724⟩,⟨(R u56 Z2667 56),(R Z6495 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4925,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨(R u56 Z2897 56),Z6764,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3784,Z7340,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4247,(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1184,(R Z5237 u106 106),Z1184,Z1184⟩,⟨(R Z2318 u46 46),(R Z5773 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3233 u64 64),Z6930,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4667,(R Z7749 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1579,(R Z5443 u91 91),Z1579,Z1579⟩,⟨Z2507,Z6111,Z2507,Z2507⟩,⟨Z3447,Z7034,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R Z4836 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R (R Z5542 u106 106) u107 107),Z1787,Z1787⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6562 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3661,(R (R Z7198 u44 44) u75 75),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z973 20),(R Z4969 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6814 u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3837,(R Z7401 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4387 u107 107),Z7631,(R Z270 u8 8)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5259 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),(R (R Z5806 u107 107) u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3293 126),Z6964,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4742 u76 76) u107 107),Z7771,(R (R Z570 u28 28) u44 44)⟩,⟨Z1639,(R Z5463 u91 91),Z1639,Z1639⟩,⟨(R Z2584 u58 58),Z6238,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3509,Z7069,Z3509,Z3509⟩⟩,⟨⟨(R Z783 u8 8),(R Z4854 u76 76),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1828,(R Z5572 u114 114),Z1828,Z1828⟩,⟨(R (R u117 Z2766 117) u125 125),Z6682,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3708,(R (R Z7256 u28 28) u75 75),Z3708,Z3708⟩⟩,⟨⟨Z1054,Z4994,Z1054,Z1054⟩,⟨Z1976,Z5682,Z1976,Z1976⟩,⟨(R u57 Z3021 57),Z6851,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z3876,Z7461,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u76 76),(R Z7518 u44 44),(R u65 Z22 65)⟩,⟨Z1107,(R Z5027 u107 107),Z1107,Z1107⟩,⟨(R u72 Z2074 72),(R Z5720 u107 107),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3114,Z6890,Z3114,Z3114⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z4523,Z7705,(R u72 (R u71 Z368 71) 72)⟩,⟨(R Z1472 u30 30),Z5290,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z5856 u114 114),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z657,(R (R Z4799 u76 76) u91 91),Z7830,Z657⟩,⟨(R u1 Z1678 1),(R Z5493 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2648,(R Z6410 u28 28),Z2648,Z2648⟩,⟨Z3575,Z7105,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z4882 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,(R Z5609 u106 106),Z1859,Z1859⟩,⟨(R Z2851 u53 53),Z6737,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3759,Z7314,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4119,(R Z7557 u44 44),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5211 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3202 126),Z6918,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4599 u107 107) u114 114),(R Z7736 u28 28),(R u26 Z450 26)⟩,⟨(R u126 Z1542 126),(R Z5426 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2490,Z6010,Z2490,Z2490⟩,⟨Z3424,Z7021,Z3424,Z3424⟩⟩,⟨⟨Z692,(R (R Z4817 u76 76) u107 107),Z692,Z692⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨(R u56 Z2671 56),(R Z6518 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3619,Z7153,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z919 20),Z4929,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1895 u53 53),Z5637,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6786,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨Z3823,Z7348,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4327 u91 91),(R Z7595 u28 28),(R u20 Z161 20)⟩,⟨(R u56 Z1197 56),(R Z5241 u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2323,(R Z5781 u106 106),Z2323,Z2323⟩,⟨Z3246,Z6935,Z3246,Z3246⟩⟩,⟨⟨Z506,(R Z4691 u114 114),(R Z7753 u28 28),Z506⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5447 u91 91),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R Z2530 u53 53),(R Z6131 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3454,(R (R Z7043 u28 28) u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4840 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,(R Z5550 u106 106),Z1794,Z1794⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6595,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3671,(R Z7213 u75 75),Z3671,Z3671⟩⟩,⟨⟨(R u20 Z980 20),Z4978,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1949 u46 46),(R Z5664 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2953 121),(R Z6835 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3858,(R Z7419 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4419,(R Z7649 u28 28),(R u72 Z288 72)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R Z5817 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3306 126),Z6970,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z4746 u76 76),Z7789,Z620⟩,⟨Z1644,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1644,Z1644⟩,⟨Z2619,(R Z6279 u44 44),Z2619,Z2619⟩,⟨Z3519,Z7075,Z3519,Z3519⟩⟩,⟨⟨(R u72 Z804 72),(R (R Z4860 u76 76) u106 106),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1837,Z5580,Z1837,Z1837⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6698 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3715,(R (R Z7268 u44 44) u75 75),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5000,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1987 7),Z5691,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6858,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z3880,Z7472,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7484 u44 44),(R u1 Z5 1)⟩,⟨Z1083,(R (R Z5012 u106 106) u107 107),Z1083,Z1083⟩,⟨(R u7 Z1996 7),Z5707,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z6867,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z293,(R Z4435 u107 107),(R Z7688 u28 28),Z293⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5270 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2408,(R Z5826 u114 114),Z2408,Z2408⟩,⟨Z3325,Z6979,Z3325,Z3325⟩⟩,⟨⟨Z632,(R Z4771 u76 76),Z7806,Z632⟩,⟨Z1653,(R (R Z5474 u91 91) u107 107),Z1653,Z1653⟩,⟨Z2630,Z6358,Z2630,Z2630⟩,⟨Z3531,Z7083,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4867 u76 76) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1847,Z5590,Z1847,Z1847⟩,⟨(R u62 Z2789 62),Z6715,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3733,(R Z7285 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4063 u91 91),(R Z7526 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1114,Z5035,Z1114,Z1114⟩,⟨(R u57 Z2091 57),Z5730,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3119,Z6895,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z389 1),Z4547,(R Z7714 u44 44),(R u1 Z389 1)⟩,⟨Z1485,(R Z5302 u114 114),Z1485,Z1485⟩,⟨Z2463,Z5931,Z2463,Z2463⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4804 u76 76) u91 91) u107 107),Z7848,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5502 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩,⟨Z3594,Z7126,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4889 u76 76) u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1864,(R Z5616 u106 106),Z1864,Z1864⟩,⟨(R u56 Z2882 56),(R Z6744 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3773,Z7332,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4215 u106 106),(R Z7578 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5217 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5762 u106 106) u114 114),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3207 126),Z6923,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u26 Z460 26),Z4623,(R Z7741 u28 28),(R u26 Z460 26)⟩,⟨Z1557,(R (R Z5434 u91 91) u107 107),Z1557,Z1557⟩,⟨Z2500,Z6050,Z2500,Z2500⟩,⟨Z3434,(R Z7027 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z701,(R Z4824 u76 76),Z701,Z701⟩,⟨(R Z1761 u114 114),Z5527,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2677 56),(R Z6542 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3642,Z7165,Z3642,Z3642⟩⟩,⟨⟨Z943,(R (R Z4956 u91 91) u106 106),Z943,Z943⟩,⟨(R (R Z1919 u69 69) u103 103),Z5646,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2941 57),(R Z6796 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3828,Z7375,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4347 u91 91) u114 114),Z7615,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5249 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,(R Z5791 u107 107),Z2336,Z2336⟩,⟨Z3257,Z6945,Z3257,Z3257⟩⟩,⟨⟨Z518,(R Z4734 u76 76),(R Z7762 u28 28),Z518⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5454 u91 91) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2566,(R Z6182 u75 75),Z2566,Z2566⟩,⟨Z3470,Z7055,Z3470,Z3470⟩⟩,⟨⟨Z770,(R Z4847 u76 76),Z770,Z770⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5560 u114 114),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u117 Z2748 117),Z6634,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3679,(R (R Z7244 u44 44) u75 75),Z3679,Z3679⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z4985 u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1961,(R Z5671 u106 106),Z1961,Z1961⟩,⟨(R u121 Z2962 121),(R Z6842 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3863,(R Z7444 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3983 u76 76),(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨(R Z1098 u30 30),(R Z5016 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2042 56),(R (R Z5711 u106 106) u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6879 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z4451,(R Z7692 u28 28),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1447,(R Z5276 u106 106),Z1447,Z1447⟩,⟨Z2418,(R Z5838 u114 114),Z2418,Z2418⟩,⟨Z3335,Z6986,Z3335,Z3335⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4775 u76 76) u107 107),(R Z7813 u44 44),(R (R Z647 u69 69) u79 79)⟩,⟨Z1657,(R (R Z5480 u91 91) u107 107),Z1657,Z1657⟩,⟨Z2637,Z6371,Z2637,Z2637⟩,⟨Z3564,Z7093,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4871 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z5597,Z1851,Z1851⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6725,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3739,Z7294,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4083 u106 106),Z7539,(R u1 Z38 1)⟩,⟨Z1121,Z5041,Z1121,Z1121⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5738 u114 114),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6899,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4563 u106 106),Z7725,(R u65 Z418 65)⟩,⟨(R Z1496 u125 125),(R Z5419 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5974,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩,⟨⟨Z681,(R (R Z4808 u76 76) u91 91),Z681,Z681⟩,⟨(R u65 Z1704 65),(R Z5511 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,Z6446,Z2664,Z2664⟩,⟨Z3611,(R Z7132 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4897 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1868,Z5625,Z1868,Z1868⟩,⟨(R u56 Z2890 56),(R Z6757 u75 75),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z3780,Z7337,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4229 u114 114),(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z5229 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R (R Z5768 u106 106) u114 114),Z2295,Z2295⟩,⟨Z3211,Z6927,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4647,(R Z7745 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1566,(R Z5438 u91 91),Z1566,Z1566⟩,⟨Z2504,Z6098,Z2504,Z2504⟩,⟨Z3443,(R Z7031 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z4830 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5536 u114 114),Z1765,Z1765⟩,⟨(R u20 Z2682 20),(R (R Z6554 u28 28) u44 44),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3649,(R Z7175 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z4961 u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1930,Z5655,Z1930,Z1930⟩,⟨(R u57 Z2945 57),Z6807,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3832,Z7390,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z267,Z4371,(R Z7627 u44 44),Z267⟩,⟨(R u121 Z1280 121),Z5253,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u125 125),(R Z5800 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3261 u125 125),Z6957,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z551,(R Z4739 u76 76),(R Z7766 u28 28),Z551⟩,⟨Z1635,(R (R Z5458 u91 91) u114 114),Z1635,Z1635⟩,⟨Z2579,(R Z6215 u75 75),Z2579,Z2579⟩,⟨Z3501,Z7061,Z3501,Z3501⟩⟩,⟨⟨(R Z779 u8 8),(R Z4851 u76 76),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u117 Z2758 117),(R Z6659 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3692,(R (R (R Z7253 u28 28) u44 44) u75 75),Z3692,Z3692⟩⟩,⟨⟨Z1044,Z4991,Z1044,Z1044⟩,⟨Z1973,(R Z5678 u107 107),Z1973,Z1973⟩,⟨Z3018,(R Z6846 u28 28),Z3018,Z3018⟩,⟨Z3873,(R Z7450 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4011 u76 76) u106 106),(R Z7508 u44 44),(R u1 Z17 1)⟩,⟨Z1103,(R Z5022 u107 107),Z1103,Z1103⟩,⟨Z2067,(R Z5717 u107 107),Z2067,Z2067⟩,⟨Z3105,Z6887,Z3105,Z3105⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4491 u114 114),(R Z7696 u28 28),(R u72 (R u71 Z365 71) 72)⟩,⟨(R Z1469 u30 30),(R Z5283 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2427,Z5846,Z2427,Z2427⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4779 u76 76),Z7825,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5488 u91 91) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6395,Z2645,Z2645⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4877 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1855,Z5606,Z1855,Z1855⟩,⟨(R u56 Z2831 56),Z6733,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3756,Z7300,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4099 u114 114),Z7547,(R u1 Z42 1)⟩,⟨Z1126,Z5049,Z1126,Z1126⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5752,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6908 u75 75),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4587 u106 106),Z7730,(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z5423 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2485,(R Z5991 u28 28),Z2485,Z2485⟩,⟨Z3390,Z7017,Z3390,Z3390⟩⟩,⟨⟨Z686,(R Z4814 u76 76),Z686,Z686⟩,⟨Z1726,(R Z5515 u114 114),Z1726,Z1726⟩,⟨Z2668,Z6502,Z2668,Z2668⟩,⟨Z3616,Z7147,Z3616,Z3616⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4926,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1873,(R Z5632 u114 114),Z1873,Z1873⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6769 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z3787,Z7342,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4251,(R Z7592 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5238 u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2319 u46 46),(R (R Z5774 u106 106) u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3234 u64 64),Z6931,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z497,Z4671,(R (R Z7750 u28 28) u44 44),Z497⟩,⟨Z1583,(R (R Z5444 u91 91) u106 106),Z1583,Z1583⟩,⟨(R u57 Z2509 57),Z6118,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3449,Z7035,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R Z4837 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5544 u106 106),Z1788,Z1788⟩,⟨(R u20 Z2686 20),(R Z6563 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3663,(R Z7200 u75 75),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z974 20),(R Z4970 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1943,Z5661,Z1943,Z1943⟩,⟨(R u121 Z2949 121),Z6816,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3840,(R Z7407 u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4399 u114 114),(R Z7633 u28 28),(R Z271 u8 8)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5260,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z5809 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3294 126),Z6965,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4743 u76 76),(R Z7772 u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1640,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1640,Z1640⟩,⟨(R Z2585 u58 58),Z6247,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3512,Z7071,Z3512,Z3512⟩⟩,⟨⟨(R u72 Z798 72),(R Z4857 u76 76),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1830,(R Z5575 u114 114),Z1830,Z1830⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6691 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3710,(R (R Z7261 u44 44) u75 75),Z3710,Z3710⟩⟩,⟨⟨(R u117 Z1056 117),Z4995,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),Z5685,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6852 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z3877,(R Z7464 u44 44),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u76 76),Z7520,(R u65 Z23 65)⟩,⟨Z1108,(R Z5028 u107 107),Z1108,Z1108⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5723 u107 107),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3115,(R Z6891 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z4527,Z7707,(R u72 (R u71 Z369 71) 72)⟩,⟨Z1473,(R Z5292 u114 114),Z1473,Z1473⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5862 u114 114),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3359,(R Z6996 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z663,(R (R Z4800 u76 76) u91 91),Z7831,Z663⟩,⟨(R u65 Z1689 65),(R (R Z5494 u91 91) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6411 u28 28),Z2649,Z2649⟩,⟨Z3579,Z7107,Z3579,Z3579⟩⟩,⟨⟨Z859,(R (R Z4883 u76 76) u114 114),Z859,Z859⟩,⟨Z1860,(R Z5610 u106 106),Z1860,Z1860⟩,⟨(R u117 Z2862 117),(R Z6738 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3760,(R Z7316 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4195 u91 91),Z7559,(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5212 u91 91) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),(R (R Z5756 u106 106) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3203 126),Z6919,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4603 u107 107),(R (R Z7737 u28 28) u44 44),(R u26 Z452 26)⟩,⟨(R u126 Z1546 126),(R Z5429 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2491,(R Z6015 u44 44),Z2491,Z2491⟩,⟨Z3425,(R Z7023 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z693,(R Z4818 u76 76),Z693,Z693⟩,⟨Z1739,(R Z5522 u106 106),Z1739,Z1739⟩,⟨(R u56 Z2672 56),(R Z6519 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3620,(R Z7154 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z921 20),(R Z4931 u114 114),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1897 u53 53),(R Z5638 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6789 u44 44),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3824,Z7350,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4331 u91 91) u106 106),(R Z7596 u28 28),(R Z163 u8 8)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5242,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2325,(R Z5782 u106 106),Z2325,Z2325⟩,⟨Z3247,(R Z6936 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z509,Z4701,(R Z7754 u28 28),Z509⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R Z5448 u91 91) u114 114),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6155 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3455,(R Z7046 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R Z4841 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5553 u107 107) u114 114),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6611,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3672,(R (R Z7217 u28 28) u75 75),Z3672,Z3672⟩⟩,⟨⟨(R u20 Z982 20),Z4979,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1950 u46 46),(R Z5665 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2955 121),Z6837,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3859,Z7439,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4423,(R Z7650 u28 28),(R u72 Z289 72)⟩,⟨(R Z1363 u28 28),Z5266,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨(R Z3315 u120 120),(R Z6972 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z621,(R Z4749 u76 76),(R Z7792 u44 44),Z621⟩,⟨Z1646,(R (R Z5468 u91 91) u106 106),Z1646,Z1646⟩,⟨Z2620,Z6286,Z2620,Z2620⟩,⟨Z3524,Z7077,Z3524,Z3524⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4861 u76 76) u106 106),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1839 u44 44),Z5586,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2772,(R Z6699 u44 44),Z2772,Z2772⟩,⟨Z3716,(R Z7270 u75 75),Z3716,Z3716⟩⟩,⟨⟨Z1076,Z5001,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5693 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6859 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z3881,(R Z7479 u44 44),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R Z7485 u44 44),(R u1 Z6 1)⟩,⟨Z1088,(R Z5013 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R (R Z5708 u106 106) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R Z6874 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4439,(R Z7689 u28 28),(R Z298 u69 69)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5271 u106 106) u114 114),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2409,(R Z5827 u114 114),Z2409,Z2409⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩,⟨⟨Z635,(R Z4772 u76 76),(R Z7808 u44 44),Z635⟩,⟨Z1654,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1654,Z1654⟩,⟨Z2632,(R Z6362 u28 28),Z2632,Z2632⟩,⟨Z3533,Z7084,Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4868 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z5592 u114 114),Z1848,Z1848⟩,⟨(R u62 Z2790 62),Z6716,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3735,(R (R Z7287 u44 44) u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,Z4067,(R (R Z7527 u28 28) u44 44),Z35⟩,⟨Z1115,(R Z5036 u114 114),Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R Z5732 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3120,Z6896,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z392 1),Z4551,Z7716,(R u1 Z392 1)⟩,⟨Z1487,Z5305,Z1487,Z1487⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5954,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3378,Z7004,Z3378,Z3378⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4805 u76 76) u91 91),(R Z7849 u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5508 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z6435 u44 44),Z2661,Z2661⟩,⟨Z3595,(R Z7128 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z4892 u76 76) u114 114),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1865,(R Z5617 u107 107),Z1865,Z1865⟩,⟨(R u56 Z2884 56),Z6745,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3775,(R Z7333 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4219 u107 107),Z7581,(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5220 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5763 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z6924,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,(R Z4627 u114 114),(R Z7742 u28 28),Z462⟩,⟨Z1559,(R Z5435 u91 91),Z1559,Z1559⟩,⟨Z2501,Z6054,Z2501,Z2501⟩,⟨Z3437,Z7028,Z3437,Z3437⟩⟩,⟨⟨Z702,(R Z4825 u76 76),Z702,Z702⟩,⟨(R (R Z1762 u106 106) u114 114),Z5530,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u56 Z2678 56),(R Z6543 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3644,(R Z7167 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R Z4957 u91 91) u107 107),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u57 Z2942 57),Z6798,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3829,Z7383,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4351 u91 91),Z7616,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5250,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2339,(R Z5794 u107 107),Z2339,Z2339⟩,⟨(R Z3258 u125 125),(R Z6949 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z519,(R (R Z4736 u76 76) u91 91),(R (R Z7763 u28 28) u44 44),Z519⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5455 u91 91) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2567,(R Z6183 u75 75),Z2567,Z2567⟩,⟨Z3471,Z7057,Z3471,Z3471⟩⟩,⟨⟨Z771,(R Z4848 u76 76),Z771,Z771⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R Z6639 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3689,(R Z7246 u75 75),Z3689,Z3689⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z4986,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1969,(R Z5672 u107 107),Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z6843 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3864,(R Z7445 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3995 u76 76),(R Z7497 u44 44),(R u1 Z14 1)⟩,⟨(R Z1100 u30 30),(R Z5019 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2044 56),(R Z5712 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6884 u75 75),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z4463,(R (R Z7693 u28 28) u44 44),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1459,(R Z5277 u107 107),Z1459,Z1459⟩,⟨Z2423,(R Z5841 u114 114),Z2423,Z2423⟩,⟨Z3337,Z6987,Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4776 u76 76),Z7815,(R (R Z649 u69 69) u79 79)⟩,⟨Z1658,(R Z5481 u91 91),Z1658,Z1658⟩,⟨Z2640,Z6382,Z2640,Z2640⟩,⟨Z3566,Z7096,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4874 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,(R Z5598 u106 106),Z1852,Z1852⟩,⟨(R u126 Z2818 126),(R Z6727 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3741,Z7295,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4087 u107 107),Z7541,(R u1 Z39 1)⟩,⟨Z1123,(R Z5042 u114 114),Z1123,Z1123⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5741 u114 114),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6900,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4567 u106 106) u114 114),(R Z7727 u44 44),(R u65 Z421 65)⟩,⟨(R Z1497 u125 125),(R Z5420 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2481,Z5978,Z2481,Z2481⟩,⟨Z3385,Z7011,Z3385,Z3385⟩⟩,⟨⟨Z682,(R (R Z4811 u76 76) u91 91),Z682,Z682⟩,⟨Z1712,(R Z5512 u107 107),Z1712,Z1712⟩,⟨Z2665,Z6471,Z2665,Z2665⟩,⟨Z3613,(R Z7134 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4903 u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1869,(R Z5626 u114 114),Z1869,Z1869⟩,⟨(R u56 Z2891 56),(R (R Z6760 u44 44) u75 75),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3782,Z7338,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4231 u114 114),(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨Z2310,(R Z5769 u106 106),Z2310,Z2310⟩,⟨Z3231,(R Z6928 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4651 u114 114),(R Z7746 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1574,(R Z5441 u91 91),Z1574,Z1574⟩,⟨Z2505,Z6099,Z2505,Z2505⟩,⟨Z3445,(R Z7032 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4832 u76 76) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z5540,Z1773,Z1773⟩,⟨(R u56 Z2683 56),(R (R Z6555 u28 28) u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3651,(R Z7189 u75 75),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z4964 u91 91),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z6808 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3833,Z7391,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4379,(R Z7628 u44 44),(R Z268 u8 8)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5256,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2346 u125 125),(R (R Z5802 u107 107) u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3263 u125 125),Z6959,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z557,(R Z4740 u76 76),(R Z7767 u28 28),Z557⟩,⟨Z1637,(R Z5459 u91 91),Z1637,Z1637⟩,⟨(R Z2581 u58 58),(R (R Z6219 u44 44) u75 75),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3503,Z7063,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u8 8),(R Z4852 u76 76),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1824,Z5570,Z1824,Z1824⟩,⟨(R u117 Z2761 117),Z6666,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3696,(R (R Z7254 u28 28) u75 75),Z3696,Z3696⟩⟩,⟨⟨(R Z1046 u53 53),(R Z4992 u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,(R Z5679 u107 107),Z1974,Z1974⟩,⟨(R u57 Z3019 57),(R Z6847 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z3874,(R Z7451 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4015 u76 76) u107 107),Z7510,(R u1 Z18 1)⟩,⟨Z1104,(R (R Z5023 u107 107) u114 114),Z1104,Z1104⟩,⟨(R u72 Z2069 72),(R Z5718 u107 107),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3106,Z6888,Z3106,Z3106⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4515 u106 106),Z7699,(R u72 (R u71 Z366 71) 72)⟩,⟨(R Z1470 u30 30),Z5285,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,Z5852,Z2430,Z2430⟩,⟨Z3352,(R Z6992 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4782 u76 76),Z7826,Z653⟩,⟨(R u1 Z1669 1),(R Z5489 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2646,Z6398,Z2646,Z2646⟩,⟨Z3572,Z7102,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R Z4878 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,Z5607,Z1856,Z1856⟩,⟨(R u56 Z2832 56),Z6734,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3757,Z7301,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4103,(R Z7548 u44 44),(R u1 Z43 1)⟩,⟨Z1127,Z5056,Z1127,Z1127⟩,⟨Z2204,(R (R Z5753 u106 106) u107 107),Z2204,Z2204⟩,⟨(R u126 Z3200 126),(R Z6911 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4591 u107 107),(R Z7733 u28 28),Z440⟩,⟨(R u126 Z1536 126),(R Z5424 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2487,Z5998,Z2487,Z2487⟩,⟨Z3415,Z7019,Z3415,Z3415⟩⟩,⟨⟨Z687,(R Z4815 u76 76),Z687,Z687⟩,⟨Z1729,Z5516,Z1729,Z1729⟩,⟨Z2669,Z6506,Z2669,Z2669⟩,⟨Z3617,(R Z7148 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4927 u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1893,Z5633,Z1893,Z1893⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6783 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3789,(R Z7343 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,(R Z4315 u91 91),(R (R Z7593 u28 28) u44 44),Z141⟩,⟨(R u20 Z1193 20),Z5239,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2320 u46 46),(R (R Z5777 u106 106) u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3235 u64 64),Z6932,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z500,(R Z4675 u114 114),(R Z7751 u28 28),Z500⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z5445 u91 91) u107 107),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u57 Z2521 57),Z6122,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3451,Z7036,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R Z4838 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R (R Z5545 u106 106) u114 114),Z1790,Z1790⟩,⟨Z2700,(R Z6567 u28 28),Z2700,Z2700⟩,⟨Z3665,(R (R Z7205 u28 28) u75 75),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z976 20),(R Z4973 u114 114),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1945 u46 46),Z5662,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2951 121),(R Z6829 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3841,Z7409,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4403,Z7641,(R u72 Z285 72)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5261,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2388 126),(R Z5810 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3302 126),Z6968,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R Z4744 u76 76),Z7774,Z599⟩,⟨Z1641,(R (R Z5465 u91 91) u106 106),Z1641,Z1641⟩,⟨(R Z2586 u58 58),Z6271,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3515,(R Z7072 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u72 Z799 72),(R Z4858 u76 76),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1831,(R Z5576 u114 114),Z1831,Z1831⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6694 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3712,(R Z7265 u75 75),Z3712,Z3712⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4996 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1984 7),(R Z5687 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z6854,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z3878,Z7466,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4027 u76 76) u114 114),(R Z7522 u28 28),(R u65 Z31 65)⟩,⟨Z1109,Z5029,Z1109,Z1109⟩,⟨Z2083,Z5725,Z2083,Z2083⟩,⟨Z3116,Z6892,Z3116,Z3116⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4529 u114 114),(R Z7708 u44 44),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1475,Z5296,Z1475,Z1475⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z5868,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3372,(R Z6998 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4801 u76 76) u91 91),(R Z7843 u44 44),(R Z674 u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5497 u91 91) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6418,Z2651,Z2651⟩,⟨Z3589,(R Z7118 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨Z1861,(R (R Z5611 u106 106) u114 114),Z1861,Z1861⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),Z6740,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,⟨Z3761,Z7320,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4199,(R Z7561 u44 44),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5213 u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2285,(R (R Z5759 u106 106) u107 107),Z2285,Z2285⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z453,(R Z4615 u107 107),(R Z7738 u28 28),Z453⟩,⟨Z1553,(R Z5431 u91 91),Z1553,Z1553⟩,⟨Z2495,Z6022,Z2495,Z2495⟩,⟨Z3427,Z7024,Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4819 u76 76),Z696,Z696⟩,⟨Z1751,(R Z5523 u107 107),Z1751,Z1751⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6526,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3632,Z7156,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z922 20),Z4935,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u117 Z1903 117),(R Z5641 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2938 57),Z6791,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3825,(R Z7354 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4335 u91 91) u107 107),(R Z7608 u44 44),(R u72 Z180 72)⟩,⟨(R u72 Z1222 72),Z5245,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2330,(R Z5788 u106 106),Z2330,Z2330⟩,⟨Z3254,Z6938,Z3254,Z3254⟩⟩,⟨⟨Z512,Z4703,(R (R Z7759 u28 28) u44 44),Z512⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5449 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u121 Z2548 121),Z6163,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3456,(R (R Z7049 u44 44) u75 75),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R Z4842 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5554 u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6615 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3674,(R (R Z7223 u44 44) u75 75),Z3674,Z3674⟩⟩,⟨⟨(R u20 Z983 20),(R Z4981 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1951,(R (R Z5666 u106 106) u114 114),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6839 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3860,(R Z7440 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z290,Z4425,Z7657,Z290⟩,⟨(R Z1364 u28 28),Z5267,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z5821,Z2402,Z2402⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩,⟨⟨Z623,(R Z4750 u76 76),Z7798,Z623⟩,⟨Z1649,(R (R Z5471 u91 91) u106 106),Z1649,Z1649⟩,⟨Z2623,Z6294,Z2623,Z2623⟩,⟨Z3527,(R Z7078 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z811,(R (R (R Z4862 u76 76) u106 106) u114 114),Z811,Z811⟩,⟨(R Z1844 u44 44),Z5587,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6702,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3718,(R Z7273 u75 75),Z3718,Z3718⟩⟩,⟨⟨Z1077,(R Z5002 u106 106),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5696 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6861,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z3882,Z7481,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36546 ok36546)
