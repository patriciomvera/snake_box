import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 999907976310145094) (lf 90117)) (node (lf 12819095707) (lf 9150422815860589019164) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511622) (lf 1117015866312949856) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449927727) (lf 828744804203675660) (lf 7449927727) (lf 7449927727))) (node (node (lf 1188963496839159814) (lf 12482723851) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055131685) (lf 12885590080) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 16443179131) (lf 1695823) (lf 1695823)) (node (lf 1121531563521933496) (lf 999876090472939532) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214731789) (lf 112163608428551) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703204) (lf 918828888695078956) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248285167640) (lf 16443179040) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3178773) (lf 891797393312579610) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 774702704428941336) (lf 2214797333) (lf 2214797333)) (node (lf 106115691405487) (lf 918836584202731578) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942032) (lf 1103496271471706186) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 8560289139485441769508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 1144000075715477532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455598217) (lf 981896875664425036) (lf 114912455598217) (lf 114912455598217)) (node (lf 958547) (lf 8191048000041778364428) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 15435874315) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 126457528238156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1103503963624030216) (lf 14966972615) (lf 14966972615)) (node (lf 1810621) (lf 891794094777696276) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 123154631229524) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 9372062976718496792620) (lf 12819161239) (lf 12819161239)) (node (lf 122610245001371) (lf 1103475378334548006) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 8191147086930162090010) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 1117002668952191000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 1144016568390025274) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 8191246172719034187814) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 105564659515436) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980291) (lf 1117015860944044116) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 7305658327697637818380) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 1116987273641295883) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 1103466581033435156) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018049) (lf 101165002768404) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465171) (lf 1117012562409111563) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115739) (lf 136352864600116) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701911) (lf 882802292242808880) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 101166210138144) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1116976278525476888) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 981890278594658368) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 6494001586253917896712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 7305793455477668479024) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 774704900767711243) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 14630469684) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 1144040757645852758) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 936849886958714892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 102260219002891) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 981879282806980652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054807) (lf 1103478675795738646) (lf 6376054807) (lf 6376054807)) (node (lf 3260681) (lf 828759098526138390) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 9371648634557661675544) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 126450683002932) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 134705745166440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 6494001601647080685604) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873428) (lf 774704903452196892) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953868503918561476612) (lf 126457259802708) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15839543498) (lf 5682263784414951669772) (lf 15839543498) (lf 15839543498)) (node (lf 3244383) (lf 999910180299456586) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 14966841503) (lf 109961632464924) (lf 14966841503) (lf 14966841503)) (node (lf 927851487757353094) (lf 139651399532644) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449976937) (lf 8191029985643268849676) (lf 7449976937) (lf 7449976937))) (node (node (lf 7379382255801213173892) (lf 13690830859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 126456722931776) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 1103466580228128776) (lf 7449747535) (lf 7449747535)) (node (lf 1007675) (lf 828744804740546580) (lf 1007675) (lf 1007675))) (node (node (lf 3288473609) (lf 112155958018059) (lf 3288473609) (lf 3288473609)) (node (lf 12819308723) (lf 1144008871808499756) (lf 12819308723) (lf 12819308723)) (node (lf 52232909840411) (lf 111058526748704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326229) (lf 6272640667264605274138) (lf 3326229) (lf 3326229))) (node (node (lf 101715094462613) (lf 1116976278525083672) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 981886979388637242) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 999913474338046032) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7231916401692590342182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1035913683047989276) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 1144026463994675276) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974931) (lf 765688905285763084) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 16644137080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 14630469716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292496) (lf 666609718919331852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 14093884496544902529118) (lf 7231862348601457147924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422740499) (lf 136348770959444) (lf 3422740499) (lf 3422740499)) (node (lf 855785096216887446) (lf 981886979388424244) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 999920078253801626) (lf 1103486373450989606) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 101165405421594) (lf 3178785) (lf 3178785))) (node (node (lf 120407194837147) (lf 83569595285528) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421873) (lf 981894682815184960) (lf 106115691421873) (lf 106115691421873)) (node (lf 65428391780423) (lf 6493929528659879837704) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375437) (lf 936849888971980842) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 10200743947) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 11543429164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 139646433263700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 747674511339733004) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 13422198795) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1103478675661520916) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 7674539171474529533974) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 1008918473160097844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664186958) (lf 1103496269726875696) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3309867) (lf 936845484885409824) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 10469408796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 1116998268758032448) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 7231916385199915925512) (lf 7047274597) (lf 7047274597)) (node (lf 3211609) (lf 909831590682116158) (lf 3211609) (lf 3211609)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 16643981364) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323589) (lf 9150593986731289870426) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114800375) (lf 7674701295563557027852) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 102261292744715) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 837764094328520748) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038389123694614) (lf 909809595953266710) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 105563317338136) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 1035947767908483124) (lf 12953559197) (lf 12953559197)) (node (lf 1144036915530023070) (lf 1103490773108179006) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 7674611236765148987428) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 123158724870230) (lf 112713432342723) (lf 112713432342723)) (node (lf 15168258218) (lf 6272559594774731063308) (lf 15168258218) (lf 15168258218)) (node (lf 3408225) (lf 114361558220880) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 35736342732825) (lf 918820091528314908) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 112156897607756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944113) (lf 6125012663782550487052) (lf 7449944113) (lf 7449944113))) (node (node (lf 1138699) (lf 1106006) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786243596) (lf 14631370842) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 1103475376321282056) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 828747003763834900) (lf 2105581) (lf 2105581))) (node (node (lf 5436219409) (lf 112159514984524) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 981879283478380588) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388194831515674) (lf 1103478676735262756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 7010528444612839030810) (lf 3293463) (lf 3293463))) (node (node (lf 84122707067016) (lf 900825488791437336) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325179) (lf 1008908577555529786) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1103509466953613406) (lf 1859747) (lf 1859747)) (node (lf 3260741) (lf 855785095410728998) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 9150566931048665137180) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249731208) (lf 6711590996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007667) (lf 909804095509102604) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 837764092583575563) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 16643981396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 909804098797781004) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754603131070) (lf 7231916391796985692180) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 14161191059) (lf 123154631229526) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 981890277923356724) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853197) (lf 1103509463195516966) (lf 14832853197) (lf 14832853197)) (node (lf 3326241) (lf 8191246166121964421146) (lf 3326241) (lf 3326241))) (node (node (lf 120407194820755) (lf 1008889885857857560) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197695665) (lf 8486421113790339317824) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 6493947543058389352456) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 882806693846089776) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 864774695634010123) (lf 9463472261) (lf 9463472261)) (node (lf 94569074278532) (lf 126455380754476) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1035947767908483158) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 7674611223571009454092) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 9328836660) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 936831191234117654) (lf 3326211) (lf 3326211))) (node (node (lf 83418980840614172431630340) (lf 139646433263627) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276699) (lf 119852807913524) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 1044931878828441648) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440941) (lf 114361557975072) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 10469687324) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1008918480139583564) (lf 13624729795) (lf 13624729795)) (node (lf 1621361843598311524) (lf 792708308590264328) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359067) (lf 936856486981271620) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 12482936890) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 9371981937213971415130) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089207) (lf 8191246158425383026700) (lf 2089207) (lf 2089207))) (node (node (lf 1433735) (lf 105558753935371) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 900825490133614636) (lf 3959840803) (lf 3959840803)) (node (lf 8120967255) (lf 765696606900404250) (lf 8120967255) (lf 8120967255)) (node (lf 3326221) (lf 8191246163922941165590) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 10201251864) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 1117019159478976564) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 1103509465208782916) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 7305703376888051138596) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 85767678754844) (lf 6375612447) (lf 6375612447)) (node (lf 918844288368394372) (lf 139651399532630) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892973) (lf 7231790286609372577804) (lf 892973) (lf 892973)) (node (lf 3424613) (lf 7674737355146901635140) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 981870486714220572) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035271) (lf 1008918473160179788) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657385143260479568) (lf 7231817308207136849932) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 614411) (lf 15033171979) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 16644636792) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 1103489669972656136) (lf 14027448519) (lf 14027448519)) (node (lf 2007261) (lf 7674539170375017906196) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 9328836692) (lf 11879456905) (lf 11879456905)) (node (lf 16577405079) (lf 9371954890327439704108) (lf 16577405079) (lf 16577405079)) (node (lf 121510733439131) (lf 1103490771363348516) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244315) (lf 8191120065332397817882) (lf 3244315) (lf 3244315))) (node (node (lf 101165338624136) (lf 109961364029464) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325151) (lf 9150566947541339553850) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 6493884492663606050824) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 936849888703545382) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1144000075715608604) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 119853479051348) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 111830139851395718072385586) (lf 7453223273088327909388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479093893) (lf 94563771711499) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 819286) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 76973666582540) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249067257) (lf 891813891221798932) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013756563) (lf 139646433148939) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 119860189937716) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 1103509463463952426) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8560226083593100328986) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539944263818) (lf 8265123213309972791320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231119024) (lf 1144019866924777536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608413863) (lf 792708304429383688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 999900284157935664) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 1008889885857349643) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 12885426228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 1117015860944044118) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040053) (lf 7453277316283856453644) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 139646432870411) (lf 647199) (lf 647199)) (node (lf 4362477613) (lf 136354877866086) (lf 4362477613) (lf 4362477613)) (node (lf 5704818709) (lf 1103509461987557396) (lf 5704818709) (lf 5704818709)) (node (lf 3383707) (lf 7231862349700968775702) (lf 3383707) (lf 3383707))) (node (node (lf 85772108734610) (lf 702645110390882328) (lf 85772108734610) (lf 85772108734610)) (node (lf 855787295844221082) (lf 139646433132596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 114361558278224) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 1044949469739221024) (lf 3211569) (lf 3211569))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 13422477396) (lf 15235375299) (lf 15235375299)) (node (lf 15638249672) (lf 101164197462024) (lf 15638249672) (lf 15638249672)) (node (lf 3490139) (lf 936857586492899398) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9739988966106397196292) (lf 11543830572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 12483067962) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 9371981940512506298464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303956185273) (lf 909804097925365772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695919) (lf 1008911876090232843) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 981894681473007660) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 936833392740794394) (lf 6510256153) (lf 6510256153)) (node (lf 3260687) (lf 747682203089240090) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 126454038577176) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732417495893935505438) (lf 1008916280176803898) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345490641) (lf 999907976779907142) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 999900283352629284) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 1144000075715215388) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1117012567778066522) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 8191020978444014092300) (lf 1941709) (lf 1941709)) (node (lf 3408231) (lf 8560289157077627813956) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8560289163674697580624) (lf 155653)) (node (lf 14966579355) (lf 8043645193033766928412) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1144037464077221984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523735119) (lf 7010438364923710062604) (lf 8523735119) (lf 8523735119))) (node (node (lf 110511187370117) (lf 12886007872) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 12885606464) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103458883646619656) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410180968632) (lf 1044912086746726412) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473613) (lf 13422460935) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 9371864818334892130348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956272664) (lf 134702925594656) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3195157) (lf 909811792090497050) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 774702705502683160) (lf 1677893641) (lf 1677893641)) (node (lf 106115691405471) (lf 9150503897146556252218) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 999910175803162698) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473729) (lf 828755801064947750) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 981870486714236956) (lf 1335331) (lf 1335331)) (node (lf 128106595131529) (lf 1008918473428697164) (lf 128106595131529) (lf 128106595131529)) (node (lf 958515) (lf 8559982881516640485388) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 15436177510) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 136353133035596) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480378728646) (lf 1103509461182251016) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153055660864929980) (lf 936830091722489876) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1543675923) (lf 6711574539) (lf 1543675923) (lf 1543675923)) (node (lf 16577454247) (lf 918836583665713204) (lf 16577454247) (lf 16577454247)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 909828290133966874) (lf 3473693) (lf 3473693))) (node (node (lf 85232590831888008332066826) (lf 1144024266716463128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 9372062984415078187066) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 828743704423596040) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 8560289140584953397286) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 85771235328007) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 13423181868) (lf 29140078338053) (lf 29140078338053)) (node (lf 14698520779) (lf 1144037459110920276) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 7453232280287582666764) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 1144008871808172043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 14630551642) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 134700106776596) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 7674755343157132083220) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004497941) (lf 1144034160575987723) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 112155823800372) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1103490772168654896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 101166478606368) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 1143997876692353048) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 8486484164185122619456) (lf 5033746499) (lf 5033746499)) (node (lf 1108013067185733798) (lf 828753600028393480) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490133) (lf 7674737344151785357360) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 85765396856843) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 15033172020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 1144050653250650198) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800679) (lf 999900281742016524) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 102263910203450) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 94564711301164) (lf 105564995961004) (lf 105564995961004)) (node (lf 7986667591) (lf 134702523662358) (lf 7986667591) (lf 7986667591)) (node (lf 3293449) (lf 7231916392896497319958) (lf 3293449) (lf 3293449))) (node (node (lf 10256524826167014998022) (lf 94568200896536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 136347495612468) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479582) (lf 127555697860712) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873420) (lf 8043555121041219354652) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512599404548) (lf 136352864600148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15839543466) (lf 666609712812425228) (lf 15839543466) (lf 15839543466)) (node (lf 3277151) (lf 111063023337546) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 35736342749213) (lf 981894680399265820) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486430125394151096454) (lf 1117019164847833190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976913) (lf 675616917301673996) (lf 7449976913) (lf 7449976913))) (node (node (lf 900799099506311300) (lf 1106004) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292772) (lf 136352327729216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 134699301470216) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 7674521155976508391444) (lf 1007725) (lf 1007725))) (node (node (lf 5435957257) (lf 981896874993221643) (lf 5435957257) (lf 5435957257)) (node (lf 12416606375) (lf 94564711579692) (lf 12416606375) (lf 12416606375)) (node (lf 12765696389844703002698) (lf 114357061681184) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162391) (lf 828753601236353050) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 1143997876691959832) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114341567) (lf 102261292957754) (lf 17114341567) (lf 17114341567)) (node (lf 1892579) (lf 1103509466014089296) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 7305703377987562766374) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 3422904355) (lf 1116978477548617756) (lf 3422904355) (lf 3422904355)) (node (lf 8560226109437932765320) (lf 9150621000632472748108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974899) (lf 101164465258508) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 17046757502) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 15033172052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 1103478675124649996) (lf 114912858317001) (lf 114912858317001)) (node (lf 14093884496544902529086) (lf 6494001592850987663380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 82814444134824463330082835) (lf 139646433132555) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974287270054) (lf 1116994970222805044) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 990912328639266970) (lf 1103489671985922086) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 7674701303260138422298) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 1116976278525345816) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 1008916280579457088) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 828744803935240200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 999900283755282474) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 10201686040) (lf 2483200005) (lf 2483200005)) (node (lf 94569074278532) (lf 119858310889516) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1117019159478976596) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 112155286732811) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 15033204832) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 792714906532446228) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 738672804677025814) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 1117015862219309152) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957843482) (lf 112156897542196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 936845487771353136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 107764488110112) (lf 3326251) (lf 3326251))) (node (node (lf 1279039888305635340) (lf 13423050780) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 112163608494156) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227993) (lf 936853188446388286) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 85767544340491) (lf 319495) (lf 319495)) (node (lf 10994520702001000833034) (lf 17046683700) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 1035947767908565082) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 8191210129628363997196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1116994970222805003) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 837764095402262572) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510272597) (lf 936831193717538838) (lf 6510272597) (lf 6510272597)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 10671562903) (lf 13423018008) (lf 10671562903) (lf 10671562903)) (node (lf 12684992669) (lf 1117012562409111604) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1103496270666399806) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 109961632186396) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 13422592086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 1044957171689521246) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 8043699236229295472668) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614661) (lf 1035940071327039564) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449747505) (lf 6272586616372495335436) (lf 7449747505) (lf 7449747505))) (node (node (lf 106507) (lf 704523) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 15034024032) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1103478674856214536) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 7231817312605183361044) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 1117004865827602443) (lf 9731940489) (lf 9731940489)) (node (lf 16577454265) (lf 9150566939844758159404) (lf 16577454265) (lf 16577454265)) (node (lf 104576584825607806998102042) (lf 792723702625468452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326231) (lf 7305676349792728727578) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 7527136356769936703512) (lf 101165338640532) (lf 101165338640532)) (node (lf 140200551866543) (lf 102261292974138) (lf 140200551866543) (lf 140200551866543)) (node (lf 55531981545509) (lf 122053643321438) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342661) (lf 882806693175001126) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1008892085149630492) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 126450683002964) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 936825693675978764) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 864785690750451723) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 17046683732) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1103496267310956556) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153061708849987774) (lf 7305703368091958116372) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10403111059) (lf 6711590923) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 112163608428596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853149) (lf 134701315375142) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 7674755346455666966554) (lf 3178789) (lf 3178789))) (node (node (lf 120409073868947) (lf 83569595301912) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118384) (lf 9150503900445091135552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608643239) (lf 7453178234893030866952) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539277) (lf 891813893100847152) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000343173) (lf 83571944095768) (lf 10000343173) (lf 10000343173)) (node (lf 11544076420) (lf 136350985551916) (lf 11544076420) (lf 11544076420)) (node (lf 44535388872717) (lf 1117012562409111638) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 8191120057635816423436) (lf 958565) (lf 958565))) (node (node (lf 385035) (lf 119852807651339) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 15435874404) (lf 12819226791) (lf 12819226791)) (node (lf 119860928987282) (lf 909808496441638932) (lf 119860928987282) (lf 119860928987282)) (node (lf 3350935) (lf 999881586956828694) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657349) (lf 1144050653250650123) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911211163) (lf 123151745450036) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 134701986463792) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 122058139484192) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 119857237147676) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 112163608625228) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915977) (lf 891813890416492552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 999906881764573252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 85768618082315) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 12482953274) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 9372063002007264231514) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023655) (lf 8560181039900245147660) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 105558888153099) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 8043645201829859950636) (lf 3959840787) (lf 3959840787)) (node (lf 6510272537) (lf 765696607303057434) (lf 6510272537) (lf 6510272537)) (node (lf 3162383) (lf 7674755344256643710998) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956079) (lf 918844287629230138) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510223393) (lf 134703328641092) (lf 6510223393) (lf 6510223393)) (node (lf 3506491) (lf 7674638258362913259556) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 981870486713958428) (lf 2080595991) (lf 2080595991)) (node (lf 109964384813188) (lf 1008926176720978010) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693645) (lf 7305577262904345001996) (lf 7315693645) (lf 7315693645)) (node (lf 3457381) (lf 8560181070686570725444) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 1008892084881096732) (lf 53330676293649) (lf 53330676293649)) (node (lf 114912455614601) (lf 112156897624140) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657385143260479536) (lf 7305604284502109274124) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1155211) (lf 1106020) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 13690896460) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 1103490769484300296) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 738671705165398036) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 119852807913479) (lf 14026940553) (lf 14026940553)) (node (lf 12819259559) (lf 1116987273641754668) (lf 12819259559) (lf 12819259559)) (node (lf 121510733373595) (lf 1103496268921569316) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 765696606430642202) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 981894680130830360) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751483038) (lf 9371927876426256826426) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 107598678058756990325784612) (lf 828739306377019400) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 9372062967922403770396) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500821782538) (lf 1035947767908483156) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023669) (lf 7674584201973245181964) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 981879282806915083) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 15435874390) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 134699570544652) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249067233) (lf 936849887495585812) (lf 17249067233) (lf 17249067233))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 123158724870196) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 936833392271032346) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 9371927857734559154200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620096901296) (lf 981890277923536960) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108013067185963206) (lf 101164196823048) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3260753) (lf 1044936280431722544) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368157466630) (lf 13690830900) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249124497688531337228) (lf 1144037459110920278) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 864793387331960843) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 139654620758136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308434414017740820) (lf 1044916485665652756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 7674584207470803320854) (lf 3178761) (lf 3178761))) (node (node (lf 83572884127876) (lf 8264843990133075312664) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 119852807929908) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612367) (lf 134704134553680) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244337) (lf 114356591919136) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 139648446742556) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 119860189937748) (lf 1613893) (lf 1613893)) (node (lf 16644907208) (lf 7674737322161552801800) (lf 16644907208) (lf 16644907208)) (node (lf 3539291) (lf 999907981276201030) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9739988966106397196292) (lf 11543085067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 9372063005305799114848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153058410315284712) (lf 8191291194421656813580) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7600842271574581133446) (lf 105559827677195) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 109962706321452) (lf 12550824099) (lf 12550824099)) (node (lf 8120868889) (lf 1103509462390210586) (lf 8120868889) (lf 8120868889)) (node (lf 3293455) (lf 765696601867157530) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 136349643374616) (lf 2214797335) (lf 2214797335)) (node (lf 11732696719620923834398) (lf 109963645845562) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1153045214564942032) (lf 1103509465343000646) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309887) (lf 1044936279626416164) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 900822190524940316) (lf 6375596055) (lf 6375596055)) (node (lf 12027664488512300269574) (lf 1144034165542338650) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941677) (lf 8559955859918876213260) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 1044942873072304196) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 1044957166723465310) (lf 286725)) (node (lf 12819095703) (lf 918844285615964188) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 126457259802724) (lf 127007083520195) (lf 127007083520195)) (node (lf 8523735087) (lf 7453160222693544607756) (lf 8523735087) (lf 8523735087))) (node (node (lf 110511187435657) (lf 12885426187) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 119859653066816) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103463281693196296) (lf 5436465223) (lf 5436465223)) (node (lf 1040507) (lf 675621310113693716) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 123158724870155) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 94564711563308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956256280) (lf 134703328296992) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3227925) (lf 936833390257373210) (lf 3227925) (lf 3227925))) (node (node (lf 2214797321) (lf 9371720692151699734552) (lf 2214797321) (lf 2214797321)) (node (lf 140200686117051) (lf 9371864826031473524794) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589652176) (lf 1103509465611436106) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506497) (lf 828759099599880230) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 1008892084881113116) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 9150593979034708475980) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 693631315811188748) (lf 1007735) (lf 1007735))) (node (node (lf 42333143932933) (lf 16644104312) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 139651667968076) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 134699302109192) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 6493992585651732906004) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 9328951380) (lf 1812111379) (lf 1812111379)) (node (lf 16577454231) (lf 102260219002932) (lf 16577454231) (lf 16577454231)) (node (lf 999920078253867210) (lf 792724802137096230) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 936849887898239002) (lf 3490077) (lf 3490077))) (node (node (lf 87421711769747) (lf 83568655761432) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 918844288031883328) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 675614713043927048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 999890384124100646) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 702645106632753163) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 126450683117652) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 8191102043237306908684) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 102258474123275) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1103472078591655956) (lf 5839167571) (lf 5839167571)) (node (lf 1157564758855778496) (lf 1044916484793237524) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 46731190542357) (lf 123152013983755) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 112155958018100) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 891809491497566256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 999892582073188384) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 9372062965723380514840) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 9150566950839874437184) (lf 5570617411) (lf 5570617411)) (node (lf 1108012517094375590) (lf 828759097586614280) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408215) (lf 891809490625151024) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 837755296490422283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 819252) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1008926170010091610) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 7305766414088694906892) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 102260353220619) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 1116987273641361452) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839052823) (lf 1103486372377247766) (lf 5839052823) (lf 5839052823)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 10200973336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 139646433148980) (lf 12685107357) (lf 12685107357)) (node (lf 9371954918371161129118) (lf 16443179118) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 7231871364596804927524) (lf 3473717) (lf 3473717))) (node (node (lf 8117414155484147122316) (lf 774704904525938716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 139651399532628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15839346858) (lf 6051198665889813790732) (lf 15839346858) (lf 15839346858)) (node (lf 3318163) (lf 999913478834339920) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 109961632579612) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035937878814244998) (lf 1144050658216755320) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976881) (lf 693631310576697356) (lf 7449976881) (lf 7449976881))) (node (node (lf 900803497552822404) (lf 688139) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532859376786292748) (lf 1638484) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 208915397509228) (lf 6051225691885624573972) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 3288604689) (lf 1008918473160097803) (lf 3288604689) (lf 3288604689)) (node (lf 12416606359) (lf 1116987273641639980) (lf 12416606359) (lf 12416606359)) (node (lf 12765696389844703002650) (lf 122053643190304) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 7453232287984164061210) (lf 3227927) (lf 3227927))) (node (node (lf 101715094446217) (lf 837753099212242968) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325103) (lf 1116994970223018042) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 114357061926992) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 7674638259462424887334) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 981870487385358364) (lf 11208532131) (lf 11208532131)) (node (lf 1044945627757707400) (lf 9372062994310682837068) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007715) (lf 882782497342226444) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 17046683659) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 819284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 134702523580428) (lf 123709085573325) (lf 123709085573325)) (node (lf 14093884496544902398014) (lf 828753600833699860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10134659219) (lf 119852807929867) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270038) (lf 109964048203828) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 999919527894007962) (lf 1103490771497566246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 8560172040397571784730) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 1143997876692221976) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744817) (lf 109964048498752) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440973) (lf 8560172049193664806954) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630683653) (lf 774702701744422923) (lf 4630683653) (lf 4630683653)) (node (lf 11544076450) (lf 123156845821996) (lf 11544076450) (lf 11544076450)) (node (lf 44535388921925) (lf 1144050653250650196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 5637570571) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 134702523645972) (lf 5839151123) (lf 5839151123)) (node (lf 3252619) (lf 792716001010778134) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 1144037459110920203) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104749883086422042) (lf 1117004865827602484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 999895882152001584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375405) (lf 108863999754272) (lf 3375405) (lf 3375405))) (node (node (lf 1279038238836817932) (lf 112160655638556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 112163608510540) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 7453277314084833198088) (lf 8121032807) (lf 8121032807)) (node (lf 3277145) (lf 999903583229689918) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 85767678558219) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 13423296570) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301325) (lf 1117012562409193562) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040055) (lf 7453376395475658784780) (lf 2040055) (lf 2040055))) (node (node (lf 1695883) (lf 1144016568389681163) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 1103496267982045206) (lf 8120885333) (lf 8120885333)) (node (lf 3260685) (lf 101165136986134) (lf 3260685) (lf 3260685))) (node (node (lf 10671546515) (lf 112160387203096) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1117015860944044084) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1103509464806129726) (lf 6510338129) (lf 6510338129)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 918820090991247388) (lf 2214846487) (lf 2214846487)) (node (lf 112163609419970) (lf 126457259802710) (lf 112163609419970) (lf 112163609419970)) (node (lf 893029) (lf 828743704692031500) (lf 893029) (lf 893029)) (node (lf 3375461) (lf 122058139615326) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 53328528777233) (lf 9150503880653881835548) (lf 53328528777233) (lf 53328528777233)) (node (lf 128106595147973) (lf 1117004865827668044) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726385) (lf 828747003226963980) (lf 7315726385) (lf 7315726385))) (node (node (lf 221195) (lf 1138774) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 1638500) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 134702523547656) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 7305604288900155785236) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 1144026463994478603) (lf 11879456909) (lf 11879456909)) (node (lf 12416508055) (lf 1008900881242652716) (lf 12416508055) (lf 12416508055)) (node (lf 122610379350219) (lf 134702523777060) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 7453250302382673575962) (lf 3162395) (lf 3162395))) (node (node (lf 828746454143238280) (lf 8043645190834743672856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866527) (lf 1116994970223034426) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 134705744560232) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9150593952646429409308) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 136347495612500) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 6272631652368769122316) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 14630469718) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 999876090942701580) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754602934462) (lf 7674638249566820237332) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 12013723795) (lf 9328951382) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 13422460980) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1103478677137915946) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 8191264180520473935898) (lf 3227941) (lf 3227941))) (node (node (lf 6862900449933387776138) (lf 1116976278525362200) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231151800) (lf 105559827841088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805324288199) (lf 8191047997842755108872) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 909828291610361904) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 83568521052171) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 123152013983830) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958549) (lf 765688909849247756) (lf 958549) (lf 958549))) (node (node (lf 385031) (lf 6711312395) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 16643981412) (lf 1450033) (lf 1450033)) (node (lf 5704933445) (lf 1103496267847827476) (lf 5704933445) (lf 5704933445)) (node (lf 3449251) (lf 1044917583901622294) (lf 3449251) (lf 3449251))) (node (node (lf 702645114753925252) (lf 85772107743256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102816351084699) (lf 6711574580) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862875) (lf 134703329247300) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506477) (lf 127555697704992) (lf 3506477) (lf 3506477))) (node (node (lf 103914386186381) (lf 123155772080156) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 1035940077903855692) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093896) (lf 936849886690279432) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440987) (lf 107764488454212) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1116978477548142603) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 119859250413626) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 1117015860944076896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2039929) (lf 891789699415851020) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 981890277923356683) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 9150449846254446313516) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 909811794976522266) (lf 8120885273) (lf 8120885273)) (node (lf 3211535) (lf 8191291199919214952470) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 109963645714490) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457250336) (lf 936857581996605510) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 891813892295540772) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 85768618278940) (lf 4228112411) (lf 4228112411)) (node (lf 112163408068740) (lf 119860190019674) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693613) (lf 7453151215494289850380) (lf 7315693613) (lf 7315693613)) (node (lf 3506533) (lf 8560199085085080240196) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 85768618541084) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128106595147913) (lf 1117004865827684428) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260282928) (lf 7453178237092054122508) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1269899) (lf 819211) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1103496267042521096) (lf 13893198023) (lf 13893198023)) (node (lf 1941725) (lf 101165002129428) (lf 1941725) (lf 1941725))) (node (node (lf 14027202705) (lf 119852807913483) (lf 14027202705) (lf 14027202705)) (node (lf 12819259543) (lf 1144008871808630828) (lf 12819259543) (lf 12819259543)) (node (lf 122610245066955) (lf 1103509463061299236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 828759098794573850) (lf 3375389) (lf 3375389))) (node (node (lf 50031738724379) (lf 1008916277895102488) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 9150593969139103825978) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 5534689829625983565832) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 1044936279760633894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 11543150636) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 1117012562409111636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 8560027917512914272268) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 1008900880973791243) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 16643981398) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 76974069235724) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249067201) (lf 999900282278887444) (lf 17249067201) (lf 17249067201))) (node (node (lf 7748434236364146507923) (lf 1008926172627337306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 13422592052) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690034775) (lf 1103486374122078256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 999883787054333978) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 9150593950447406153752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 105559827857472) (lf 1597507) (lf 1597507)) (node (lf 1108013067185963174) (lf 1044909887320227848) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342673) (lf 101166881816624) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368627269638) (lf 688180) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724082885) (lf 136347495727190) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 8191147079233580695564) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 109963645501451) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 918828887084269612) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151175) (lf 134700107415572) (lf 5839151175) (lf 5839151175)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529))) (node (node (lf 85771907383428) (lf 702645111464624152) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 123151745466420) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699612319) (lf 114361558327376) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 1044957166320730144) (lf 3309873) (lf 3309873))) (node (node (lf 846763051944411276) (lf 774704901304713244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505150531) (lf 123158724870228) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906463915) (lf 8191291192222633558024) (lf 15906463915) (lf 15906463915)) (node (lf 3162463) (lf 1044943977549987910) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1188959098322862084) (lf 1105972) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1117019159478976612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445854497302812360888) (lf 936825695689637900) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187857) (lf 1116998268757737483) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1035937877001551916) (lf 12550824083) (lf 12550824083)) (node (lf 8120967193) (lf 134701314785312) (lf 8120967193) (lf 8120967193)) (node (lf 3326223) (lf 101165404782618) (lf 3326223) (lf 3326223))) (node (node (lf 1677910025) (lf 139648178307096) (lf 1677910025) (lf 1677910025)) (node (lf 11732696719070832476190) (lf 1035937877941076026) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709958095056) (lf 134703462858822) (lf 123709958095056) (lf 123709958095056)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 123158724903008) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 666609718046916620) (lf 15906480301) (lf 15906480301)) (node (lf 3309929) (lf 7674755370644922777670) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 109961632448540) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 136352864600164) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503584176538181550126) (lf 7674521151578461880332) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 684626317392527492) (lf 1638535) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 12885721152) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1103464381204840456) (lf 6376005711) (lf 6376005711)) (node (lf 1007707) (lf 6493929535256949604372) (lf 1007707) (lf 1007707))) (node (node (lf 2214731785) (lf 112155823800331) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461588500) (lf 1116987273641623596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 134703462531104) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 7453223280784909303834) (lf 3277077) (lf 3277077))) (node (node (lf 84122774184073) (lf 83569595023384) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 102260353433658) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 134703731294282) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7010555472807673069606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 85768618557468) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747652) (lf 1117004865827799116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974947) (lf 738667307118886924) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 16643981323) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 704596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 1103463281961631756) (lf 6510223437) (lf 6510223437)) (node (lf 69826438225983) (lf 828752501322055700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 136347495596043) (lf 1812127763) (lf 1812127763)) (node (lf 16577257623) (lf 102260353220660) (lf 16577257623) (lf 16577257623)) (node (lf 999920078253867162) (lf 134702523793446) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 999900282681540634) (lf 3522845) (lf 3522845))) (node (node (lf 102815008792731) (lf 1008889885857841176) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 109964048384064) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 6051207670890045292552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 909828291207708714) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 11543412780) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698504387) (lf 136347495727188) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 8560036924712169029644) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 105557411659787) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1103473178103300116) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 7453178242589612261398) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 1117015860944044039) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 981896874993221684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418591) (lf 1103492971191943216) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244331) (lf 101166881308704) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 1035933474257403968) (lf 6644359235) (lf 6644359235)) (node (lf 1908841) (lf 7010555456314998652936) (lf 1908841) (lf 1908841)) (node (lf 3178841) (lf 8560289146082511536176) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 864776894657298443) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 15435874356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 8486511200076538052698) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 7453340366678639755276) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 981886979388424203) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 7527109346167288709164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 792716005171658774) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044749778950) (lf 102264782405656) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953559213) (lf 119853479051316) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621381278) (lf 1103489673596534846) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506485) (lf 7231889378995314442276) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651824268) (lf 9150359765465805717532) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11953940565911115702276) (lf 119860189937750) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 129757540335786) (lf 6124985642184786214924) (lf 129757540335786) (lf 129757540335786)) (node (lf 3342687) (lf 1044949475108126800) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 1035937875927810076) (lf 18143888220177) (lf 18143888220177)) (node (lf 1035941177416278150) (lf 112155958083660) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449944145) (lf 6051225687487578062860) (lf 7449944145) (lf 7449944145))) (node (node (lf 900803498022609030) (lf 1138772) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11068532857727317475340) (lf 1638486) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 1103473177297993736) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 6125012668180596998164) (lf 2105589) (lf 2105589))) (node (node (lf 5436088337) (lf 112156897542155) (lf 5436088337) (lf 5436088337)) (node (lf 12819308711) (lf 8265123224305089069100) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844702937114) (lf 134705744511008) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 6494019610548032061466) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 837753099346460696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325087) (lf 1144016568389894202) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 134704133947472) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 792724801264680998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 123151745466452) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007699) (lf 891789696731185164) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 94561490010123) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 15435874388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1103489670241091596) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754603131102) (lf 828759098391920660) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 10403094675) (lf 123151745466379) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 105558753935412) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101305051) (lf 1103496269055787046) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 7674737332057157451802) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 981868287690981400) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 918839883811356736) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 8559964864919107715080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 855785096081817648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 837753097467133963) (lf 4630814725) (lf 4630814725)) (node (lf 11074289796) (lf 11543543852) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921869) (lf 119853479051350) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 7453250294686092181516) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 90119) (lf 5771788299) (lf 90119) (lf 90119)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1103486372243030036) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 101165136347158) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 136347495727115) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 5772050484) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658228184424395685918) (lf 1103509463866605616) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 111063023042592) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305586188) (lf 10469670940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 981896882375311436) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 7674638242969750470664) (lf 8121032805) (lf 8121032805)) (node (lf 3342681) (lf 891820490707484740) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 112162668904506) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1144034160576069722) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783975) (lf 7674737324360576057356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302663) (lf 918839882200645643) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 5839167513) (lf 1103509462121775126) (lf 5839167513) (lf 5839167513)) (node (lf 3293453) (lf 7674737329858134196246) (lf 3293453) (lf 3293453))) (node (node (lf 711652314142883974) (lf 10201235480) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356244527) (lf 139646433263668) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338081) (lf 1103496271069052996) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 7231916400593078714404) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 85767544537116) (lf 4228128799) (lf 4228128799)) (node (lf 918844288368394372) (lf 136352864600150) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893005) (lf 7010429357724455305228) (lf 893005) (lf 893005)) (node (lf 3391845) (lf 127555697754216) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 85767679016988) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 1144026463994544204) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047094321) (lf 7010456379322219577356) (lf 7047094321) (lf 7047094321))) (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 15436677222) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1103486371437723656) (lf 14027448523) (lf 14027448523)) (node (lf 2007277) (lf 7453178241490100633620) (lf 2007277) (lf 2007277))) (node (node (lf 14026940557) (lf 5772050443) (lf 14026940557) (lf 14026940557)) (node (lf 16577405095) (lf 9150593961442522431532) (lf 16577405095) (lf 16577405095)) (node (lf 122610379350171) (lf 1103489671851704356) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 7674611231267590848538) (lf 3195163) (lf 3195163))) (node (node (lf 101165338640520) (lf 109961364013080) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325167) (lf 981886980059775034) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 5460866824533992112136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1116978477548732444) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 139646433149012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 7231862344203410636812) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 94563637493771) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 15033172054) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 1103509461450686476) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140204243140798) (lf 882806691967041556) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161207443) (lf 136348770959446) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 13422477364) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 909820591472197674) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 8191291202118238208026) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 1143997876692238360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231151792) (lf 1035933474257272896) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805324288167) (lf 738665108095631368) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211601) (lf 936849889374634032) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 83571944112152) (lf 13221568645) (lf 13221568645)) (node (lf 1324083581831888902) (lf 12482723892) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12249124497688531386380) (lf 1035951066443415638) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958517) (lf 828759097855049740) (lf 958517) (lf 958517))) (node (node (lf 385055) (lf 136347495333899) (lf 385055) (lf 385055)) (node (lf 4362477615) (lf 17046683748) (lf 4362477615) (lf 4362477615)) (node (lf 5704933397) (lf 1103503964429336596) (lf 5704933397) (lf 5704933397)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023))) (node (node (lf 702645114753925252) (lf 6346382606463792283672) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855787295844221098) (lf 136347495596084) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862863) (lf 134703463465030) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 104460987121696) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230797) (lf 10469802012) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 1117004871196672076) (lf 14161633475) (lf 14161633475)) (node (lf 16644907238) (lf 999900281473581064) (lf 16644907238) (lf 16644907238)) (node (lf 3473755) (lf 909835988728627270) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 1144000075715018763) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 123157785346106) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 1144037459110953056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1693419988264583272) (lf 8191264172823892541452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 981890281211904064) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 918844286689706028) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 909811795379175450) (lf 8120967253) (lf 8120967253)) (node (lf 3244303) (lf 738675003700281370) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 10201366552) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705567) (lf 109963645730874) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025212113) (lf 1103496271203270726) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244351) (lf 936849888569327652) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 1116978477548339228) (lf 6375596059) (lf 6375596059)) (node (lf 112163609419908) (lf 1035947774485250138) (lf 112163609419908) (lf 112163609419908)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 8560226106682844512324) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 1116978477548601372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035269) (lf 1144026463994560588) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657384043480219696) (lf 7674539165976971395084) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1400971) (lf 15436144742) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 13691027532) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 999873891919446024) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 882786895388737556) (lf 1941693) (lf 1941693))) (node (node (lf 936845489248239752) (lf 123151745449995) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12013854871) (lf 9150620983040286703660) (lf 12013854871) (lf 12013854871)) (node (lf 122610245066907) (lf 134701181157412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 7674638252865355120666) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 109961364144152) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 1116994970223149114) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304034852) (lf 666607513789169672) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342663) (lf 101166210727974) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 123152013983828) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 828753600296828940) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 94564711235595) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 17046683734) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 1103464382010146836) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 1044936278552674324) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 119853479051275) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 126457259802676) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1103489672657010736) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 792723697592205344) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1144019866924793920) (lf 4765294659) (lf 4765294659)) (node (lf 1044962122311188646) (lf 6493992579054663139336) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375445) (lf 7305766433879904206896) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 704564) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323595) (lf 139646433263702) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147495) (lf 891813890684928012) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 918836583665713163) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 94563637559340) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054855) (lf 134700240994326) (lf 6376054855) (lf 6376054855)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 85772108734596) (lf 9150287705672744402968) (lf 85772108734596) (lf 85772108734596)) (node (lf 855786745484361882) (lf 6711590964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621479630) (lf 134705074077790) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375413) (lf 127550731649056) (lf 3375413) (lf 3375413))) (node (node (lf 990878240020267148) (lf 7527046286976412385308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 13422592084) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235375275) (lf 5534689831825006821388) (lf 15235375275) (lf 15235375275)) (node (lf 3211615) (lf 108864000081990) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1188963496369373188) (lf 425995) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1144050653250650212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153058410315284664) (lf 8560289126291302236172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 1144019866924613643) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 918828887621337132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054145634328) (lf 134701985955872) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3424531) (lf 882790193923620890) (lf 3424531) (lf 3424531))) (node (node (lf 18143619751945) (lf 774702702281457688) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575611) (lf 1117002671233892410) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668572) (lf 936859781019861066) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 7674737337554715590692) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 837755299309240348) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504384708614) (lf 1035951073020133472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8523735143) (lf 6272568601973985820684) (lf 8523735143) (lf 8523735143)) (node (lf 3162479) (lf 8560289158177139441734) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p30657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2643679152901f203c3c48787074d45c603984190b72103a8b7c44b097545b68878220a2d70f0c21e5169857a42828b3c44b097945963cb87a3904a1e8a8b1c09f059203ea379c06701ba1bcc41186db00fa001412945518d4e1542863c0dd218e05928b0c11522bf01cc16580faa2bb43d4110515b81ce456607c82e4a2af00f405650c5a18a03728aac0e705d1454e241806707860ff28a8c06707f91bde06e86f70dbe01f237ec6fd01b9453e033817902c94536096815ca297038c07a82e4a2930d0480f51478dbe1ee2366c0670d991de606e86f910021de41bc51458de60372129c25304b1204e41588130c71450e033804100f145061a18378a27f05e408382b70e7d44f6033804300f50dee0f480e301ea1a9c1bd90af873a0ba239fc06721a61f9439f82570026001485750d380ce1b8c38890d2a18b431412e513b8d4e0dea89cc8010ef144de3868718a26b0b3419550b38032037485986c88e931f943a45133825a44c6038820702dd1c6e0fa80950e351e3e40a878ea25f08bc156479f8efa1e7a896c3ab05d11c6e1bc81a10ef61f9438d46e78dce0372895c05b053a44a6117824a8deb1bd406e503981ba12a481c86f285c304541705127a1ea0872892c30f076d448e03380ff015201ec890c6df0dd5447e093816284cf0d0c133511d899214f4286511b8a7a31da88cc201222f0b341cd510d81ea443288ac09704cd44063289100a2270dc41d0511190721db6415876ca21f1c34396510d81c60ba2885c7bd0efa1bc2204c07509320f24204510980be056a377c7490fca1bba883c2cb05d1439604d811505424392882c67722071a3440c882b1051433e07180ef219d440632e8676a1ff20e43e9c82b0fa5206e40e881a8df71bec06e50fd8cae0bbc18146ad8cca150435650fb85de0c0287cc5cb20351c0e38188250db91b4e08986d2a1db195c17790ec8e8b09a406e90b30e891d0e4118742a1ef205439d50f58e5a1b7e40a86dea1e701a40b150f182f20872877c06901ba431c0b450ed8602421c1a4476b906e1daa875c6570602425c33b46e9904a1ba280fc6390d1a407c40850e98db21ab2873d00f0fd9429631c90a50fd9439602d80bea1b3025c035822921b209a439c90e3904a1d12862d0c50e7542fe03590d88e6f07ac0e180dd01561b9e37988230dcd1b4e04d8051017d1b3e3cf80dd0da61bf2363c7370e7e1b1c36786db0f3a42fa3ccc6f701b91b3606e86f30dee1b1c36686db0f3242fe85f807ca1c30efc86fc0dd07fa1bdc86ec8150f31436e39f87e50f3943661148258a1af0f0c2738402a1ab049c86450d380f2000c0b150d180aa41123acc0a905b61ba44128758a19f014c04350cd8142125c07d50cba18e0372864d0c301b91c3640a870ca18f1c34862c8150ded430e37c905f02c5430620d85ba8ebb1b3c3ae50bf800e0ff2385c8230e1542f603c909f81ba427c36d50bb8f2a1ca2855d0ab0e6d42e60f98162a16f208c39b50b580de021a38bc8250e2d1e564118794a167209437a50b18e52087a0dcc09d03711c3e38788010e7942be0b18079215b1c2c855c8230db542a639590a7904a1c0a852c8371021428e367873e84a71cfc06e86cf0df50936126802104a506f604e81bca14308a412b41bd826606f284fc8230de50236037808c9017186c36bc6d71015427603a83c9081940d602b9034906b1aac36cc8350db2209e413868ca13702740de50138cba404a84cc0f70735421e843876a847308dc11c864ea12f20643b0c82b0ec1425616a83a0a12708241cd909181f2159a844c68d0aea4224414508f8cda196436083370cfd42361188038a11708641d1508990561fa23b1c6850d591b563b183a30daa1e02843c8370ebd421618182338d1a08cc3b14b0b89e22c2a3e0c81d0f811f463e888370e39420e33486b0a1031f643f58772a0ff20dc3e8507d8fa220dc40b507b8e4241e640e8762a04b18f4812507786d21a8a83ac2d104f941ce2fc8531088611d2260c6850d52186441a8837100d12de25b80e7098141c60378119010d40de1e89036a0df17242e78c2a8d071afc341506d86c60d72835c0e301ce1582834d0530d01419e25082070ac141961b386a2a0c701d420450618f36417e400870ea0bb102c2dac5b10b6a193a82dc6710abd4166329859f20af1a343f88233903a20b2118c2310466193a82ac075093a1022829c6690abd414603a867b0cd61042098c13109a5413e29a847aa09b1b04341504b8cd61a02824c03502b91f7641187dca08f14d423f504580de109404550438cb219a433f5041893612fa81fc06f0232022a81ec06f0846022a81dc4a90f2a40e641187b4a06f028424e84488af315e42bb86a2a05f02841e5902e8ac7126403a84130792102a2afc56301ee157a815c499205540d6037811b0842022a819c06f0932106c205503180de046c2108088a05f117424b8448a05b126420d8408a057106c25f50298d1a0e84414882b0efd409e29c836b0d4540961b490238a721a8a810c50b0d1a1f4480fc837104d407611a827ca037194433b859910321fbe41587ee85170a2c3468753101a20ba80cc5fd0a6a1a8a80bc1310276078280ac4af096a03ea809c6770d56404640b900f906e20d2806c13b036d402e343853d0992142a804c5ef08a9401e16c85f10515) (ReplayFast.packedGroup 6 0xaf411486eea41f041402484530159483602c815aa41704741725209808201f23a9c5910ea5481e2838560a40b126c2b35173838645ca1eac3d507a6193a901d0ab04b1480616683ab23f9468e24c840a85470a8c8d151ff89c205928d5c2252356450a8fec11d05d147ee24387eaa33701c410280fa900b017c8cd8804875f0ebc35151f980f647de89080aaa3eb17e42f351b18232014c8d851f387360d948f551f1831646428f7c56b0ac147b61608798a3d70bd41ae4383870603ea8f4c2cd041245f28a2c22704d2451412451e78b16179a8f2c5730951478e1df83faa3c300d483151df8dd21caa8eec3cd07e5476e2508410a3b3128420751d78e0a1baa8eac20521d1474e2b991d18102473e87a821ea39b0f248e5c4a120c545ce1429172a3931b7c03d51c785de0d1a8e2c4530155411608d9044a387126483151c1a16e45a28dfc573043d46f620a9062a377126425c446d8e1a42e20edc11703b611b4060414d901a05328dcc78d08960f8a887c56f09c2087c8878164a36f139c0b450b18fd642c28dac595049146ce26c814ea363063485a513782ca44dc0d151af879210428d6c5a1082146ae36d90b704ad46a602a90b4a34f0efc1fe51a5893210428d1c46f01850aae2fd82a8854f0aac34f82a6a34317b43ff519f8f6a12a28cec5f90d45466e019815ca303045c23580c2a2ff0f241f951798bf60ab28b9c047044e1bbe05486ef04d145ae34683cf8f0e0e8a1e6c3cf079a193a8abc05b054a11cc061515183ee1faa8a7c07b215a42e2821c6b92085451639a87468db31b64354513f80a642d2867d0cf02dd1d660818047050e1d62891c41d0df143b63d88828a1d304b40b7433182f242e2194c3290c8e0cc286dd0db07f943660be90b8a093008c824475981261d62373c0930dcd094e0358252a18b01ac86250d78d0a43a239bc1010e6d417603a905ca0d3122c8b946c780da1b1a39dc06b0e75099e04b8266a0a3042c2545013813245aa2a8c4950aa1402624690d6906f024c89148338d0a404a418c65920a120be32c906882c707b40b1482d80ea4602415c07522fd20960f6914e904707b489f481d890a454240ac09322ad204615e90d8901b1a24876480580be092a03ec06700f901fe033807e80f7019c03d408180ce0202289c6870a25143e343850e8a171a1c285459b8ca6166a2cec6530b39095e0358256815b024c0564269812e09a20d1c09503450ffe03683fe87fb01b41fe40a9812602a221cc09908710fee03683fa880701b4201440180da100212dc06b04b50966035825884bb01ac12e416980d205a20b2c06902c9059e0348166886f026421b443b813210ea055c0930155200e2539008860b195c18243038cae0c0a183c657060d136e32a84da8603195c180426d812e09b221ec099087919de32886768d531a1435443478d120d1a288c6870a211436343850c869b1a241a6434b8d120d2a1a4c68906911aae34286aa84d7025c135459f8ca6167a2cbc6530b2d16663298598900301c48bc412b903a04aa3f8c81d0fe11ffe41588108f5720ac3d5474f90561d3a38fc82b0e3d1b2e40a86ca8f9720543e54735902a1cd2382c8150e091fae41191448f43208c3ff478990461e823c3c7890f0d1dd63c487748ed31e243b447578f121d5a393c7890e4d1f663f587d88f871fac3e147b18fd61ec2392c7eb0e491fee40687fa8f5f20343d747f3901a1fca31cc8370c711fde41b87f68efb1df440247e78efa1f9a3e7c77d0f9d1ef63be87bc8f271df43c947e58fca200a3fec7e50ff91f8e40087e28f9b20043e6472f90021cba364c8250d911e36412878c8d1b20cc346482990621a32408c8290d191bfe417868c8da320b43464639902218e2095c6ff0255006636880188d971b2c00c46c98d92006203cc10700ce01e28b4c06b22d142e60938069217106860f581a0a333044c02890b4a2e312648b850fb8cae43ea88ec68722391ab634286aca0eb027c83a46838cb21a0a825c6592095413632c904ca32f018c81e502d80ea40b2815c11b2055112605084488187026c061426380e6098a13ec09f04f9407604f901c8cf7196433d440b80ea102a044c06f0111023e037808e8183026c06040bf813602fa062c09b018905be038816e811701bc045467d8cb219f2340c6590d0119fe32c867ea01b027480641b7813a06da0dac09d036906ee04e81ba881b01d4206440f80ea103a82ac3d120a940fe02a903ea1a3046c86851958d761a8a893c185043d01e689380788343025409281c103411d4e2c7803883bf20343a941dd83be1a840ee5193857204341cf82daa0331b0c1b39018a28317f423a511f83ea01ac88f50a180b20552208c07508211dee3f2877a87730b0c03581f522820ee4850473b858607d41a190a106fa0ee639d88150eed0ece1dc869507651e9e3be87a6a3230154838517980a645e238ac8230e29463e0498103050e011c0544163824605cc0b1408780e6046404382cb23154636157811505d1462e19a82e8a31300d41fa5187806e0fd28c2c22d049d460e07180e70ad140c602b90308df301bc02a808a81bb1be406e5181883a022a8bfc11d093203ea8bec11d22f7126c07d46e78dce02b28bcc187010d1c1e4008706a187019c06e8067218545de1cf821ca2eb1e5436d517380ce)) (q (ReplayFast.packedGroup 6 0x16b62ff85aca7271da418353918cee425c181538f82120adc3f590c70db6000c03d538d860e167e3b2859ea717089412b50bf857a42fa9c4c2d911054046880865d0c06404435453878cd219ea9c2c17b03da08829c1c1af05ea0d629c0c62b0605475e3cd90dd20be1e6400681648e6f025439b45c385861cfa2dfc5c30c8616fa780c1c723ad38be9c08f01038a38ba9c0c1c70382386a9bfc4430bc14df616190caa6f717f405e847ea6f30f0c21b52d983e64b629bbc7610601475e05591d7029d1b5636a90fca643005c0029232a46f0f8c3c686dca44748dc05550018cda0cdc9904fff877e488a767d2c51d3b1d941804897912e13cc4484dab82e636aa744ce9d02f205fc7444e9d9d3a05d47674fa584b21c3c0b44fa19ffe3e8c7d085a31f493ffe9bb8fff0b4a40029bbc5a70b5640129bacfdb0b563fb29b9c5ff0d514dc63c38840a5230dac948536f81e20384174536d8a661a8a981c69b26054dae370879b07f6001c03d53698d8e09629b3c2f526cb0d8c1ac53638a66079a9b0c22526bf0b1412c535d87fa036c12c535b80a2044c04453598906113421b83e10f1e1e929abc58b0bd14d562dc92e8a6a7162c2dd5351859e0a64172534f88ca4d361e58448a69719c435853498576040c3cc53478a3e426a9a2c0bf0186408e1b29022a68707cc0938168a68301a40fd86faa67f0f64327533d81c2037c1e5806100714cee2909036a67301841fa533783f205a299ac11301154a4e2598580943b0dac0f1922513eb04bc84d498786c24a4a4aec98713ea25740a38a1c93eb050c0a489a8930f261c4fa814516a94cce0398263005e03ea998c8190fde165a997c7d103954cb61b086a2a65719bc35750658d8641928d2c42d234a10c2994c66d0bb219ea182c63506093d5e338838b1ead4c9e3d887f4a64b1bfc3d7845a900743b4401532386d617f405e82aca313007c8c451e78142027c8f3530b8cae4c2a990c6c10cf94c7e36890790601480e901807ca63b0db4358501f8b12194c80f50b3878642ca98dc4b10b094c6680786aaa62b028404d8031003a17e498a53178a7211ea748ce9d1d22070c6f6531588fa11ec25883f2a627026c04f92ff054d4c462cc87658fe61d92987c36925e94c3674d81c31bc949ee93d868ca61708cc87d530990321d8487d5307807a01ea7abc6bd0d653be610b8f569d1f026c04e8ef91d1e071c70853058dfe1b5c30c5303849e0aba405c80b0dfd4c0637f87f30b2d48d62459234a5ff0074017824e8c3b1bfc36b861c922317bc2f68910a5fb1a243ff52fb8bde20a297cc2ef21094bde01e807b2242205297ac09b013a14dc0f14e1f838e070470f52f381d6037c17252f1859e08d413152efa27a4bb685690f2a5d70b2c974423b847608f432752e9845a098a973d27706d60302972c56725c7038c25e52e189160f0c201916508794b7e08e84bca5bb123c1e185ab08054b6e2d58400a5b3049c86352d7858607f43cc52d582fa059a969c56d0a9d4b4608a829701854b3e100835303694b3633186aaa5970b2417252c9893212ea963c2c9052608bc13e52c58bda4a22961c4c70a194b0695880fb013a0d7295fc44f089a37c295ec2d920514aee30d86d7103d488691083faa57305f46ef50ffa1fe143295bc5e90bf21122918c4852462100295ac03d089e02aa959c509086d46ce02691b2a563027c16880faa55f17e42f152ad89b213fa381c4d90e0601ea955c123024e3782381c703029d4aa609c909aa18f01a486352a7850608a488a52a580c6093a951c06300714a862c686730c9d4a7e15a8227050209a294ec4930b460ff294dc0f901ce098c010808aa4fb127493e50cb83da432c0b3529986a641d294bc36d04ca0d5a175c11501850b8e17580e505c54a5683c8780a5270dfc17a8356a52314e405e81e6a51f29a4946c5cf14c94a2e1dd91e90b094a262c485988fdb16bc3fb87ec82bf1b04351415982be007c0ac52878bda209a942c68d0eea0d2a941c2771c254a0632a86fea4ff045c25e433b8d820cec33f527d87a2102a93dc72703990fde32b86fe87db0fb401183f6a4f31bfc36b861ea4ef045c06143ef87960fba93ac7c3105149ce1ef84588a27150c289527186e20d2a937c093012e496a936c5ef248d1dbe3b7907921f949ae13b906ca4ab14c492a52698a7e143a933c63706994996168839aa4c71e343db5261894e17bc22b525f8c4e165a92ec3630d45496e16c828ca4b305240e65257894a15ea92ac4430a49494e3b5871ca4a309dc2f1524f8fb21442926c82705de1dac1a6524b84ee0d5a3ebc7af0fad4926177834ca48f026404984a708ad491604a80932487085c0e55241898e144291fc06b0f3a43748518799001e096291ec099091e1faa125c01f0495477e298852a843b08748ef80a8a4770174060523980be093a91bc6e90f2d48d61e1923387fa48c68ba807ca45f01a4273900920c205a2916c1c7015148ae0219229821201f2913c58b0bc11de615c839f0ef1489629b81e6a447010c1fe9221a2ea01ea736ce790b5639b290fc52f0a6a06dc00f80c0a43b0144060521b813a155c2aa80fb004e06da90cc1ff026606d290bc5fd08f9160e28f900c8afb160c349857ca42b02a48ef821ea427046481ec057207901e61cf81ef00f148460fc90f28ddf) (ReplayFast.packedGroup 6 0x1a149f853818ffe1b4440c9079270219daa0dc217039d50663e184daa82f16242e485ed260149d693a84daa6e7198c9b95415871e0cb2a09d079060d25860a4814712c14efe27c93bea81f13c45ec540d8a86315aa05c023049d502631d86a282bf19640af4b9f86e22e7aa01c5c50b7a174c8315401896215ea9ffc5d30b794ff61f5847e99af206c8804ccf99ae333c3538cdca7f3194432a8b56a59b17fc96653f5847e0c1a9f8c7ff10324402865c069219520361b8880ca7a313ac5d353cf883217142eb53c7825e05729e1c4f709d62fba9dfc4eb1331269627889a4a73f18dc181524d8d12493293dc655029249ea9ccc4f709d62d8a9cbc4f716813b3e2e48ece943b14dc50e538780c60fd290ac1012429443e0f8910ea3a7042c8e94151809a05423f6c5c90fd91b3e24886cea663172c998537b821a4e7a981c697260516b633185aca6d7042c9b5535987824d629a4c09326914b5e03592d6a24f041c89352e589364b92969c48725a548c60859230a45f07ec917521b8406486a834c10b20d10ec62fd93c2808f011c1d8534780d64e6296dc49325b5471608291c4a5930474964521f8a6e487a916c0452459144e264851284cf0afc1335335891e10f2809c48b202515460fe8550a01301b480448338ca220ca417c683105d4c5603193d0a5cf120c9e752c584064f1a937c2032759491e0229396a1db14e49bd50838a6a4c5280ec5c9258934de08b92e68547045c151416380d2058a416c1191059205607f881499ef1af49f84cf384064d1a658c5b3277d1ece35c93868f5b014499a45838406160a0edc05903b51d3635c90828d6b0b3c80e450f8b564da222bc6330a210a3604a80972491031643f93f50bd6026404980970bf61ad434380c5117624fc48e824507be0a3c3d98458818b21fc14686b519e61a2434285fb0a1e4fd4225869f0d22026404980970a421d3469b8cb108ae03143d6811506a60eda3d9c7570f651d369fa85eb035e33dc3d6924728011ad643f86570bd643b422bc5eb0d221a7443f93f501260264923940108ae12942c2450fa7ea195c2f5809901261ad42fd850f0d1a1bfc3ab87af24de1164a0494028a1f17ac9fa86b50a1e17ec3a694010132024c342868727fe11649fc895107be24aa9fcc55527fa4fe29ffc7b30f5e1d5ca05926f27fd1d3692387b30e4e1d5c922926f10c1143e2fd86b527ea195c2f580990126143c93794030e9a1bfc3d7845928130f7c45b474d8bd61a1c3448cf3117606bca04450f8a764fd432b85eb012a0264049874d0eaa1d5c0ef907f0f621a34a07850f248e1164342940119e633dc49f93fd87be247267bc555035e23b2679c0950132025c67b85dd19e51ad629d93f50cae17ac04a80990bf6504c3a6875503be41fc3d8850f248e23d4a00855511fe1a1437f428d90fe1ad414647ad8f661ebc3ab940c851b4fd434e86910bd60264049828d0f5a495c22b47ad8bf61a442f587ad0f661ebc40d87572826502c93793fd0d5d504e049809711665046a0288fa851b17ec9fa86910bd6024c04b9401248e1eb43d987af10361d5ca05828d0d5d501e342868712850a369fe828d051e0b6412288fa8d6b21fc9fa85eb280e500492387b30f5e1d5c35a540b8cae1bfc342940aa81b17eca06540f8cae1a2437f540d8cae17ac37f868928111ad632b86910bd61bfc34286890bf65024a0583850d69502e0498097118650144a854098126025c47494051161501e34e86910afd5016122828ea80717ec45f5401a7ea17ac04c8093012e17ec45e8945048a0a3c3aa87b108b20f7c48f53ff8aaa22ea9fec65b0cde19a445088c10b9a19da9fdc81b0ced4fe69fc8944a7eb4fd42fc890ea7f3155449f53f5a7f217ec9fa53f98bd6025c0498245051e4fde3a890790eae195c18086310d194fd62fc88b4a7e70bd419553f187164d2a0a8c4d902a14fbe019801f049d4fb62f68596a56f4adc2f153eb82f2170a9f4c64d065d4f9e856807aa7cb0efc1ff53e3822e03129b4d32126d14f8635d86b2a7bf017c0ae53dd82320ba29edc5c90b9e302a602cc070b9a301241bc03d106d4d1e09d9346a7b301442129334a7af08941618256a43b044c90e53d580a604b40c38156a7a7277c4f283df13c14f4614991288dcf041424486e6a79f0f042268436a79b046c2128088a79704ec291909aa793013c2ca83e2a78f127c2908564a78b17e42c784410bc1271e4e389d7048a272218fc0a100e20c9c18f82390c9e0f6401c53c384ee0aa23f6c589258a17fc3f653c186d21af41da53bf8c8618f43248239277b0b2c13153bb80ba02fa931c4530092041424283bf24c6478c3cb90dd0f1a1ee41f084f90951498e2298049020a13bc27983e124c612a29dcc4ef09e613d462046cf812a01b426f81f70d9e478a9dbc057084602229dac08f011a039c0119062a76717cc2cb53318cbe16249988676902716242e5867710321fbc409868b0b2d4d7e2d5935ea76314e40f3539f838e4e7a9d7c73904b14eb629081b6a75707b408690c6843b071c080821ca753418420153a789a6193a9d2c6db216e09729d1c45d09754e860fd84e702c94e7e14380a8a73b0b641d3539b8bda1a329cbc1c7272d4e6604b82290d914e5e08080aaa72b1c1438c4f01808a040478043b1850e02b21d7c3b1075d))) (q (q (ReplayFast.packedGroup 6 0x48b2a66c5332a052e6e3428b9aa6fb19b435f94cca39305dc8e4437b858e0dea409c6531025475e035937ca19301a4864477983de1de223cc06923ad11de23c869d08ed552e26c83e4a1b716ac86d935ea6d707b4a4052218e7a1b8403d800504b120960bc936b20be209400a8003244151b6329946caa930b7c16e80fa8a1b13240ce850caa8f052487e507ba0f643f2a4ec36129394a5694a951caa8b015c04651f38c8a191c09e402586ca027404f80e901d647cc01255438226030aaa0c7170db954fe1b49224aa7b08241cd4e898ce617026ddd2650402078a6d5c039035652826d1ce891b7636ac6d1553b85de54b25cdc6870d122e6aa9cc265238d54de04e809f06b954d634a81e6aa67054c032542da85a09f2a98c565258a54be1048358aa5b0dc41a4552ba40a14a2a81c1ad2a0554a616485e2aa4f07fc0b751c580924712a92c2012135092e019824a9eb715b47ad5481824605921ebc3d7089131a6a408c530a8231a29fcc65727f11c6e15f871aaa470b4c131552183a2066238dc3430e35547e250840aa5b3139c96c551d86e20e8aa8dc1a90a4d546633982f70c9d545e19781370c9d544e07280e307350bde17b951281df01cc07880eea30301748c05515840e065aa89c2f900714e3e035938ea3a706148e9511186e21d8c888834aaa2302f498b524d8c9a0caa4dcc657249926c61b883468ea31d444dc85431361531e9df94c6937726ec29e89b6aa1f01840ad550d840e0ca2a85c5372855542617c832aa42f14e490b55078a661492984d309220154161b892cc81df01c4077839b0651287607d80b11439540e268852694af0dc452b438384ee261a1c0c381070541962fd853720c92e9e1b580b105be0ab24c8c99109de2e9a4d1c4ef134500ae00d802b00de01d41fa842893432f8c4d084ef17dd54065ed84ed17cd167e2cf8300a9ff0a1c41b4b1f963e09145b854fd82ea46aaa7dc245148d52cea598826a9f34dc435554f78f461edaa7ac66b0d7e43fe2e9867a8d5319942a184c921fe1aa2a79c6bf263553c641c86aaa9df0f7c5e744ad896612b407d54ed87b610b238dc1250e354c7e329931e9d3b3a742cc54eb866a0ed2a74c4f5137d539e0d79450a9cb1d3c3bf510ba21612a2a71c4fb09da26c298cd4b30ebd4c4698887b2900f4c6440354e18cca13242a190ff0ec5537e05c93b0a9bb1fc480e54db8ba61eca52ac24514a953660cd81e0a9af060418354d5828e4e4aa69c7ff29a31dfc9ce54cf8cda0ce42e38680935f1bd43d192e68ea314fc2a089ae851f09143a8828ea99b0ce433f480f901e187aa5ed4bd25794a5694a8302a997127c2b0531f848a4c7a988c3010b8e4c42a64c3d5082148360f0920d03c5531e5ec84f3132d26765f484ef1339531636b8782a987171c3d954c18a765152a5fc66f0d6152f61b6874ca9770b6454054b985b22a12a5bd0a70f2d52d616c880a8c3b0b6430e54b3a0fe1432a58c54126e552be1878356a94b529429554ad85b2186aa55c033006e134aa07c6450a552db65ab939916d94f0e0738566a72f207c3fd85ae983313b460c4b3b96764e5c59a4025813a0094a504c0198024f0ca078be2a8af0bec1ab42fd98024f0c17e89ab277230d2600cbdd28ae3002a54c16f0651529e24f9454a94b127c2b354a386ca0782a50c35906b6027c17d549f813a027c1ad42fd89fa13c44cc42fb85f60bf401c50858cae4212a4ec3850769526e34886b0a933053c854821ea1ab01a486a54978bfe1302a39c37f05ea51ca95dd2bb22014fd609f93f4a82717fc2e686188ea3504c3a8549585ea0e441ac549385ea0e441ab54918ffe523e3bf83a6a91b091482c54558d7251529bbd01b103218d49bb4e9d8c563a72a45c059017d52263ec94878be620a2390c6570e421c9c83c868d290b18c418154398a7e50e2526c24514990c1683c8304a907091452954818a8614fc62c547f848a292aa3ec64b06ad0fc603083f0a8f741542df547985ea0e341ab54778cb20bd4a3ac66d0c9d51ce9f98333066a05baa38c6570ffd51be1228aaca8db17d43ff546b848a2902a34c6550ffd519e3f2879ca8c71da4a31546585da4a5a62ac54318a9518e3158300a8c313b462d545f87be49d24c5c145131550a631d863d0b751fde3fb8816a1f3162432f90f8a12b0db484a4c3fa85230fa3b2c765060d51762788b4ea8b719cc197545989d62fc2a2bc4ed17d1515633486aea64f1164993859c8b97197c2e5533f87ae4cfa9c9d3930d19514e27684f718a951461b082f506fe0d62a27c05b018151362788a16a897085c8b5524389da2d7260ec4eb18390e963938787042e0d8c836835703360db492183a501460b5415645cb8b9619daa24c7670ed21f0c346862f09b5511e1c886710d654e7e9cf84daa88b0bd495043cf879e21028f5c1b723d528962768a24a8870bd41c78356a88319743318c7ca87f415c2cc543d8cd61712a1dc6650a86435a83ed07d0a2150e62a08c4ea86f0d9c0af543585a250ce100839aa863046c045524983364922a17c0350046056aa16c033213550ae32c86bf0d4550a62788c30a84f1aec9955087a10e471aa12c68925f3195c97c542389b61f0c3fa5097a1fa425c8804cd78cde171241dc5cd26e6335c41d5421865a507e0ff8133036d50762e7861aa7e3) (ReplayFast.packedGroup 6 0x58c61df929cac5f07b42728166ac5b048c864562b9b2a35ec2d58d30ac53139417f52f781fe4bdab13c05902b957ce02e95f2ac4b1edc3d18438abe70f2caf951878042461ab11c2c50de5588632c833d1999587e4b2896f02922552b0ec2ff2c371964b0d8aab09da2b3ab0dc65909d613c45585619955a2b542768ab8ac2f585c2d285a71af9585e69985a31a5958562768beaac274bc497582aeab47431c23c906d802a0fea4fcd06d04020d5a4c5c2030a2e06e24b0c961131627e2a35c59517bd24c652c946b150d24862f987fe923311b4375489580ae022a28ac119011d118e23185152b45223e44784ed09ee24c2447c91909e2248233ec67d111e13b444a561182924212a9bc21110521c940e451e78bd6479a989c4d328ed4c361b09536a04f17f481352bda102144294ac0a1013e4d5a77bc6470c9616ea74dc5f1257922a617792948cfb19f44544e8d85d24c4a713d30d1d19212e7138ef7038a3a6a33ec66d0b8e212cb08867c90970ce4425889509de223ab08c0a1013e42ce34885e49d2b122c8594e2f813e027417a906c929738bc74a49379bca16546f84929926e252c2758928ac1f070c10f560da1ba0ff2b05c09f013a0d8c1ad56098cde4d4aa50c363052e0b341ae820101f509ce1b194a104e6515aa50c03903665282b03c27706c60ec41578115018153e61b894f92a39578632885cd101550762f6941c969b2d5c1ef8b4cabbf16842eb4a4d821604246a449bba2be16f212dc22504b50bfe17f8a5e89af293456542ff954e196417f84f715790bfe34c868f156e161455c95df027e26ec0cc8191062a2a9c26b84d92bc218f431d8659157a2a3c17f95ef0b8a2aeaa37c63506012d76a378a469377577c0b895e10d321a3c55384d92c0e2d746b08d71031640d467785851b164dac0f685730e1a1cb44dd91be96bb5784aef8aa709b2581c0b886990d1e582421184251aaa35bc2c2818b0ae6339c9b581ed16ba1c340a4872d237d582632c85daac0f1a6434786591a1e341421190350b0a3002b02c7950f8d580e2f68e9cac0345d4ab455d3a206172a409c5f52ba50bfe2c4865f0cee204c40c82ff0fde166a852d0a50b2d57fe11295fd856e0962afdc6db00f557e68ba807eabef15ac25e55f58f2a1e2aaf9c46507e957c6235923aabdf104c20c8d70a4470414ab4844f244557b62f695eb8b124c02af4c10b2279579e51a8149188127de50f814713ed57962e48c4aabc717cc99255e18cb22af42e78ab8936713ec4d955df8cb225c455384fb1579577608a81e6abb71364553555f8d321a3c25a8584937f0134aaf49bb96ba052461747518ea226ec4df55d98bf6162c2f155d7825e49baaead31d0741574e1228e9ca9b7536c4d355d18c9e0c6c2e254db933a538ca6d89bcab9f09cc83655cd8d0e1b42ae5c49f244d54be101952eab9319bc2de55c780ce042415a80dc8eb30e7c15c8758805300dc017802900420d94a2b55c5845a48e2a4cc12303da5262ae0c52f0a6e06daaa1c0512a8556d602d92769dfb570477e95b4ab8717242ff8663098157060e395b4ab7f0b0c12e524d8c8a4932287c4930a1d56f6272936aa46f010c1e08451246e56ee07f807c9dff07bc08786fc9d8b12642074e2d8b4e16ac7624e199c3207140e08e2c9c3338640e38efe9d2b3a546f94ea1a3863a7e011808a9d273a4c0e18e9e9d2b3a840e18e94ab6f124cadb55b99be2379c6f98493044a56de1df90daab6b38ac0e08e149dfb071477e55b3ab662b542e48ad8a9072b54a418a68ab67173c2e68ad2ab6306140bd8da89b4f06140bd8da6ab5f098c18b8238ab5b00f405455ab824e0592ad4c1270345569e1b481e2847708ec13e55a5893e14849a655a3893e4d32ad0c507036d567e11d9074ab3b104c204559b8786122c1fe4afb8be217b457d559981c603dc25d5597812e02547095347857a4d1a8b6c1ed22da43caacac7930de1564e02a824eab230dac2fd950aab1f1afc2c251bf821e46faac6c119220d549e0999526ab17014c0ad5589893a0f4420855878836022aac2d23f07fa560e008801704a54ebe24a8606a68f4d1c9d753778886477a74ed3770c4e3a729bbd3770ced0946031918704a1560624f84488fbf152c0d187170fbd057e2fc815eaaff0e241d9557d86da0954195483d8ff620f2abdc4470a49439e96690e7203955e619a83b2a7e319449f8527f88c249faabbc6bf0cf555d62848f0aaae716ac2d28fdca04717e4811557183a206da37bc0670ded550601f81250382041c0d1954100f552060fd84e1290155be24891e2aadb121427291e2a2f7046c037820922f555ae04f82cf01f555a624583c307f5559e09281eb034547e622891f8847b09f411e85e0aacb15bc0f89126aac704cc9374703807e1c0aab0c1f302c946de0fd91b6aabf0efcaaec4d907c10dbe1b783a0aab7041c0b1803f27cd55662c59250900717bc4015371a6e25472aabc36506b15556249822521b5554e0ce911c86930bbc1a45551a1ea01eaaa7d0572765553603980710c96190c1974e8980ea01cc03886731d12192c199524b86c6492aa81d25104ee51f2928c5fb24a1500629a94008fdb198c3f6537b808a4dea9b5c17326d5527635e949ca42f02f490b54f38a6a53ca1d8c3630761011e0818046a5931064964522d8202)) (q (ReplayFast.packedGroup 6 0x2546f081ff2c7d588e1629622abf3162c2de46cf819a434c6fc84911be61b3c9f5c6db22f7593c04050d3810e379c0f482070412377c3bd8dee81b7036c0438de70b4e0972367d0b701b6021c6f386cf0b420972367c0cd010e379c0f486cf1bde0d7c6fc82071bbe1dee9f58de28d9f08246fc835f891a56246fa4317821a378a130c2050402378c3bd8dde810f592c1af8ddf1bc6021c0bd86ce810f09846f9840b010d09866fd8dfd01ee0984b2d40878d9e378c6fe8ddf062e021c6f5810d21a6160a18bc0e300420c5a367cdfd1bbe038c07a95f91be645ec2d08263004200dc367808aabf303dc07a826125ab16e4131435f9bbe07a46cb964f1bc6041c1af92d526ab417c37080808817377c1bdc17b1bc50c5e18b90b486bf365c07a964f09c213946fc8df304060dec6f08de31bf6041c9aa95f8862f03dc653819306160c5c1af826107aa102c6fe8dfb2cb7021c94d435f832605c46ef8de31be61394b1787130f3e0d7c6fc84910ade596c2be8ab686bf37cc18b830b061e0d7c97885a10b1637f48bd85ba86bf080c6f08def1bd20d7c1a18a72a76f1c4c3cf8400a2f7124c071903d1be2378c07a93b71bee1094047917b1bde434c0868ded1bd60cd48fe53b789260efc08790d307fa37bc3cd82010412417c95591b71bf11b3e6f1903d081610946f88df31bee58bc830956c86f7081c1048ddf06f6378a107cde302f6377c6f696632c9e365c6f1817b1bbe07fc6f0809503ba05c407190b500aa379402b81e9058608943678dfb126e4edc129820f13ad4edeb278d9702e2038c85a8de302f6377c0ff8de105861b3c6fd802301ee16842d384111be5153e26f956f0a9e1f8e3f1879a8d9f06146cb8171276e37c4047841d084a37cc6fb810f0d9d593e0c28de2a5df139c20050d383d20b1c24990cb09ce37e41018de12556025486450cb88f2432c04b90c3802237a420185a125e10dee1bd8dfc8ef70cc46f0437ba536365c08390c31bc2080c6f78df9020e07a4869877b06f54b1e14982e4a1874b1c6cb92ef1be6124c86152ef824e4b1c6cb90c30912123c6fb8df507a207a407b8d9725de37c42099062a187049c04a81e921854b1e6cb80cb05820b1c15d8de91bde37ac10282011bc6377c6f08179258e57e66f28041229d4b1e1c792c6a56f168cafc8400a317147495b5185846e160eb248dee864f08d4b258086846f0b1c6fe408782320b2c1318237216a021c0c942379bbe0b2c6f682371bee593c6fd423780ae37c42d08de3023205ec11b808f083637cc272962f20c24f9211bc119231500a665884850596042c0149651007601048c28de4805301b465386db0dbe1e541fe85a125e2098c6f48033046e0c84193864f1bde0afc0f481fd03ea37e46f0851f0b0600a484d53a9878210e28bdc2d30236378c0f69679206a022c8bd8df1004237e41df826309ce16849d48166ad13106c74f9032ad0f183c6fb529b8c2237aa7d2c1f900d2003c3cc90ef21ee4a6a007c00d001e3e929a1c2b30596379c11482590e1e4d0ab42c1ed2d095a0eb418ddead0b377c0f79683864237bab40c60f1bf542ae855807cacff04746fb967f1bc604646cb817903da025c03380fd22861b6c3f582c11bf959fe24184852cfb37d4ac48df2acf70c446f6529b80260962205c41d0b724a6c2055679803a028406f867d1bea37ec04584251bee10743dd8df2acef01bc08c80faaceb37a414982e2ace70cfc0df81b4ace307bc15c87ea857f025c15f8798ab7f56fc653965f1bee59c46f7831d064a59ccb378df2ace70f5481655bf83320c546f38d9702e203342408ca703320c6418683111bde59c46fb84851be60204a6486db0b4256fab38c171019a120465396391b2e066418a8319061a379cb378df329920f542d091c3082637c489e86db2b7f42dcadf566f892637f2b36c3d1205959ae6f69663862a379a951c3cd254542beb268dec8f771eecb2b8dea8f77043c1e1848324264afc3dd81ef03da37bc6ef91e51bfa1ee486e83fd0b560c846f347bbacc605c490992bf0232043c0368483013215cc8f287b50f761fac39782b3215e0882b31d6631bf2484c95f8df10232043c24190b5003e47943dc90dd2ada44c46ef5663a4264afc08784830ae212a43dc90dd2cc559a626f8df8accf481c9735665857637f2b31c4df2ad159861d58decacbf12246fe4261806e0984208565d9bd237946f582a70502293ab2dd1e3206a37c2b2cc425011d595e3098dfcacab184c6fb56538c2e37aab28c10b00f9593e3078dfcac9b0c546ef564b862a37b2b24c30f1bd9591e82a8df2ac8b0f0c1e08df31be2590e20b8894abf7097486290b7000257eab20c6111bf5588e2d29623240700040079202ac7f377c95c873eac7b0d949d8563b811e58e60c58decac6f19f430786111bee37ac166882aa0eb16ac1df849308050d3e1a7836b20e958d61509180a1e30dac05881e69e8715c47a14efd8bea17cc5814e919dfa3a42769cab306e229c25cfcb9f17913b465da837117153a16768856d1da527e60be8183030a3a124f0c10721e127761b189f8935b0e7c64b498192c226b24bfc47f00ca14e40ac495792ae25fc4f0814713b925fe0a1814515bd255e4c08957029225faa8dc5332a353b0eb1a8ec308a237dab1ac453089a37d2b19c17902cd) (q (ReplayFast.packedGroup 6 0x12943078dfb0afa137c2a78605125e2402014cdf11be60efc242806d01421be4043849f1bfa378c014806f023259dc8af9163059a379c6f48def0b5607bcb0682be8053028424f8dfd1bc637cc6f884a5010e329c6cb842b005216842d58de725d60b2c8af8cb11bca019497882631bd200cc01b967f23160c7c6ef4029877e121403686f91ffe0ff40b881790f3e37b46ef80292a4e379c1888de1058a37bc04a8efea0331be42528df51d86120c25450139bce08946f9935f0e821e7c96d966902e209846fb95b90c26183c6f592131bf5023e212811d1bfa022c01192131be243446f2808f1bce0894adb91c31be5023e08e8425011e563474fc3351bd938b60838ca9830a01ea54bca9703e2378a54bc6f9092601b416080970fd61b6c54b8ca90b56379c97592091bc932a604b82c109261be43664a978df2168436649018df201b49098de31be207c487045b785960b9413f8cb1090a0fe4653849f0fce37d48a987970f3a438c3d187e5120216dc54b8de90582404c834860704d60cfc1bb819f1bde378467995d0952f0b2c13f849f1bea454c3cb90e312020a64ae54901a5e2098c6f48223105b0b0413447e78b421f3c6f382cb05d2175c19b8dec8f9f16ac6fe46cfa5e2379a130c1e904c21b3c6f58dfb0c2237f2367c49b0236021c6fd867d1be6457c6f38e2d0b7e2a5a130c11b093607a46f98de3010e43446f282611bd6484cb3c8df122be0efc6f395551bf9098681a811b03d237cc6f883bf1bda59946f1810d0d9e377c0f684e52cde083e23c83fa83d3472c01181e91bf64114011882d1bd659946f1810d07a237d404c83c91be20f4c01a8ca71bee11dc76184830ae612a448087b70f6a1e8c3f5967125ce07ac6f785071bc24764a22952483d3472c1e88df5079237c41de81e91bee3b0c2418df70df2378c2b984a90f721e3c9e48de5207e594a0f4d1cb02363a7a06ec08705660aecb3b8dea81b7428c85f408781b637dc04384871bf208246f782071bbe378c10192ab0df215cc0bd916922d9021e06d8df70df2021c6f381e9195209846f1901901ba37bc10282010412377c9558df90ae205ec27090c702ca0b1438987bd0f9e1f9c254850309fe4b4c2f794690cba53c206ec0db1bee1be413090191bc6021c6f3806b03d20b0c06e872f223e377c1038df90ae245a41078220a2d3038c07a839d073e0ba46f5420f840e083c6fc511f810e379c03580db1bee1be480c81e905861e6487b8259002605ec864501981b637dc37c80871bce02540698de103fe08041018ddf1bde37e42708fa48df3043c6f142618b421be46f980db1bee09846cb8de32032105c6f885730df237ccac480db1bee37d476183c121a7589425450198df237cc07b840e84c340640438de7058637bcab0935504c14066b2790d30002596a37cc0db1bee121437c8ddf03fe378404a81e9010e379c0358de3021e08146f782c30f3243741038df909be4b6c6fe46f99bc6139406d8df7090a021c6f3806b03d232a4087857302f61024389870d0f3e1ef43e783fb08024b6c2548503002217bc3cc82b72bc10d7e3cd905f0811036e1af8d971bc6447c38980db1bbe10246f9841b0df110260bd962e81b7036c6f5835f1b2e37b48b484091bf6021c6f380e3040a47c40c58def1bca42d416182250046406412c51698e82447e3cf86f9081237ec1af8d97010e379c20d84211be637c42d393e509be13948eb8df881b710246fd835f1b2e378c0438de703d20adc08686f9083610846f98df10b4e0efcac280db09221d046fc879f040e0ffc819c4e51bbd40662d085a7206637ca37cc35f1b2e038c37c84091bf640d449b8a9488130d7c6cb8de3010e379c65390191bd60adc0868408a033109407b80e301ea0b948fe84bf20325662204c35f1b2e109407184090b8705c40474409a23e37e4b4585c3012a00346f081ff0402377c8b48408a23f447c8ebc2071bbd447e1018de1041237bc0438de7223e45a63878def010e379c1af8d9721a24f5c6f245c386be365c21280871bce01ac0f480dd20be45a46ef85c31bf208241018def223e37828b4c0e32c751b3e0c5808e8b87378c0438de708124aac1008def09c2475a204c1e923fd0d7e0438de700d607a43678dfb06be37bc1028201041255846f18ddf1bc24aac6fc8107012a170c8b48df32d1637b490084091bd637c415b8043217945a61af8def0402378404a8de3020e08246fc82051bbe4aacab080871bce07a407a849109ce4e849c792d920be37ac15e86e11bd2450cb318de48b87107c20c8df11be6010c9f393a086bf021c6f381e901ea0b0c2e18ddf03fe081c6f08df91bc60254083964f06be37ac910968d0e5245a2b46c0871bce01ac0f487eb2d1712546fe5221873a47f21afd64f0b86377c6f18107040e37e40f4839f06be45a62b7822086bf593c2e18ddf1bc6041c0ff8de1012a081c6fc80871bce0b0c03581e90e521cbc3f59221092216841af8df28b87593c0438de703d2170c88f81671bc2080c2708df88b871c4485180871bce07a407a85c327ae45a40848de51bd237acb31c29324151b3e3679623820e378aab0c2052571434e0438de721a637e404086db0dbe1c2c96b8def040a08046ef8de109c24aacab046cf810e379c36781e92c4637f2b2dd64f010e379c03581e9217a) (ReplayFast.packedGroup 6 0x4648638ddf0b86083c27284e11be607a46fc420f811e37dc6f1857309121be48638ddf03da2fa42be81e91be61eec1df820f1bea127c06e408f84c2023c6f5426184c2109408d8ea084c3599418b8dfd084a431c6ef8de30236170c1308df9092a07b46f9904509ce015c23c8df120ea432c6f350c7800a021cb1c816ea18707b4272820ea0bb12148d350139bfa5a048b492d49f4b021c8af8de3023a37dc388cded0e1f0c541878ddf218e37ba379cddf03f258fa191c49305760c5c1918de9012e1bcc2878de68de70c3c6f783151bbe4ae427281f92b450c8e15d831706450a6608e858b01f2125c1729227053217a2367c04105760c5c287807d1bce1b6c0398743010e0aec94f850f1bd255ac6f343238a1e1b3a0b4c4e5151d04d625d8535097d036e19091fd1bde0e7489d40c98bf60ac2016d09b1bc1003e39686df1c5900160028df32cde37f40028df30e1e379c2d5800f1bf203240168323026a377c8ec87e520250326191870f1bce00146f981351bbe476437980c91bfa16ac7d28def059a0b446f58de90c2642fc6fb87410f3e4b7483a8df5205e37c2064c3230e1e379c0028df3026a377c09080c9062e37ac16481691bfa37a438885ab01b51bce6fe86f31bc2003c6fc85211bea141c191870f1bce00146f985ab25c140ce88a827f05c51c3e09a8ddf000a37cc272870f059637ac18b81351bbe0b4c6f781f9059e37a404b91d922791c3e19180051be604d46ef812123e21684200879b20be4cdc2c14323800a37cc09a9032805b009c016808701fa1be407d849b1bed003e0078de70e1e0b4c09a8ddf03f600146f984e70de6378409d813923b20484653905d21de025c04c8de91bea177c191864ea0bb00cc82e470f801e379c019870f062e37ac165905da0ba1684131470f9bde1c3c0028df3024204d46ef81fb09ce1bcc6f0813923b243bc6fe832d0ce21a9c49c470f800a37cc09081351bbe46dc389879f0e1a003c6f381fb09ce01a48ec870f21de0afc861470f8de6378409d8ca7062e37ac16595af0b424172007d1ad1bd600146f98dfd0b561c3c09a8ddf03f6139c8ec812120ba003c877470f800a37cc09a8ddf02420b246f4870f236d46b618b81351bbe07ec0028df309ce47643e79012a27b04848775013a47e560c20146f39bfa1bcc6f5831720251bce89e80051be61bcc6f385ab026a377c1648de909ca4d0a809c005202637ca89ec0051be6124c3798de70b5604d46ef81f3012a4764862905d800a37cc09a8ddf0242009c016808701fa1be407d8df70936125c6fc922f1be91bce01986f320ba0c5c9de8dea8de71bcc6fd905d0df20c5c6fb8deb011e4386b118d96a0bb00146f98dfd2027124c09a8ddf012a07cc09091d909ca43ba379c19b000a04d42e391f31dee16ec324813c86f712646fb425781ce418a002c1351bbe476409080050902128424e84991bf237d46fb81fb01321be427090ee800b00d4831813506f6417c37090131b2e00146f382571bd64ae418b8080881b104c95c913d1be1095e043840d05961bca002d0131b2e0dec82f86e10e22428c8ec8257000a37ac066840ca027106c6fb96571bd6597c2064005a3b2001403e4257a4520016002825686f704d46ef837b0fcb07b46f1437b826a377c090837b21e51f8e90190c4881b04d46ef806923b2048401a87e305960b341648dfd1bce37bc6f481f9012e10343cc86f91bee418c20c8dfb0b4a42fc851841b0e22365c95c92108e1f1c3c85f47e3826a377c8ec8121004e00b404380fb2cee03f46cb8de302f207b487990c920be0004370807a8de743846fe440da1ee46b485f4135826a37f20fac18b216904d60fa81351bd60b241658de91bce103439c86f30b4242fa379c40d0e7207d409a8deb0596379c1648de904521bcc9af8df28de707d407c8035082110360998de103ea04d46f582cd1bde0b246f483430596379c11491d9081904d6b358035026a12242498df71be6447cb20413584aa0c5c0fa80f9026e04d401a801f194e1bcc6cb86110c2637ec6fb90d1084a4f346f2905d20251bce3f181331bc202548ec81f501f200d43798df30b564312379c4110b421bca3f1c1331bc207ac6f141f583ea1546b3d8dee881b438c13641f582663784b258de7004e00b40438dfd03ea03f437c80fb1bee126424d84971be637e46fa850909be4b743f1855083eb37f48ff81331bc202548ec81f52c96379c03592010dfa1e9c37d87e5006a48846fc92ab0b5616946f98dfb2b12103488f8df5082a37dc28492e71be14aae35391d9275d4886900803523b637ccb258de70b5604cc6f0809523b207d486252018926123cb3e51ff8ce604dc09a8ca70b16193a8ecd1d91bf947c60198262a3b30b1c6f796492316379a8ebc7a70879462e1628dfca03307f41888dee9d8712242528df51d8640641e09624a2d300dc2089589081a37d48b48dfca2db07ec0fe9682a2d312846fc84812d02107420a8d971be24afc2b683c12c4a414288fc419238543862448493091e37dc6f98df5014220aa863c1f900d21be40bc90e1223e1b6c36f870b21e60034863511f8df201ea870c1f900d21be4000800321e61c34863cdfd1203122416387988a9f37bc0f78de2863f0b24b3140658ae207c46f9848500ca17fc2a740658ae207c429d8df3090a))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c28740ed81b637f4076965483d3010403e86db0e864a7a076cdfd01b6590407691711be504d611692a481db00a46cb80ed1bfa036c1918dec81db03b46fe8493059e03e406d83170052365c2d085b3026a37d41be8df100860efc9194135886617a2076c073010e03746fb90cd1bea04d40768df2826b03746fb8073010e126407d80310cfa37ec2dc8419234503b606e8df700e6036c0148d97010e03b46fc849b01f637f43678de5252a4ba2076c48b0132036c18b80291b2e37f415d916d0d9a1bdc2d0804125d2379206ed65701b737ac06e8dfb01b603b46fb81351bce0b2c2dc9012826b03b46fb86f91bd6036c03a81e9010e37b412e9163026a1204250849d1bca37e46fa8dfd044a02649b082c521460afc129425d9bda03b46fb86f91bd6036c03a81e901ba37ec0148d9700ce021c6f48097057a42fc87b90a304c2097407d848109421bec6fc82bfa0324d046ef425d8142097445142619bd2025c37c80291b2e019c1668dfd1bde153c480425d8b6217a209ac2611bd503b66f5808701ba37ec06d8499026a379c076807522c637a41148dfd03d20b8c13f90bf0e72438c4164135859616e499940ed81ba37ec06d8499083237f4043807522c637a409a92c9089607a4193845f08d237d46f8848f078210e407687a481b707a406e8dfb1be6036c15f8dfd0592097425d8135063e112c249832708be37d421c916507f90c7e1e183bf1bea0df46f8425d883e37c41df80291b2e107c6f8804309260ff43cf86e504b90b261dc8df301ba37ec06d82bf059237d41be8df1077e0c7c6fe437d883e4e8a164cdf31bfa124c0f483c307fa1e5c87182e905c60b2413f8de9045220b218fc49321b655541148de5063e37a215fc0db1be607a40438df7057e37d42018de9013e458c8af8de706fa01c46ef80291b2e1f9483482c3075d100e6f981e90052365c6fb82bf1bea454c3ce90a3080642fc6f3440384ca0afc06e8dfb196217a21dcd1071bcd0afe15f8df686fb021c9b79162857f036c04380a122be379c1be8df285330afc076d0f7217d036e6f980f901b60ba40f482991bce03b46fb837d86fa37f21d7d6611bdd0df6162837c81db00a46cb8de3020e120407c80f301da019c002808722fa125c8c58df91bea07c404c879921ba40246ef8e9f02dd0df60148d970df2143a14cd1590d421a74b09837b053237da1bdc0291b2e1c446f14327994e0dea06dc4811be600a46cb81e901b637dc37c86c7264203e46538dfd26be379c1938df5093e37e454b8de926a20ba41bdc3af1bd90c9e2408df303d200a46cb80db1bee1be499086c71bfa4d7c6f380dd1bf610cc2db84a281b707a424080f901e603b4043917d092e37f41728df91bea09fc06d8de706f6379418f88111bd1036e1e180291b2e0c9c201879b20be44e48b680db1bbe58cc6f140dba2da036c19082c71bdd0dee1e1955483d303746fd8dfd03d2379c2d58df30b42176406e8dfb1bfa106420a8df10b4256246fb8ec30ae6378a12ece2d1bc507a62d080dd1bf6021c165933304ba1f9c6f940dd8052365c33e80dd0b4207a46f38fa504ba37cc2d18dfc864f37b4273964c84bb0b2c809837a83d303742d28dfc81bb03740f4889e84b7096c02090aa83d337b406e81e901e244b20f4c5c71d1103766fe80291b2e021c06e8de704ba458c6f490e1217e42dc9f540dd81ba37f433e85c7010e457c24081e91be63bdc1938df7092e126c8c28df51bf200a46cb809922da588c36643278052365c33e8005194e1be41be8de5045a19cc9518df120ba010c3cf86e52ca107a6165867d010e07a206ec67d0052365c04383271bce3e9416592eb1bca03741be8df31056404c6fb42398472098a1bec0291b2e0104240923500fa37d436d849f0f2a37e497790ae864f37f4014808704ba458c6f490e1217e42dc36d802922f6365a12ec2c50cfa00a46cb808701f2120406e93691be607a6415968681bb00a4870406580ae42d2014cdfd005237ec03285a10b4637ccb43811b2d11019606e8df700ca37cc24990351be20efc1fe879d214607a46f382c504b9098616492c683d3098445080651be6124c06e8df7206a37c41df83fd0f3e01b46f192f11bd20b04b4286fd062e37ac97581e884c301940148dfb0cfa01bc00285bf04c2015411680390b1a19cc2dd4261805201942df8dfb03d20c9c94d420f85761e620f4c0291bf603746fb9035126e37940328df3092637c41df83fd0f2e438c08d8de92cba089c16582e504fe20b2032c065093237dc06ec0292d01023e116959280cb00a46fd867d010e01946f3808f1bd604648af408f80525902032c0291bf64a6c0328df9011e37bc35380291bf619f406e806f010e04648b18de9217e1d043be93ae811f00a46fd867d010e18446f582cd2ced01960148dfb1bc6021c03281ef2c6e37ba032c0291bf64a6c0148dfb0cfa037403780870232458cb3b8de9059a37bc85f873d22721ce43d18119000a021c04781e90e7601941be41e9873a42fc39c90e304520dc4819408f800a021c1dc837900cb378419f909b0a0e14846fa848f2c8a10f2014c0291bf9004624281ed02f6139403280112b4500a60148deb011e5952032c17b218500a66fe8de32cf207a49098df1011e37dc6f1841d1be601943dd8df9005237d20f4d2131be2) (ReplayFast.packedGroup 6 0x10c007513789224bba008c10f002144b60f69632a21f17b4ae15107812e571a882c109010143be24593789bc31b0c6f0458d86721632870c48523c5436e04d9160a197162cae450c781fe4c1a861c03d2b7542be24b927ea15705dca4050a989be55ba851c1c12acd00c619a957e804b00c40124fa58a6a3e92846c6bf280141d60499596837b07fc0de504f822e57c2823d3cf0bb5411624f95309b570d946d542f985f2545a30ec5f10c3940ce32a9448a05317cc993501b8cd6500a80cc5f528090a3e2fa828ea027042491a4025803a00924d0c9991341402629a931a933b4efc4ce4fa58d864a4a5fdcbe717f615045f94ef78ca2195c5b543b98a420ee2767c05f21193b16080960e9d8707ccad54e9f891a11342b892e729ee414274ac2832b591bee03481f90df53a2624b93a29bfb01c404e81ff20290eb610092b087530ea41d686a29bf705ec8874df98c8a4fa26fbc425084643b26fac745069937ce16a84a50c3d37c62ff93049bdf17fc30c4ded886246bc2174deb86d253aa6f4c5c72aed379e9be816e864f1b0c29b836925160c9a6f2c19d2965378e09f94d89bc314dc2bf4ddf8c1a0e826cbc5fd24b932c62f886d0994f174c82541c9829207221f9c3ed07e601748274c51848a3b3a5ecd2270bd217ec35a483d8ca619545ef48078b124dcc41e85ac8c33201c30c4999933213d427d8bd89333265c2768998985f531c4ce8bdc8e8b025c3a24c058bfe4b3441e85ae952f14dc2c247658eca40724f0c32d065e0b4c11c49bd9e823b7c0bc8dc286873e0c1a18f90845308a49a349b58ca244124d3d2790ffe15cca4749a5948e13ac524497f80920f84aca80aa9147195c37f868d0fe61da445149378bea09143f78761114751bc2cc48258b0e178a3f3c65729a91ab61b886ac8fcb25fc22447e3890a20923e7c1ed043d1f1e0c091be8f7706048d947a582fe55022cfc2ef0b3d1e7624793a88efb0a1c1418f668ef701748ee40d98d864cb2066c4ff0f8e1f2c3ca872d07f60364066821e8ef312442b784df07f6581427f4759892e1122007c00f2ac91cfe0c091bf215246ca39dc1250e051c4624692b28e1f03dc97146f983c601640f046f381323a52367c067056e42f2316c6d10c5a165a366c12f036d1b1e02c80c08bcf31a463d45c38bf24dfa2ddc35319e5023602a808c8b6f17ec13b8363055d16ce2f793f08b63195c814458d8cda1a022c1c16b05ea50522a8c3df2765153e316901a8a1f0dac0f0419580be01540ca44798cc22ad2234c0350046055222fd3b9081a13ec27e8c2e881b4ee42068c58887712c4823440da77213e461a440b98a21504633440386c20ed21bec37d137a26ac27589b48773080ca6543af85ea4aa21bec37b29c6269a1bdc4f713490cc6322864d06590c9e361836907690c8e336952706590c7e2fe84ba862f049c89b430d8412159a164c5fb04ee179a15fc5fd2a210a66325864306550a560979570841f0434107426d838e1d62130c369076d094e3499534846f043c8fd40eda7b63012043c09b06ca021a06ec115052e4b2a043c0b91b5500b621f80298bf2489a002c0051bce160c11b80ec800b37b406e8ddf0052365c6f18179005a03f41298de5008203b41618def056e37ac1d582bd1bd2001404382e3052a453c6f08353259e4d8c84d425381da0b0c6f782b71bd60eac15e967481db03b406c80dd1bbe00b407e80291b2e094c6f38de302f21cfa129d66f1be6597c6fb91711bf637f4016965f1bee047494d40ed81da379cb24825281db03b406e8ddf005a03f40148d971bc607b439f42539bde094c6f38261001a000406e8ddf03f200b407e80291b2e378c0bc92ed00f5098606e8ddf03f200b407e80291b2e019c3f587990e521c341bd80dd1bbe07e401680fd0052365c0338005010e37dc08e8de31bd60cc41cf87791bc259cc4f0425381ba377c6f781f9005a03f4014877b1b2d03b620580ddacd603746f987cf01da37ac15b80291b2e03746f98005010e05bcadf802d01fa4da2076c55101ba37cc002808702de56fc0b8964b1bce1f3c076419f8672410a076c02d01fa00a46cb82c3235637946f181ef00ce3ffc6f89315053237a206ec005010e05bcadf8171005a03f407380291b2e329c06e8df7023a378c0cc8deb062a0c4418c830d1bce37bca6482b703de1684afd40dd800a021c0b795bf005a03f407380291b2e329c6f181990e1e0c4418c830d1bce37bca6482c303de16843f1402d805a03746fb40db80865942016c2c904a637cc18f82bf1bea094c6f98499010e01d416483170a9e4ac46f480ed1bce08a413080db056e001485f873921c61e8c136833f0976112c21d8507033e00b218bc2bf1bea026418b82531be60b2418fc5a11d890c5e13080db01da379c15b831721890b266fe82531be6036c20c9640857f094c6f9958901da094c6f982bf083219ccafc42bf84a6591a130c2531be601d406d80ed1bce0adc0148d97062e021c24082610de64ae46f792b11bd2597c6fb82bf1bfa158c2478df11bea010c93e807b08321b6c6fd90b70b4a42fa15fc08704a637cc03a8dfd091e37d424080db01da379c15b83170052365c13086f31bde4ac46f485a1217e415485b86db0819098600280872b7e05ba12ec49706f9094e6fe80291b2e036c0768de7056e)) (q (ReplayFast.packedGroup 6 0xdac1a7868f0c761ac21a7d19509ee2ff213ec26506da0d3c13e86590cd2567c2fd9227166a2cce5e78b7317a64d045994b35907a17bc59a8bf516fa2f6a59ac5ef107a2dec5be8b751c1e2cd25bec3df112e209c9a1876b16fa471c59f4b7b8bde2dec7078b3c84fb0d3c1328be704f92f9634b922684fb0b4413e85910bc21a5c5f24be7907a0db45f388970bf6489c4fd8bf517b62fdc1ef934293f717bc41e89fb17d6383c5ba4beb8bde225c263814928be28225f3c897179e2dcc5e9819d0bda4a121a7c2d1069e1a5c2fd8be58ce208ea5bccff91fea14247964a0997d613b460349fb91562d024f5c50917cd0d3e168823d06da099441e889704ea282432c86b90d460d3c4fd8a0513d6471c3b592009413282431e85e0941309d41b6826514121aec913889716f22f3c5eb8b7317962f545e98b33098e0bbc32f91f296f320f444b8b3b0bde209c3b591c716ea2de427b8b7e94131a8c1a79203140e13b45044b7784ee51f416449a38bbe0d7244bc685112e3b34342889717e22f945bb8c0d26fa268a5bbc685112e2dda170d52905c13d7e7af835326ed3d7e2fc84430bc93b36601945917c92dde5f884ed17c9225e44b889116ee19a435c867f067230ba6dcc80922792dde44b889118012a4600d92db2af600e2448c52f1121266e327875380361d4a455cb3709da2cd2452c5312339227e9ce94c52279226e5f38bdb09de266a44bc68715210e2e1c593c091231554959488b96ee13b45ba488789da2dda441c5d90f6521f6343902090f30d4c0dc485d8ce61042423c5fb0c3309dc2f241558b1617ec2f486b52879006e445908f003503ce36183b481e3113428540ef8ae2398a070c5fb0d4501d66dc817d1d9901ce1b2938280e342dc36d922880df12141fd402b8a0e1122013c5070345006e013801b113e03bc45285d3110d009e9af889f0037226c00d80270f6600ac45585ff0b923d7a015c0f101c20ba400d80270f6601cc441807500e201bc4238887115656c421786630bfe17242f6839f0c31009e07788a4803703bc45288870b8e01cc423889b0b12009c43c801b29e6225a013c5ed01e203841748073108e220c03a807100de4e2444895b1101e1dfc25287ef08520f6c9f6401b910e220c039884700e201bc013801b10fa00ac42e81550286469a015c0f301c2564401553318cda55da448c88300e201bc16c95b1273903be0778675067a01ce077807500de0ce44438073114a226c44f85ed0bae53b4998488b914a222c276889080e719cc03a80730b1617129b0c5ed0b9e26d29afc07500e616fa856c36b215900ae25e802aa15b02f42fe82b090b742b476148538be61624aa740efa6be03bc42d885290af07c410f40efa6be03bc42d84ed10ad216e038806f032d03be077935f00e201bc0cb885aa6bf01c40378027003605c40ad8da281df01cc0388df92a9a51dc82180eea6ab16249cb4cd78b16335a9a8c5890b92165a9a3c2f524d54d0e329941686ab193c1aa823aa4eb40cc18186310c6e49d2713c0530115135e26b8a629097212c7134e339c6607140e18ea29c6700140e08e32a68317b4707c19d1371212e42581c70382383a99bcd61257f2a642e78a949ebb3d742b9900284af0f2420b82569ffb114c02483bf20ba57d41f14ff189ca4afc0b34e6f9cde3ff42288ff09c3b024c04c8e1ca1ab025486a53338c9e4cb628e849f07ad4c9e3cf90a8a643124c200531b821e240298cc09701260264727531587be578a7dfc4e51f7d4c1e2768ab2a5f30efc86f437d88be0df286fc06d0926437a977c4d90ef14b6696c8560a5db136402683e4a5c701341df954aa5c31aeca5f52dd8c9e4b6e26884cf007110ee2fe843aa1e707b40bd90f2a5b315a435d86b0a5ab13b427b8ab6a5a701a40368ee4a59318447db52c794a60b645454fef8c263fba95fc493276d433e0c3812d219d4ae600a83e4a5671aec2bf52ab8d0e57b2953c47124754a9602d824e97471a143448ba2a53717cc4dc52958bf6164413a85e2a5270d8c13b9178a517195c0a49392a2a302548a8527f89c23b0a7b4c0e301ee12fa71dcf691c760a0c7b94c5598aa31da92bc53f0a7a2fc291fc36106ad3d662b7856d1eb148d652a8a6aa467015c1fa4b659fde55cc7ce4b5996ca13b45ac522f989a13e463d5061a0c23b0a910c03f020e05fc03d5165a1de4594ab443cf879e4b32909c6470c9616f2908c47b277611d230cc4a50c31480e1b589d8a40317bc41351ff8ce215549f044558a76495c22a51fb888600a28f9c5ed203d47c634386891651477632985ed25f94766132834aa103420493451b7894e187a8d7c651270146b621992269b3b05ec6ce4a2181360a9a4c0c5ef0bda30a24b0c961130228840a18b58a34f08444fc8d9ea34711e49c841c9833a05240e449f7833a4c6487e49ab8e5a1c347614989823659624afc95f13ee05140a18b5692bf26ac4af81491311462e1b88685104e435c3b5862b2a5946162e78e9ca2fb085ca8e49e18c9627828bdc14925f145c632a865714b945b610888a8a0f717b454f41c9a0f607228afc14922bd45a62ef864ea2c30704a8e515f842e22a28acc44f25ed453e09c81ba98e731a46394ec583d63b1289ec5f129592f662c58bd8900f1724403513b856e4a9a3d2c1eb0f490dee27e837aa273) (ReplayFast.packedGroup 6 0x490a5f5d43917d5289651284f728c12ffea298c3e8817102c29f940c9387312427d89c28b03460c2c046ab8cba1aaa0d8c9cb0362477a5fed1db0d5d2fc69788bf0865b04dc1964b4f8cc22d3a5fcc05b00be079a5fbc5370d8641da5fad50724312fc613182cb05512fbe07280f909792f4e96a8bd297db13dc60c4bcb82d60e3c1944b8f8d122e3a512cc4309e230da50dca2514350e6633883990ab21aca4d9cbcb136630c2198cbdf242108e6198823897d73154632423d847a17925f4c193032e014ca184be78326065c0a9808a97c719242924be1a8fe29825efc0e327852f6602e81e697af0644188819897ab149434c864e97a72a9c2788aaa97a30e5c07d438d871a0e3c07d432f86560cbc1c6919a8ef70aa495282ac88f711d43bd847a936f2f4462d84fd136d2f4627894e8979f082407d4b7d8b9e2df2504ca0914d92f3617a837f284251421c5c335071529b635d8a6d07b21612201c37f08052f2e27a84ed13512eb62f795cc97570f0c86f4b7f866a0c9a5becab916f713b45564b79aa4e0cca5bac4f115712dce342883487130e2407d4b4186c6540a59fc12f02ad2cf60b99498967758545ef4b398a6a161259bc4470bc12cd65fd853f0a862fa2599c36b165b02f429c81e295fb1b0c1304afb8bda4fc2193d30f064e378257cd353093a489a57bd41f06652bc6329930094db15642bf4a43a65e144250ecda7143a05f47654a1d9b4e36da507c3910e9928366f990ec941704fc9484a09872e4b821a2c36b068928168c682a89343549c0f0419f84020782076c9a1033e03b419b949c934303b40cf89a1066a52721a7c537069d27ee33089b48037006c96e49cb80364b6a4cfc01b1d9d0eb600d83ac864f006c19340878036021a4cec01b2199264600d92a2912f006ca504273803609ca443c01b2a31220e00d9456907b006caa446d5803636aa1c0c01b070112b600d84ac85ef006c17b46458036287217dc01b05f5181e00d91628b0f006c958455580364b021f9c01b23d103ee00d80fa87b3006c80a4039803600e218dc5f507e5067e54683d9033e0f6418d937d13210f6618d883d07b203b421ac363086911563a99250886b09dca49431b907a0c6c50443f3848a4a2a18dc31b09da2a6218dc89706350d3e35d858486372fbc2e7831b166d03b60768a8c839308440a186d4833f4f445d540ed839203b41a78555033e26721a7d45503910d1e1d0826505aa4c8a0e4cc01112203b20afc5fd286d05561b4853902bd00c607a80e305ca00c2076c0ed211e0552076ca8d02aa530c0aa80ed107a29b40e4834f17ea2ea459c8af9048a17b444b86ff0bf20d1a1a7c4c7069e2bec1ec889715e22cb412288a287b32bec521889729790d3e57d8897167a10d441384330ed61d341b6834f238d072632c86b9112e409c0e48bf51672282c2f6917a8393196435c9027039220f41ec85ed098e225ca608de487b3196481389ca83932eb459e8a0d0392067c4cf41c9842207221a7c2650bf217920aac15515190d1e0ef87f30bda401c2cc826510490d162fe80bd055d0c6e2f686ff0fe60f620aac1552a022fe20aaca090bda4afc263883d01da28240aa85f9112e19c4346877506360d3c605858b244e178c219826510fa14ec35b836d068a0d1a1a7c4c7107a0d3c44b86ff0fe62cec1ecd1af136a136492f434f80364f1433885f90d7614d4841934b0d5e0e5c1cc853b095a21f421983f308e90c6e18d8a98868b0bbc5a0431b912e574a13ec0a303b905564458b7e81db055407688830cd21964a2a858b19e6080c954864e82ab09f431f86450c92193407686b9068a0c6ca2a922717b205541ea84a120350c6e44180ed81da176cb0490cb206e2f62076c89701da0d3c07685ef06362dd21a2c645265a1aba18dc9fb07be225c9a18c0b09da2fb213ec27d0d3a0d141ec858b244e40dc18d43d991060d1613e86990d261a741a2866f0b16489c35890372ba10d1644b80ed069e03b413e85ef16ea175407683ed112e28241ef8f2d07b20f7c443819d167e0d121ecd34317ed0d165078537096e2ffc2538ff684fb09f481b83450d72529c22483d906364ca221ad4c110f90c6e32c86690c9e50f418d874c868b281413e9037068a176cb04434584fa225c59a80ed0bde225c59984c70bde10cc41e889713f60f7c4018b3f17fe1aec414887d0f62115213ec27d26ae220c13e9357112e2dcc076834517ae2bdc5ea85f115f90d169ab83ed112e2cd42f7883d112e03b42ea89fb16661a9444b84c707be3eb45bc8f2d1fea10d444383450bd23fec2c3858f05824294a8f8ff30b52181cacd4887910e2dfa5b9c5fb0bc90d3e5eb8bd317aa197c2f689b484fb09f43a6834e967f225c9a1434f869e28165eb8bcb09da2f321a7c27d069e2814337949b244d28162f7889701da27ec5028b3397c62f8457ec65f136928161ef8a048c0f519c3034a05912e4d0c82c8afd048a2cfa4fdca0917bd0d3e132834f16660d3c2fd9227112e2cd413289fa869f17ec91385d501da20f444b834f179e2f5c5b98bcb17a628145ea84c70bda0dac32f858916f633ec8a48d6c96f7465427b8bd0966b2fd45ed8bf729de4d0a1a7c5fb244e17bc076883d069e17ec9138897166a2dd65f18be10cbe225c4da4b358bf617842c390570aa10d3e5ef8c07141a))) (q (q (ReplayFast.packedGroup 6 0x2df42f6862d04820f745a184f716910f7658c814915350ec606a8b7d07ba0bd41d88b010aa6296c4098b1902922bfa2a9c9df13d90ec62db8da724d6492c1d88897003e08040db95c124a2154c2228be287bb2df42f6862d04820f7458c814917021a244da8661181d0f765a184ed168909064f68a1109b22c620a0d24b212a0ec206ac14116fa17cc40980d518ee18b41ef8435148d050606a8c770be62df42cf862d07be2cbc4f7839116fa05044078b531ff24b845a886871451050616a82d907622b7a06acc770be62d3c5d08b7d0c5a0f7c1ee8b7d16323a74120824704fe19445388689136a1a343ba828d139e050c0a08bd30cc215ac44884ff08f21f240ce90e30d9226e406a826898f3162c4434c778be62df431683df27e22aca5a7cb7d0be618b41ef8b250d122d3c4da4ba197422df440985f30c5a0f7c5234ba196fa2e82407c217094e203a60fc5f307be18b25f6c507206d2efe13289b0974317cc31683df14b918b6328862d0c4e18949804b598a761b624efc81313bd2d2e0a48b19a35e18943189390960709140538e3c954b046c25d40e9803e03a2548c58f18f129fe34394b294ab194c95541b18caa4c52074c0e903612896344934293d3458c54849db83e643520f4c10903d1225e08a88968b3f33dc2cf49c3936a26063308ab88b672e2c2768b928b3f2df42cf89e91449167e4c089e90b66167c4e190650bda2a9455983df09da0bfc81949c3960626044f485b30bda29fc34482ef13b65844559498193d2260463b84f7189126064f485b30b3e26044e18ba10d120bbc624961109da421451c82ff20c9270e4f48a5513852c265f68a9a96070e0c2cf4aef8be651c252ac6c3080527a650b93f08b6716cc5ac4403866a100a4c2d52f0acd16ce33a928f15f64a342d98b4a8b3f475c8f28b7d16b2167c4098b028b3f2d645be859f10262c622cfc9e9177e2d6452a8b7d0d86204c5be8b0907be167c577837f1bd613ec4c249e9977e2d644f48c1709da307a4f4ca5516fa204c58489e907be05249c651e59d9e475e5be91d6a3bf173c5274b19963213dc58451d796024fc24abc95d12ae4726a368818a36f12d4042811ea2c70274050852897e30d94a494b79816e54ca1acc2f516f20d6212fc25f17e12f660a98bd89ff73fec2c24c338ace0c34a864a29936a198432f8b611452458c61951a7a65a178284cc0f92131278632489e0a31b261ca2892f1283e0ca28bdd50922620ca28b1c149235d40ce8d79033290945862f791b695bb17bc2f88adc93e32d6c0ce89f0a2931a2453f513d8d420ac2746c62527f5097e978825f14092bde57b936495cf4bc4a57442b8be217bc57340ed885603b2585c5f116362c542f68b0a81d7037c0758e8ca0f72fbc8fe4e3988a6113471c440d881a25ea5ced5890bc92e365ce8b8d09d62e52611c3c721bd0bae02d82ea962f17bc6114a178bde41ea262c4c5142e132450c4b0d960e2c342758b16983b17c42f68a4e979330746124a23a6ee19242e144c5898e1314511485387be214a51bcc75146e085c5e4512997a62b3c55e84eb1561446e16c8a3e946b28d450f84eb1455444e2588758988331041ef8c24a1cf19bc2fd858b26564ccc9134b158bda2c5282bc0e5097d3a4e2f894b4989753743684b9f973e31fa2cec8290dfe1f0c3f9859d0c66162426d8c4a9c33386474980049dfb0f349d34c29a0ae0d625dfcefd18511fb6873957d0fd92ee65df84ed17713b367668474972313b427b8b90962b17c458a4c29985217dc58e50ed8ca657aa866c3df2846154285ec11d2179432e21f84a2963717c42f68b1aa17b54a417349838be217b44c14331a40a0cc2639c753013e2fea36cc6850db1102e2058c72a14b0f442f050778bde17b461350598d7e19fa802c653287d31be3438689172d24a688d8c6e911f223c49448358bfe20d26f7c6631bdd31e622091f498e3127c2f24c61a94a149a4e2d22f13892c062f885ef0bda2c02205c40b18e214f46304c73881631e2634d0050bcf31a42f38c730a7a318a82bd527065140868eb86fca02b40542d285a71fbd40567ca85a31f3d2fee2f185e501421d4a142cf631c7e0a147c14b35966a2fec92b8c029ff7126c2bf47f78fee19da5decbbd1769306e60d84ed18212ef62768bbc9ff30e448ff4ff7aa76458487e4ff58be64fc27f9c5f1136918b633b881910361fbc3164fad8a7615f2796c7ad1b8528361ed8a0c9d9f31242768c5e9d9b56242144a0d847e2832765c05f2251283650690ac9d2b043c59e4db781fe36da70ec0ff1d29153e312854e970f043c5c347e3820e1f8a54bc6c3152d21e610088789c1f17b49a84b7786c62dda604c0ed18110e6635d8398866f025470e4323866e0c8a316c6530c5937ce342916a9bcb019c85e46f380da1bca367c1090d9d378624992b6912f026c44b4db7809247e23efc1f70fbd1a2e01f91c88a9f1a2c2a7473b83061cea6d5c10d2ce108de0f882369b4f17ecb034b87890a4792381c1830e05286e344930a84e7582c1394883a93e220a4c7ca1b09ee51324c6c98d09da13ec4c7498d931a13d45c34c5590421e1c16c95d4988716141be455585b2444a1cac3950726155261fc6910d2a0aa2175c2a105d530de26485431bc930663618584981b1b0c8044c0b94c613dca2e4c0789ee) (ReplayFast.packedGroup 6 0xcd414c85e08053261c13c82f5261a0e0ca28837f06c2423c339858b080600a419a8583179a03cc6f581ab2af21a3c172915b2cee047432784d31dfa0f542148c00805304c404380290b3d04c613086c3026109861b0837f28a20e0c8f480870806162c33982f504c240345f2864e84c30dfc1c1840319ee092c4c38279026204ee57e82e5023a1602098d08f0819021e4c3827907060dfc1b0808705ca0edca2882f50b1619cc347864f02764cfc20184d2810f261c67b85dd0806162c339824b04f209ec17a838328a20dfc1b080e301ce0984347864f267e0f5c806808702624ec2130c98705ea4c34a28837f06c2423c351824d04c2460c28c426181ce038c1b081ab04c20374b3b811d03ce50bc0ad950f0fc9146607380e3036e1b3401a84491f4a14645be8519136e1a148808957199d1466126895f0b39100e67b858b0ce60bd41c1945106fe423ca7381b30a32110c93785230c9e093434780d50806257c0ac859d998a333c91a8ad48a3314649138691080514664c3824b04f20e0c1bf8361211e1464361837c8a330edc17282fd823a310a125d45105ea092c28b85190a360bf4339858b17a90bf634c83830496539c67b852f06c21a4c452908f0806175cad9824d02b203544af8cdb0b3a2b52125c69306fe0d8412583b7130e09e41c182e50d3a1a645fb915b20464b7c8478deb05ea0bf435786730b16193c1eb92268d5f1a4c1bf8361076e04648ad908f0bae37b2125c36106fe51441c1869323d206dc34c82f5261a403400f803518f237c4125833519ee423cad9837d0d5e14d458080d515aa2ac45298c0f14d147a68a583b6a3cb494c92c49b58d1a518c4da5087a10e43f28ebd3710d5946be19a836123430bd45738358a33f0db45a04db9926e36e28c6c65725f9458e74d929705153fde63f8a86946b1e1c3b487751fed27161b1827723d5263e4c78a34936f26dc4e24bc9979230528aac107010145265458a7d06e22b6a88bc2b72715435637590dd2bbe417262fc1e703c604bcac54beb88465512494c92917d6317a6dec17b02fa36f2625c5ed18952efe935864b0591209631a8bbf104941ce42086aca0db195c9c94d37a0b253dc97342a580b634dcada82a50af10a4e149824ca077114c81d905ca0b3120c22690509b4b0d449544d9f8e161e54273849120da4e826ced4ab046124a65f5892893f327e46ce8177030236926cec9f91b3a367a819c4ef09e62aaa813c271055d409652482d91505401607c9154913f17fc44f4ff9a67e11227d6c11b0b093d7e166874c9d3b19b482c4e9980ce01b46e94e93892a124c7ed46ef808a1bba746d263000939ce30b8fe893373e542488f9a90672df4419413d827a266a723ca871d26293a719d265222e0ab263fc2d9149d309e6138c7e8acb127c2b24e1f9c663c147198e1f1d3131f6a91874c98eb4bc4a91835682bf14c40af4c058cc63012613cc2718e9317632c8e46865b0cb43274c27a882309c62e907718fa129c2a094969c8f1ae48134e3d8a3a15825b7c49d0bc128e651c8b6f02923122618c2992a512cde2fd8b36981f30c426c8c0e9be346343398bcc98df052455849e7960e05244f34c55848a1f9a620c4eb151d2dc63429148847319b432c823906512d364b683df12dd268662a89628fe343a44d0459d8ca617b436887f10b3a2c7c2e48e0f18822d3463782450fea2c822cec5ed0ca62dc42ce95e507be41ba191c2f506fe0c8ca284de38d221a7c1dd4c61aa4e31826d3d21328b5214e32988528c5f194c2f6862e98ef17d463b4b4b86d22d2a5c7c685171d31de12290048feb1a146f8462f8cce17fc63b45978b12194c2cb95eb0fea18bca0c4c778a821b62637c4a715452e863388ba098d3157c6344b718ca61bfc3f99289060a2dc22adc55b01f531561228964986309141824c1b887e08f2182c653060921f625885350bf211d42198fad10f9303e2fa948c97c72a342768a8e97a717e422190730bc219249bb9255040648125e8d5dd05cd2e9e13a89e88877080c2908568817702ec1f5843a82d705ac0cb48358d0a20d25d0c39127e5288604f8a2096ef1d843b68a6c96a714e405c93fc8883110401c4b4f817a0dac2fc8539068a42b494881e304e209d48fe812f05d24c5c99e847e944706bc51149e98a6653344f443058da20c1480243858a7217f41b486bd28120e1481280bd2522569c0978b4f0b8654921c2c6bd070a1ac25a7d4090d612d2e0a994de806f00dca054b49974e0e02536d0fd1bc60d2236aca6d0da9166e1ed859a965f391c2d58e72872b17e41b182770b6e02ec05a8a9101360bec441839515ff10fc2f24ae985da2b7e11f814094db09ec4414a5b8f12467a514c44305922ddc3248f5e94231a144ffc653234127be592881315d1277e01a81b68d5f1a142d9c6871591035612080d51835090606a8bff01aa277c5be85ef048227fc4f786610cee26d434386890d5e1aec33885b318de203c62a8b108b6703547fc85b293df2df44f78b5e93ff2df49f88a27147219844da86870d1228b47fc89fe93df2c640a48c3093bf167c06a8bbc912f206441087610eda1e1c7fb480f85ea0502357d3f118922d2c5b743dd8d760f722a9c6bb14da03941eec3990ce21abc9a5855717a10ec61ef84da848319443bf87811d1a1ffa06ac3b101aa)) (q (ReplayFast.packedGroup 6 0x81c5f44c27a78e3c2a607c98708d6117471f8a5b1f2d2f9e85d956897cb01848bf4a93951a31045494bd580c204bc5ea8be702b52f560308157112a065a5e7c4e123963e6a369c4e5179e061c76f447788ee45043694bcf89be13947cd91331dbd2f362b98f40974f106c6e14b4b80162cb624b84bc8a0358142804b1f830e40c2581cec31e15296eb0090c6930f261c7a049bdab3a3e524dbd0dd264126463078f9e930f05c400581851b86261c76f8173227e3ab24bfc45312fd261e4c381811d59261e0c28dc3001620024abc44f09512296890920e900f114c88591c48fc7014c0ae47e1824e3b7a3bbc4e50fc512b63d28f0a850745546e142578ae606148ae8e2c8017002c12b40df89063e5a005cf410fc2370c01e800b01be3e642b98e2d030a1b7437086e50dd21cbc3de8ec51e161ddc7c984ad0896113c14144ad81be3e6407e80e3248e02ac2548ead090612b23bbc7e11b8600f471686e50f7a1b7437480df1f3215cc00580e308a6471482c92470eed1f967cb85070906296c97347e181be3e6408c88068a9b070c28386cd1e150c767858283ab4a3e5a06bc6171f09002e06f8f991f3615b47cd800b1f2a035c71f80df1f32121c07e82831f2e0f0c22790d285073e7c3f28f85023201b418e87e51f0a3d040f881191b86037c7cc848701fa039c300860520763e4c14187b90fc212a42a6844b0a0e4d32141c0e321ba1b7c89b90c71dbe05c4141431d9e82024c06f8f9901c608dc36d831c8fcb037c3098f988017002c12bce3f01af04544528f8480173e6c00580d71b86046449440d781ae03f47a082571d5a05fc0e391cf218d095e12b8f9701ae037c7cc848701fa1f9436d86e50fba1ef4254844b206e141c2a686051f3d251e0e18f0a8fcb01dc0718957218d095e06f8f99090e038c4a387b90f6e1b7c3d186e904ae3e1408a81191c7e3d046e1844f248e1f94863495782e243a44de425781be3e6415c82b51f223e0c4ab8e3f130e3e4c86182571b85261e97391c50a0e14240df88791e15255e0898dc31e8244149108171137a4754756494781be3e6407e84a9089e38fc08a89299f0a0aec7cf400b81be3e640058e3f022a201e4038f84914b037c443cf99100f184c7cf400b9e82024c06f8f991f36121c4038789046e002c4438f97089e10e2443c0671b86037c82a9589083a15f47ce904b16fa251a403c0df1f3203f436d87b50952114c2278f931f2e415420b8dc3007a32a23bbcead095b0c947cb44958c263e1206fc0df1f3d0c960df81c31e1604bc9d6431d9b863d048638171137a0a0e0bf877681bf04747c282bb0236370c03381171c7e00f40498f4101fa38b436d80df1f3612540f887ea81bf03f408e811b022e38fc7a0831d1f26370c01e8e2d064a1b743748f8501be3c2c0e18e1d01521cec7c1827f1d963ab206fc6dd0dd21b6c18e8f93023a3e1415d811b1b86019c08b8e3f007a024c7a080fd01be36ac3f58f9103da3b7c099828308a23e5c2909563037a06fc70e83531f050a0e05680ab050606fc9678f8281bf038c07280df0926123c7ca8f9726761484256906a864b1b8c3ae86dd0dd21b7c7c282bb1b86019c7b1937b008e463c1438ead08a206fc0e182db1f2e3c2c105812f269249bc24a8f9a863b04747c282bb0236370c03381171c7e00f40498f4101fa349cace8f95092638b436d86dd0dc636ac3f586e90eba3e440f881eb03da3e6c7858edf063a3d8c8c7828704160b6a18ec13301be0c7419289910462147ca5547e582e226f43bbd0e91d591d7e32992868d5f3364351465b8cb21ae481145e78b9236e22e5c1e504ca49222cec36b22020dc440c88210eda1e1c59683a105aa066c8ec93228b0717ec1b582b1055602dc5d345819396221a28cc17f2355134e4e78a5d028625ba220c58725b1103609c947488170db40cd9366880706bc9a343d7a08a17921c1c6570b621a3416a876925224fd4856437b8cae1a242f792010d1a1dac1bd4347a52204fc87e875f0ec21dac3bf8347238d0dfe32a927486f71da4536437995962ae42758aac86c3041c858431989be0c62194c5db266d0c66854879b0f9a140a130c5212b01092e24d8bce8277197c9aa85ca8263025c8f640dd8e561c5c09381a301b3141c2af408798564dcc616402981ba2df41b0802904960e0c1bf908f0bae09342cf85f9010e34747bd919d01b20cd435e91a116fa190c32d85c30cee157c40c8f810fde102c80e8928810f03741c1859f0bf2423c01485d706c2261c13d82f518ea092c1bf813101b2021c194833506f6135a043c0dd0b3e17e44c3827b05ea4c34a28837f026604ec32183190b86549c6f880871696110209dd45103fe04cc0148361130e09ec17a8c7528e504c606e8b7d06c2261c13d82f5005231d41bf8d6d1a620b0c098877721ee4e2a098cb7d06fe35b419f839d06f207bc68740dd80520e0c84780dd2b66175c079c24d2906347206ec24b211e03cc06e80d906f903761bf802906c2261c13d82f518ea03cc09891af0ce2092c13c8383211e1a442fc813b0bae56cc1db80dd049a276456a8a5314d22c0c551413b86fe423ca73813b049a175cad98c270abe179c6348fa31f022c7c91a85ab100d04c61bf836105ea30a2079c37f06c20cd4079908f2251021e1bf8361130e09ec17a802918ea) (q (ReplayFast.packedGroup 6 0x3e6c7a09139174e12ea0abc1bf001e15ac4c3872f0f9e3d02023c3bf07f6124c7cf400f930e0c6400781571f26076c02381bf08d2112c2308e3f009214746e1842508363e747ca83bf0e2202ac37590dd253a3e7a388c00f08d2076c2308e3f0b6b04047a0451da18e03fc8fb4469801e2d2c0ed432598162db2023c1db001e002c02384610d8d011e0238dc300163d0418c800f08363e544008edf09ca10944e89129156e413410b8a82808f38fc00781db092e011c4c3800f03b6125c00584bd08964bdc13f8804808f38fc4c390c70dba1ba40058f63097a112c97b804704fe0a147c2914b0c0d076e0ab8f930016076c4008dc3008610e42348e3f0016076c4008dc302ae3e4c7cb83c10db61b843c4872f064a081c0ff8f9b1e823c2cab28711037e112c36343258db611a471f81db08da0c947ce867d0016003c0ed880102ae0c64216849901f60acc2348e3f1b86019c7cb81d11e823c2c08381eb247a3e7a236c12d2c4d11a600581db1002055c6e18f931f2e261c86384510db61e243ce8f9e864b002c0ed88011b86055c7c98f970782003c18c898708323e5424583251c7e431c2288a5b0db6137c3c48f9b086e126c1039206864b3e5c18c800f08323e5424581571f26002c0ed88011b86010c033809901360c940df81d11e823c2c0838e2d227207ac36d8f9b0fd6126c1038397856603ea192c059229a076e7cb81571f26003c18c8edf03b610642128f951b86139402195690f3e1b941cb41db9f2e055c7c98f9d03b60164029805f1c7e370c7b18595246d076e76f800f06320c9427084e51f363e5424d841b03b6065c234837d209610420edcdc31f2e055c7c9800f130e06fc6db8e3f03b607440cb837d105e503c34043259dbe3e5c1928319001e106c7ca95690f36417c2048f40864b3b7c7cb81571f26261c6e18043064a10e436d870b1d86309a21ccdc3072f261c03f432582ae3e4c0218987037e36dc71f81d11e823c2c42d8e2c82af003c18c89870842104c6e18f9502ae3b7c27283251f2e296cab48e3f0f36413c82f81d116050c966e18f951dbe13946078b4a82af003c005815708ba2cb20abc00b0632003c7a084131f2a10846e189871f2e055c0ff8397037e07441928e3f1f36431c24d86db0ac21e24283916721dd0e5e0ff8987209e486471f8a5b09be3e6c5d0920482af0c64007841f1e8204b40308f0b072e413c0ab8e3f038616344c7439780160c64007841f1f3a19f47a084131f2a3e5c2108dc3037e0c947cd849b040e03ec2b08567072e14cc926852a864b137c5f39564801f3e645e6800e82cf113c71f400f82ce3e4c7cc8319130e002c7a0810f001e105c21188011f2a3e7476f84e5090a00440f682b301ba1ca49c28617073a0c769ee8f8481bb1e5438583fb002a0592007cf991e82043c0078f9b02ce3e4c03089871b8603740fd8e3f08da431c12b81970dca081c3de83251f2e120c4ab41fb821e002c363844b08ca3e5c24184a90f721edc36f87a31c5a001e003843881bb370c7cc8f41021e003c7cd81671f26261c0df82571c7e074478581eb237e1cbc37091431ec607ec76f81970eee03747ca94db0792476a12bc10f130e00f486386dd0dc21ba439780ab256a3b14225831c83f706fc6e1800f1f36059c7c98f99130e002c69381d103b2455c78581eb237e1cb439587310dbe1c5c3de8e2d0006068c283905b20ce3e545c3844b225609346ce82eb0ef5003e7cc800b04ae06fc0078edf1002370c7a081f123a5003e12b81bf1f32261c0fd84e10b6a370c28e870b02ca3d04001800e8b6b095c0df8f9902ce3e4c18c8987082e3e544828f4084af095c7a0451d930e042c36d808084af3e6412b8edf09c2136e2b68ab688db261c59f894712b5095e0f88f99021e121c2b681671f26261c00588011b86019c23684a9089648ec71f8093007a431c12b86db073a136c11b446d821e261c218c7b90dbe02020b3cf99130e002c2188f9b0ada121c7a081671dbe20046e195e922721b940df87bd0f7e41420b3c1f1021e121c2b6898709c2059c785812724fe37ec38981bf0f7a1efc2544167930e11b43df84a90f721c340b3446d837e07444038e3e88633d041ed8f990632261c0058d270ae611b476f82071002370c21484312bd2419c25086db0dc2141c2b387890e5e34dc8218bdd1f2e223c78583d12b12147476285b51c7e016417b446d9f3215cc0878be50f7e11b4785812f040649bc3f281b688db3e642b9810f17ca1efc23687b9180111b64c3846c980312a45f4c4891f3d2f960f68f99130e06fc8df872d0e561c3437491c51c7e074485c8f0a97bb12841dc82032cce3e5a59ad06121c1241608785711b3e1ca43e747bf8016112c22986c71c7d136e15982d705d23e1218ccc0109b63e4c0059043063230bc5f48f991c4e157c28389871b8657a436d878925ce3e5c24f95150acd0c667cd90430cea3d0426d8f93130e002c2b783191f2a41547cb83c1091a1efc6e18043020e01ec59a86db0a0e1e2474f84371f32112c8dd47bf985e061c76f84e1151d136e5f28f9509b63e6c26f8a8e89b730048218c2f17ca3e541ed813f0a762fa47cc8a8f0da6139427184dd1b863b7c08582071e82159c2b9849f17ba24146018f971f3e136c1e187bf201e17fc302876303de437a5f4d043240a) (ReplayFast.packedGroup 6 0x3c2c097926f0af902260b2800f01123e6425880dd02ca003c00380a30a6a059c2fc847c82cb001c7c98003130e002c3638e3f02ca3e5c22881691dbe4f546e18db7218e296c36d84df0f123e6c8778f41040e15320b4c1651f2e122c00580030d8e38fc0038f9308a2261c27291e314b645943cd8dc30a0e417c89f8ec31e1604bc3668bcb0375059600580030d8e38fc1fc800f0ad6261c0b38edf09ca05944cd8f4102d2575c785416993563b120b3c0071f26000c4c393d51b86431c36d879521523e6cab1846882cb000c0038f93001e15ac4c384e523c61e6c82f87cd1d86140c78580d5025e4f7a044c0071f26000c007856b001612143df810501be12a46e187b910024374ab68ede800f003c044852f000e3e540b28f97205e118c2be41658016122c1e181651b86200476f84e51e820d7c1fd41658916000c0058089254e38fc0078987218e296c37284df0f7a3e6c0b285771f3103760b48ede811302247cc90351b86000c8278e3f000e3e540308987218e1b6c385815d025a04bc76f8f0b09ca3b0a044c0071f2a000c4c3800b090a059c3dc87b50dbe02247cb81f31c7e431c6e188011dbe3d0427281ed01b907ce23286c682cf001c7ca8167090a0184007856b03e6370c08584a908960fd20f9c0071f2a1214252800f0ad6261c00588011dbe30647a084e5002207b408782b301ba1ca49c282d70639059e242800300160f2c7cb80890f7205946e1889507d23d0491d8167170d0596007856b02160c9c0b384a88113000c007856b130e437436f95690da6370c8638f4103f638fa003c06100160f240038dc3082e02240c38edf179e2a3a003c0072b3a3e62003c0071c7e05941e481db089e3e5c24e8f9f0c1e46f47ce41db930e431c37287bd0dc21cbc07f8003001e15ac254848709063e6c7cb926f06323c2a003c003130e002c363904f08ca112c7cc8f970906076c6e1810b064e1ee43db86df0f46001c03d41db80c2002c20b808a82cb0f24001800f0ad6261c0058121025a04bc76f8f0b03e6076c71f86c7209e3e641528bcf02ca1c4c3de8327112a370a193c003209e3e6400586c7001e15ac0858046854b261c20b8dc3021610c402341db8792076c20a84131f3a26447cc41db825a3b7c0978f0b03e60484007856b130e2f3c0b2870d0e5a0c6206fc003001e15ac4c387bf2bd2451c8284003801e000c71f82a5130e037c7c981db1f323d040e88f0b03d615ac0df810f043e1cb436f95e91b861cc43de90dd064e0fc47ca86d321c10fc65f49037095211347cb4327930e037c7c981db1f32000c71f8f4103a23c2c0f5800f0ad606fc087821f0e5a1b7caf48dc30e561c5c00585072b520c9a152c98703b63e640018e3f1e82074478581eb001e15ac0df810f043e1cc43de844b1801076e06f8f93000638fc7a081d11e1607ac00781bf0ad6261c0ed8dc30086041caa8821e83b7000c71f81d11e16076402c81bf001e002c0ed8499083602240c38edf0976049c2b58d2708c211bc7cb85791f361424270848d0fbd076e0018e3f03a23c2c0ec800f0a6e349c7ca81db08c212c42378f970af23e6c29484df13d5076e06f8f93077e01b40018e3f1e82074478581eb012a076402c81bf001e002c69380c303b60a8c15092d10af23d8c7c18f9b009e089c85487970d9220043f041db84fe15ac4c3800b1a4e3e14086821f0e5a437439a90a91f360a9424d85791ec612ec14f804f084a3e0c7ce82272369037e0018e3f1e82074478581eb037e003c06f959d03b60a0e81a8dc283b715ac4c38107043e1cb439786df03b6450c7b141dba30211ac6939635053a0a947c28f831336441a06fc0031c7e3d040e88f0b03d606fc007856b130e3e64087821f0e5a1b7c1418f9901be3e542428f41001e15ac4c381bf021e002c0ed40df8016037cb218dc281bf000c71f8f4103a23c2c0f5800f0ad6261c0df8f99021e4742023c44b08ca037c2544003801e06fc2b580471f26000c6e18f4107e23e6412bc0ff130e431c12b86e11f361cbc42b43f187e23c2c7a080031b86003c04e80ff037e15ac4c3800b218e1b7437086e90e5e087cab281ef1f363e4424d83ad07e63e0c70e8f8487e33d040018dc3001e15ac4c38ec50e5a1b7c86340039e82000c7cc800f008e3e4c2da800b037e15ac4c3857d02ae3e5424281db83b60c9e4008ede83b707b43e784e501ba1ca20abc4172399000e00780471f2616d400581bf0ad6261c2108b1f1dbe3d043e7872d0e1a000c7ca83c917aa2f3c5814003808e3e4c58f8edf037e261c007856b0b6a10847a087cf0e561ba4396870d0e5207b4034800b064e024c272816500064854055827f08960fc41e58f970976122c07c87eb05ce24a2023c5b50016011c76f81db02ae11a6785800f0ad6261c86386e10e5e0c667628f4083b7011c76f812d037e002c0ff81d31e82076c22984511f323e5c4ce88011b8644e47cd852121360c5e13c947883b701244c3800b0a3a055e4008dc2808f01240df800f0ad6261c02384e509c23e547cd81571e821f3c39586e90156112c228933b1f2d055e7858049037e261c0ab89190155055e0b0845308a23e647cb83d12b12447c6d34047809206fc4c381570f361bb402391c501563e547cc844b08a23e5c81b850703b63c2c0f9831683b712640df800b2676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11840508433299a3d04066825d1b86041c055425d80a2550c12bd295007103362b780031d5a261c1de83cb07a23e4c7ca84d909be0332128c00b004e38fc0f98f9b08c2125c0018ead130e4d3c81b84491f263e541de92ef1e8107ce23085210406098401a80230b1e426c92880c2804f000c756800b014601147a08101038e094402b8f9b004e3c2c2908203205e26747c984d903e63b7c59e856b077107ce2909563064e06f41b2922517dd009e7a082511f36000c75681c700ae04940f5831d040e068438287bb03e63e4c395902f0e2e009a0d0c72d03410946219825100063ab44c3810103e2071c2b78057043e076c3968f9321ba42a418b42519b8603fc055410580063ab423090550826106420d8f931f3a370c26c81091f0a0bac7b18595155902ae7cb80a100063ab46e1803f00ce261c00580ab1f3215b4243807b0db61b8437287950e161e843e687bd215612a476f844b02ca04147c984d9215213fc7ca90372b12141c2d080df1f3e03ec15993af0a8e001c48f87ea82cb1f743ca84870ada3e5c4c3849d1f2a3e7c26f860f264216a42ff806f0a06180433b8549078a454483e410581563e642b68dc3090e261c0018ead007e01ec37287bd0952112c9a6850707da370c7cc80031d5a261c01f807b0db61f743ca856d090e05947ca842f09be171c03784010a9615241e381fd1809037e0018ead03fe12b47a040ab9b86002c24b80ab097a000c756803f130e112c2308e3f0a3a071c7a040ab8ad6000c7568dc3007e261c03d86db0dc21e543e680ab1f26136485485051f2a0f4488f80de8157370c0018ead007e261c005825d1d123e742098f9509be37847cf408b80063ab401f8987092e12647cb8f9509be580403d405780ae370c1f180031d5a02ac0928f0b1f3201144c3851d0896113c7cb83cb04c23e6c12b8f4080af0f8c02b8f990016465c18c40578146002c7b1805704fe0a1414392cb1f09015e7cc810500063ab402280a90dd643741a18f9d07c6094402b80ab002a002c04584171f2a121480a83fc868709441f1800b207909461a18dc3130e20da055c0031d5a01144c383e30156370c41b827f0a3a112c128834384fe028c005834325960a12055c3e30016590c055844b07c60fa41e5923281573e647ca810500063ab402280ab0de21ef41f8cb871e810fa67cc810500063ab402289871f2e113c05586eb0e0a053c1f1898700063ab40228f991f2e113c28e8dc3020a02ac37887bd0906002c25484eb2446590c7ca43e39f323e4c4c380031d5a47143758705020a13648d9801512fd0d0e6e18f63130e53fc7c2425780063ab40e3857104ad0c9ea0f963d037907ce0018ead038204944c38327236607cc6e141a18016267424b80031d5a1c640d083e31f0a181c166834287c7000c756812503d61c640d18507130e043410f856b092e15bc2b08f9a864f000c75681eb0f8e3e64083873b1f2640bc28387a4863b07ac0018ead024a3b7c18e8dc3020e1a2c39d87191f26068c283902e863b000c0c98edf1d5a04944c390311f2646cc380870b2b7a0c5eb368f9483f704348bb41f39f26076e1e5845d246505a60018ead024a12444c384df0fbe141c8178f9302cf42a4a5b91b2800f001c1e4816720c612842be41679f32059620a831881bf2df47ce4089abd2451c82c400f8132120c2269038800f000c7568f93009a3e6400584d9000e3b7c0918f410afa07b4250873f038e070471f8f0b0406487c2c286bb001d001e7c98f9900063ab426c804d0afa128410380070a6e161434a86bb03c2003e2b485070a424d647cb40078afa3d047c980031d5a13640038199001e281c20e8f9d0d062df450f400f840e000c756800b038e070471f8f0b00a2030490f956308ed001e0018ead130e549c4ac81c11e15000e00180071f26037c76f812d001e3e643df93d51b86076c0b3400f801e037c76f812d00064f540b48dc2801f02247ca8499001e418c0019048801f1b743c680891f2a001c7c98003001e002c20d84b10832370c3638f9d0d06010c71f8165077a0f442028f9708a241bc1f1416581123e5420c8f9d0cfa003c34184b101be3b7c09680071f26000c69381650c9a191c4cf8f6301aa165456a416581123e540058003001e12c43638e3f08323e7433e86e10e5e126406f8edf0ad6261c7a08ec51e1648640b291db0ce60cba0b2c0df1dbe003c6fe812d03fe570400192190afe1a5418b40df81123e540038f930006003c2b589870016059401a812f1e1607cc6e1804301be3e6421c86db0dc21c2c3978ec3179e12c43638f411d8a38fa06fc1f31b86001c7c98be901bd07ce0b280891f2a07cc7cc81fb083a0c664c88f9c83f702247ca800f0afa12848f041f382ca00d4044902d1f2905960b0800302ca3c2c0f987e31b85035e06b8f9c83e73d040038f930006003c2b5898700ee03740cb86e10e5e3b148508e3e82d3000c4c390c702cf589c71f416582ca05840448f950006003c005857d02ce065c0ac416780a6561a0b2c09d02c201a40448f95000e3e4c001800b0942080c93786cd01f63e5c28382b3013205647a0819703da014c045841b1f32120c08789ae81bb010c71640898006022471f80dd08da3b7a06ec1650016000c0448e3f291617f40078535000e3e4c4c384e5151e12c47cc8475166a) (ReplayFast.packedGroup 6 0x3e440f780071f2e02640018ead058e00247c980ab1c7e011408080270506035e03380d68157015c7c882c703de001c7cb809900063ab40558dc300ce00fc08380d7a13e38b2055c0091f26015c7c882c71f36002c69381571f2a01b40558f9909364604827846b08420dac18f8579097102ae0f780071f2e02644c3800b021e15cc77f90b10f7a011e0df80472475002602b8f91058e07bc0038f970132000c75684d90152370c0558069001201b476f8f9501ae11347cc841b1205035e0038f970782000c756804d130e0f843c587910f121c1c21b814f0a0e06fc0e0941f1e1503362288f008157001c7cb809900ae3e440f782c70152370c0018ead09b202ac0878101021a3e6471f8f8527b23e74066878b0f2a58c47ca841b207e51ac7b140cd800e3e5c1e080031d5a136402692ed07c2165422582eb1ec502ae0038f97013207bc16380a91b860f040018ead09b201344c387990dea48f4382878f21c61ca41f0844b08a238fc028921d2a8606fc13f81fb23663e1400992d1105a3e0a054c067020e427c06e40579f36001c7cb80031d5a002c10480570936161c7c180a91f26013426c83c10156370c033810701ba1b6c36e86df0f121e341f084511c7e026c7cf8131266a07ac0f685071e163b7c1c681bc81573e7c0018ead01523e4c0268f9b0412002c02b849b0b0e3e0c0038f97058202ac1f9809d01363c2c0ee8e911c7e210c22887368157001c7cb8f831f26002c7c280ab084a43447b1929f0e961e9c8b7879c81573e143088f9c8153015c141810700063ab401f8f9b0412002c02b849b0b0e3e0c71686dd0dd202ac71f81c70152387413f8f85059a482a055c6dd214e1b6c3a186df020e000c756803f00ce0824005849b0b0e3e0c1b6898701364604827824b07e609fc0df8f9f05663e14416813104d64a7c00981eb0299015e0038f9700063ab44c3800b1f32009c08785731c7e3e7c02b8dc3007e02247168f930db61b94309805d0e861ef47c2804701864b44175827f1f063d8c113882c80af009c71f8f991f36001c7cb80031d5a02ac7ca80571f26113410f80cc80af3e647cf860f1f3a108c02b40cd889a26fa02bc02700ad02ae005809b1f3e082425080fb059a125202bc7ad1c7d009e0018ead038e015a003c0271c7e02ac0288105000e3e4c232841707dd001e00381bf020a0f4424e80cd1e16035c7cd81f700063ab409280271c7e261c8d987010e2a068c283844908c23e6439f8f40800f04140138e3f0156014406b8f9b019a3c2c0018ead130e002c060846108ca3e647c9856d09b204e42828675000e05944c7413980063ab409289870f92429c0b291b2820b009c71f80ab00a2035c7cd80031d5a002c7ca84df020a0304225846108ca3e647c990e12bea26fa082c0d71f363e5426f80ab00063ab40668f0b024a261c0df81671f26076c7cc856d151e108c7ce90150b7e15f462b40ab81ae3e6c0668f0b004e38fc219800b1b8602ac12881091f323e1424b8461020a0bac7ca8139037e57dc0b4413989be000c7568987209e03547c984d90a0242a206bc0031d5a03347858125004e38fc09c846108ca3e647c980d71b86042c0b2870281af04e40138e3f08ca3e4c2308f990896000c75680d71f2a26fc3c787b907e1035e09c80271c7e054405e80031d5a11947c984d9009a112c0668f0b024a261c06b8f63034246cc5038709083a1e4c7ce859507cd06860018ead02cb07047a040d78272009c71f8151017a11847cc800b21ca448c06b41518006009c71f813908ca3e4c0058ead019a3c2c092844b08c23e640a88165017d05460018ead09b201344c3805100b6370c7b195e90dba1e3485383e729f6054209cc0031d5a127c0668f0b004e38fc09c802300a211246e185070f4a3d0209cc1391f26009c71f800b018205960df8f4100063ab40668f0b024a261c8d9870503d61cfc7cc81a1040e0c7209cc0271c7e01741e583f4819b009c71f80a1001603347cd849f0a42080c07d8165037e49bc0dc8033003e04e406080bf2496119c1378363059a1dea0b2c1f31f32009c71f80cd1f36127c290934f1f26000c75684d9009a059476f8f410ae63a520b2c0cd1f36080c290849f004e38fc050800b2ac604cc0de81652a420e34a544165804e38fc0668f9b0a4206f4099849f0406002c05080fb00a20594233827917f5087e3c787b9170d05960138e3f00a203347cd8521037a04cc05084552a8503360f98f99004e38fc21980031d5a261c2b6825104c23d040f880cd021e087c396870d21563b7c0ff813302ca3e4c23280a104b90596087856d130e07c410f872d0f961c1439480a10866000c756800b0f7600240068165072e08da130c0271c7e10cc0f98f9904a201442b684870142000c756800b037e487422584651f26013426c826109521ee486e870d0f1e42a485583e11f2a3b7c1de849d2432217417b832e84c307cc7cc810f1e8109466e1810b015507ce0138e3f0866002c23081f31f3609440df921d1b8602ac0838f4084a30944291800b004e38fc0f98f9b08c20984a8d921d209e3d046e191391f250986128851b0006002c0138e3f03e63e6c230849708663ab4130921d01824f8c827944f1b8602ac00f8f9301aa04240da84d9143e3e141b185fb28564b7a130c2510016009c71f81f31f36)) (q (ReplayFast.packedGroup 6 0x5245859097181a3022018c02915d60cd401891df071614e41b48b1d2202425c40c813f16ee079c1b680b30766456c86d8c3105c9022e3b6806e811309dc548836311060db402b40778bda26ca037c53906d602f42e5834480bb197c3fb85ae80af2df402b40598a6a50aa02bc833220220843c38dde808f105484e401785b2296200ac5ed0c59003e00a800f008a011c52f8813149100560238045001e13b4523881314b9003e12682e31fee003c79f93f9008a011c02e85db001e3fdc2eb824d12620e9c3c0881b220219dc3128b7509ae015ca4891e70be2282458e400f9fee0b8c007833d12ee06040c2817b1d5e37148678ee0801f01742ed85d70b423fdc0238045049a0b8c037808b001e36fc02c8e2d0db61b743ca90b70f1a005476b831503120c447b08ea51eda0b0c12c801725da3dbc20f84151ee620747b840159c5a1b743c686db0e1643cc204912d002a3dc4276841507ca3dba02cc043007e3dbc752841f082a06247b98f710eee3b5a007c931001e293c1218a64801f022c2d0800f03220c541888059020e38b412d86dd0dc21b947558f870f1a1cbc3de81ef00ee3e3420f84191f124b8c7c5407782e209342528573237e135c0df81c11d1e015c2be80d5141214ec044405982e209346d08dc11b8e08940f782c304b21ce439e87410f1a1cbc3de805900ee373c2b991bf09ae06fc02b857d0b0a035429d86bb0113112c51c9011095101de20f84191b924b8c6e540599b42043c6e7841f00ee3722007c00f01fa043c08081070436373c6cc84d700b212c4061400f8116062400780891ba238b436d870b1f8a102477340898b4216e46e8825b1f1d003e045818902e216840448da903da3fc46e584151b9207b40348171049a10642dc84071b9e37042b98489058a135c00789db00ae15f42c28dcd1b621aec21d4089831205c42d08e2d04b61b6c36f870b011202ac04e84190b72349476e8f8d225a182c4fd40ab892610247ff8ee2813b38b436e878d0db61c2c7e08ee5225a43cc27692b881131c2c2d0825b00ce062420f841501123e2c7e18ee5061e07b489690f31f7e003448040898f2a1684044408b8b4209347b58dc50082041c716825b0db6000c3ca85b91f7a3ecc044cb7b264101be02e85db0bae16847fb824d05c6108c212841d00de3dac7d88fb71f66013c7fe905d077e395c3cb91b92a8501be02e85db08463fdc171818d031601bc7438ee300ef1364556406f85c601742ed841d1fee062c969818d084a108c2eb85a1049a01bc0b187130f3e01dc04580891261022e7b78f7320ba3dc2044c1630e1a07b47fb804727f2293c44e8c1d1c8e3a6c98d927880ef35046a5905d1a8901be7588eb31d6a0d7c82e405d9fee011c02282e31aa230744e140578a6a14dc06a404796fa011652982e3258e0934a4180451a262c6c94793f90d1a0a2c50d8a8b0f0e1d5c3b4826514fa3a6c9ce8291060e0bd41b681c706ae0d944ec404595aa0b8c12692c72906344c58d88a314d1009e7ac8f5c8017014c0c6815a8013258c74d8968800f03944dd40039e8201140138e3f008e000c0338f2c800700240228f990ae2043c0038f97091a07c404c80031d5a261c03b87990dea42c438690e3037e0704785806f00ae3e4c00480031d5a0f2400590ab1dbd002e0058045004e38fc02b8f9300ba02fc13f809b0266507c90c803904e60cfc1a98223222a3e0a037cf95000e3e5c1e190dd008a3e64065806e80ef01dc7c28f9f056601140138e3f00ae3e4c02e800b1a4e0b1c1608f911f064b4414b847308e20ea41734077808a221a02bc047008a009c71f80091f3215c40038f97130e02247964047801201147cc8571021e001c7cb848d00063ab40238f93009a0f0422684a90f721e3caae4047808e3e5402280271c7e00247cc857103e2000c756800b082e370c05582a500ad011e02280271c7e00247cc8571021e07c40038f97130e002c1e180771f26137c037879b21ba1cbc3dc8047237d01de0038f97078600240228f990ae2043c246844d09521ee406590dd00dd015e0df923a808b01dc0038f9700ae3e4c004848d03e202640018ead0152370c0458f0b019a011404e8a8e819b001c7cb809900ae3e4c004848d03e201dc0548dc300063ab426c83c1130e106c3bc8f94813b07fc29d80071a4e137c7ca84992386103c1e992a1288a2fd41d7408b824a070428487bb272a428a03bc0090016027403b8dc30116032c7508f948197137c004408b8836033203bc09d0566002404580770196033626f8f948197000c756800b093210647ce90ab0cfa3b7c06580fa80ef015c03b81048197001c7cb81ff2aea037a04ec0cb013a03346e141059f26000c7568987033213644cb40cd80063ab402b8f93009a00244c3807b0dc21f342b792ac813b001c7cb80571f260f0400480031d5a261c547841b25de3e52045d05f0dc2000c9108eac80af00240018ead00ae3b7c045936b20be1b8481a92211b85022e27389bc80af015c81a8dc3019a3c2c04e81ff020e019c0038f97001212340f88099130e002c2b7808b072e0d82066cdc300063ab40038f97001214243d240ab807e38b487a912680af000c75681bf038e413c71f4009800e3e5c004848f1f3d01160018ead09b2001c7cb89871dbe064c091935b019a38fa004cf9f00ae) (ReplayFast.packedGroup 6 0x209c3b588290f62085493686a50bfe1c94034812125fa1f141b886d1037e0cfc05280a7043a035c0098129025605a426e81b5243236d48158f30836b3bc48158dac82d313a4611863882571a142a086050bfe199431b82f109d24be4379880282531334179812a824306fc19f8121014e070c79b92191dea004e37d90c90e92004c094826906990486225845b1cf602a490e8ddc80d3112c0df833f25ca2f7c0348567093e128409081c308b60f6c05492f91cde48746ed4121824205a490c8f3317563cba0b4cef317563bba090c4e521923cbc09081b480d3112c101820702d23b24034962d219207340098129014e37d20b4c1bf0382070c4ed8e8b0d8e381a0afc02d089617bc25380e90c0a180c2b586a502be157c972850702d2084c10a820d038e159c101820719f2276c67541c7893e12846bf8d75013201b41e1902082d31a942b5815f005a112c97284a71a15057e016844b0bde129c07486050c0617fc2a08d891a1a15ac1098215041a057c24c84971af2360c1e1809921bd057e25e92df0236045c6a68c9f196a019c86386df269103a62a086650d4a15ac36c8d9325ca3632016c25d038e06fc130826b005a05a4074826f211e2f1a074c5f90d4a15ac298844317a6170c1f5864918e64954074833102be13ac5db4169805a097434286ad09d620e44ff8c44805b05a40e391fb04c209ac2e9866b038e00b42c585410d4a1a142b5855f04e60674aa986a90fb641fc3ba93c5255e406c13282cf069a188c413867b0c16183430486c11f8e47f480142738ba619ac279904b0cf61b0419c899484d709842a0866504d62a5432985ed043e435c1b8908f175109be32985ed043e13ac61d426b84c219640e385f90d4a15ac29884430b861924325864324aa2f7c820847a84c3071c12e84f115b2162c2a086650d4a15ac8fd855f04c220e4279876304d6194c2f6821f158d09ae1b681bf067e31b44e08b9f033a19cc19a8f271abe06ec8a7832c84c313c434287d313fe554c636425d838e13c42ff94b10c5e20e43e9955309e613ac623833f18721a942b585c31352192432192550676424c7688ef91769071e130908f038e0974130826b0d5a2ec42e9858d09e6264a135c685107221044ff878722fa2eba0e3c1c702d22e92130c4f109d6305212ec62f09d63042128c58918ed090e33590fe84830dac070415596fa19da045c6570b62286c34682d5047e1dd4a9c82a8802b134c0a28147139100264b7800912f613b44b84009801225dc5a6896f12da17cc4b28659002a090c4bc858910a6165c34286870d1218c4b0f897d12e6259c988853306ca1ae407080aa802b19b46f48240801300244bd897716fa022c4b784d90029022e4bb800912f625945be85ed16310026045896912ca25dc3298659001225d429a86bf02aa25f434282511b2e259c1b8834712aa28d49cd425182aa25f4342800912ea1afc32c896512ee194c4b180ab0bea286c368896720f2408cb0f830680130554045896912ca25dc4be868500122554128814d12c50946045800904a2255212cd19f074509464be868512d225dc32985ed28960db41b88b4112cd00264bb85ed12fa1a14045896912ca25dc32986d10dfe41e40ef825112ce0d94004919f070500264b4896512ee194c4b180ab0012401ca32830084a31a144b2837114360e0c05541558cb225944bb86b904a2408c62e896712c602ac0aa425192ca25dc4aa825112ce1a2417785ed12ca58444b7425192ca25dc12882590d0e18c44b98a2923f6258c628897884b325944bb87b30b8e228c11f8395015509462f689768117022c67b897c82ab17d450d408b82aa25ec4bb808b12c602ac2fa896506460942045c15512f6057c4b983670bfa022c4aa805912de587c4ba84c70a7e259419189f712cd05564bb8b7d19ee2bec4be408b92ca25dc0aa897b16fa022c4098962811705544bd802912ce2df44b2838512fa44049849097103208fc09f808a84a3286c4b34243848253d40cc424192ea25bc275897081e313242a1910f26e620e43f787d301e2383a11bc1752ab50276986809c846717ec81341fb8c8607ea074c03301d108061008da4845719248d3421f8d0e30da10dc5c914a907ee31e89e083ef0c2c57341f38be2496a0edc58f21490666549819903b64df44b541db951a13bc54741c7a11e06620d1c5ef034319444da419997c62a620b4c21723ad059e5be910082cb067495e927082c70e345a041578bda2c5a0a8c6870d1a1dd48c5952d24e215141158744829f1a543498bd0829b05342fa824505b20a4432b8233060e071ca69414d848a17d49fb4139a00a443408e91fd0c0e51e2098c5ff0b9a4aea091cb2f1d0504362258240820b49e4252958e81bf14d46cb40cd82920dfa065c2f515ed030e5768b2106e22bd205fd01516c902ee91a8ad68167520c68a40ab934225da04ec381247d0226291900c80af4c7474d40318bda02742f6803100ae249459d8bff0a6a154a02bc5ed00622cec5ff84ed0a6a24d42a94031806217b40448bb51892015c1b68b411da102260558b7d0bda00c45de8b3b17fe3b3c27680bb22022d7c5138897011102ae5be85ed006201dc9488153177a3b3c276859d011302245c9409d967630345ff40318be217b45718b0500ee19d42f5800f23be00a4575803113ca))) (q (q (ReplayFast.packedGroup 6 0x14cc00080b117be03bc324950702a6177c12b40ef81622f7c07386590a6617ec0d681a900020dac048809302a2541c223815318c2095c13a8039053e014c03082f1023a048c335901b0c9e0c2c6cd8e611c5638040bc80ef10b1048e2fd95892c26048a14fc53321e1048e09184290bb1095e1b582af2212079a0a9c53306d6079c0a9929513d105461b58001035217ec71985330122026404980970a46393c7338e7704ea272c078825702a21fc212bc0990126138470240f191e624e41b888e481630244000853301e20dac058815182a6079a078c1ad04ae17ec0d68c73166d02c60d6853300020dac0f391090bf60ac411982e880030dac32c80b10d720c1400080bd01e2025404b829d02a2242c473929b11a5054604a80990d0e0544920429d812a025c48388e1253623320a8c6530fb20544a4388ca82a31f6c3ba87d90ca60a34a4388de81e3000404a809911d224fc46a828d0ee61f64920892281a30a3446c40cf91b60a3446340b1817a09fc06380cf01a2034c04a8099012e02c40788001053a23e4486893b14ee17bc93881510ee61884927429d812a0264049809706be1ea4930838111dd03c64a680f11229000600093468163000405e853301620d1c05e8095012e100c164829f07063c5c795829d052e0b44a9e85828707025404b84a7122a237c938877510821ab4484429f817a0a7c253891506e2237a14fc36b0cb2025404b8f17053e0a5c9b68f1f1e76184479286791e710d1e857870f2a550b2604a809711de236c2f789b9118d02c600080b7017a196448685ef080614cc4a680b10d0a23e40488095012e29dc93887751082541445084470b16160404a809704ea33c434640b191f2024404a809919ea14ac29484d1099e14ec141918b14ed00061a38691016200040d680b718e61782000c0b1068e1ae40e880bd04fe06fc04a80990126025c16481bd00020d7c3d4926111de24541c0c8df12164204938435f812a025c3b5831911ea250c93888e686331dac83f80950132025c934851124ce23b2000c0c70002033c06880d3012a026447c890d129a24ec53b85ef02a219546848ce9167a334a164c0b1068e1a4405b81ab18e60b22078c0950132024c4a1893924c21f5c88e40b181620d1c35c92c5016e1964078852313d219b411840f186be0d1c35c80b1017a02640499407070203c448a895103b34984329831881e3025407888fb11d224fc499837129c103c614e80f12bb22282078c23f0cc6025404b81d901e21504477911111bd0e0605b809106ef06ac22a40f18132024c2c4902907be245c078891c86bf0d1c35c80b1053a4b1434880b7017a09fc06380cf01a2034c04a88f9121a25340ab89450ca60d7c49d815114ee556445080f1125d0d7ea668bfa81630d1c34880b1069b02dc0d5827717f502c604883470d724b140e880b1016e02f41b58199069a42bc348803503b6111c1e5909b037a0d7c14b84270cf2064c095842886bf443461f434d869a30fc94a89e9200a11221a6c1d7016e0dac32c82750bbe00e480b840c868f075c32c82408407031435141cdab2207320ecc93311ca242448b83df1449074e7228e810b5639c20e6c33b018a0d340e685370d7e542c1b2835f095e15fc0ec81d304060ddc1a384250cf61ecc2b486430a4217821bbc1331bcd076629b86bf0afe0d94a7a837703b2550c93b801f068e081c6f34347832227e41a3896486ef228404a8093012e384c35a8e111c4a16ac2d28e1b0832388a1b0c6a711860b6447f435f8a6e563a1a6c6bf2012073643f81cd26fa0d941a3888d028e0c7c46e43478126025c428884d109e0d1614683438ee2077c0f9434183e653949ce433ba11e229a0e6c0c52a15051604a809324b207340a28964866349043e89258865f496446b432d8bf609dc5a44327a482249a191c28d11ad0c7e3b7828c863b025404c92412016245a091c8a10126048c18e8e410b463922091c8a10126048a18ec0930b4a169c73a43198f624bea18bd55911410c16062936c85f707ac0f88f2685ef19d400742f38b0609c4058855d0ab50bc61b585330b062fe44f442eb81f2306a173cb5709de2d8a167ccd51992184c66e42c1870e0e22052c0a514c50ace04f80a10bc90a9650a8bb3042e3092148c88313be0d6a142d12f05610a0e01c82fb2b9d06d66de81b484e742141778a7c84df018c02a842884d700540554269a24a0eea130cccd0d45097686a920e843f08b4952421d9c1213947384215883a4ed2109d1cb0942476c2e98830841b05640e3d19918bd06d66d781851da905a62a886330761057e4fc8008825746648d482b082534fbc88441218bda0c12074c67101af0e4435840a5a1fa29da034c6bb167100b687d8a768027150433286a50d0a15ac016844b0bde129c07485ff0c0618140af821f21ae4bf44138829211213ac27983770f8a1dac39287b1042a49b4034801303360d040e189db02d2498426184cb0866029421e40138a8200b42f784a70ad6199422580e90c061814342815f21ae42242798377104e1dac41487b1042a49b435285ff0e4a01a409092fd0f8a13ac10f81bf067e004c930845b039a10cc05492f9078258b427481b5087a130c90c80a58f4e14b448d86fc8027150401685ef094e15ac332844b01d2180c302868502be435c84484f306ee) (ReplayFast.packedGroup 6 0x38a48228dfb1ca50016000824d004e0d9417a83570002006c03983110672024c04b80b91bfe38d40498005012e38a40b980aa81730ce48cc815e80e70bd41b28bf10cda196404c8093012e3e9c725933f208a3eac07780b90eb201ca077c09701323e9c0498e4b043a01ce0a988988037009c1b2865901de009c0008a23110a1964336807300360db419c887b10fe22644248889115a195c10c85f71be502c6049809710f621fc147889c80370bd41b28091012a026429981af1e460d7413d85df0df2006a013c123004e02c40008095012e22040788339115a49c41b8876d0efe2264845884881e3025404c80971e463e9ca1a8fc906e203da013c0b1004e14ec000812301e20542091c0011166236c04a8097040503c644c80f1024620e444086ad1125048e04980970e9e07ca078c0b11159009e0588001024602c400080f7012e009c0788f4502ee236c10c884f034f0ce47d54177800202c4078809702a202540bb86652222080a0bbc8f301620004078815106e205da0a8c095012e22cc45888c32222199445c40f1816200040788151034e22f42a088b8834f000405880f102a2069c53b854111c9069e05880010246000405880f102a214fc04a809706961dc43d7817711ea110c93688ee82ef025404b834b0ee2077c04981f282a30254049809711fe230c0a888ec81e302c400080f1115a150409141539e863ea20a8c343069503de049809711fe230c476834511b1009e05880f700021ad42ef802702a2048c0a98177034e06f445095891f41069ea3d88a124fa3e820bbc1d50bba19640eb86a30cf23d4c2b98fe482a70004013815101263a0473d861305c639720a8c0270bbe177407b8497215e024c74080010d6a06a485e8e5d0c2239fc0a884b702a612fa0a8c093037a10640e988a0804f177c00086b501ee02c40a8802702ee069c0d4c0010162048c0d48f69280e06f445085ff128606b44a841bd8cd64ffa0d3c4970bbe1ad432c93cb034e19ac2de85d320ae08ea0d3c5df286a0a7c2e181bd034e5624100429fa796177c32c8bef0cda0d520bbc02702a2000407b82e3000202c409194350ada024c72d83611cd1009e0a885df0bba000407b80b10cb207540eb90af0d46048c170856f02ee15b47a4829f0cf21844013429f83a254840c995430b8606f20bbc1d10ada3a8c7a4825702ee549c7424257909a0b64428415381ca170ca16415181260004058812302a232f465c8153094a095c2a088b90c3a23ca12bc8ff0c3a230a0a9c0930ada39f20a8c0010162048c857856f1eb503de07b8001012a024c2ee85df02a2388479e90af1e6e0b843098f2082a3054c0a8421d88c249da0a9c095012642bc706856f02a5054604a815102a615bc782415381620004091415181ee177c00080b1024615c4253815302a223fc477853f0b8623d20a9c8b51186170c29f88ba82a3024c04b834081ef02c400080950126025c83a8f19215e3c5c2b680f682470254049809701ef23e44a68a77117a0d0c93840b1a8aa03dc0588001012a025c0a881531df6025c04a8f11012a025c17181231e1d080e46385f11371054e058800101ee054404b80951e36054c06285e282a7025404b858b0b222284ac48f130b56548c7844151a94e19a432c874d041238f4acf40f781620ee4a2a40b18d72000432c80b101ee1d3400080950132025c78a82d1018a08f2091c39f110903de0ea81d7040502c63a686690126026404b8e4f066e1964acf85bb28a900060a994550246000407b83370126026404b8e4f02a202c47339513075902c604c80f70126000473c80b102a2054c0d38e76835b0c643af41238162054400080f702a65154049809901f20cdca198e670132024c73b81a71cf103de0a880b10cb2048c07c80f7294e0e6c10e81ad25524f2c2ef94748247048c10ec00120ea054c0a8836b28aa087488c9178843b024c00080971caa054ca2a8e5302a202c40d38e4c824719b40a981510162515432c812324ca06b495493cb22d106b60a9945502a202c400080950126388471281a71c2d048e0a9815128aa00041b58095012606b429c8dbb043a388471281e51c2e1a9c09f8122843b0dac9e29295000202440d293b10072017c5a741ad82a651540a880b100021964049903708923fe401a81ad037a549410080f1043a03c404981a71cea139c7054201812639ac7328e0309ce24bc49c853f125906b60a9945502a202c400080950126388471281a71c2e0c2470a41a78d4e03c44a6853d1285054e058815304121d342af41538162054400094cb20a6196419b909b255233cc019864f0ac2024c04c80f90942162c0a988a082a302c400081510cb6211c0d385650359069e04a8093012e069c94141ad800202540498097250600040df80c7001a024c04b8b4106a6394c72583111c5237ec6ff415184ee05440008093012e0ce472541518162000432c81ad02a219a4a538ff904ee2d041a8907482a306b40a880b100021964049809704ae2d0413b90751ca6080414f866d1ff10a7e0008093000a025c24b8e511c5215c45558859028e298a12bc0950126025c9629282835b00040498099012e09dc72741539cda098c7214151800216dc94a92388163100c058412391da0c7c46c40b186d6196405880ef8d720c12058c53300020dac0f185fb035a)) (q (ReplayFast.packedGroup 6 0x49ca013c76d0e3e0254049828d004d024646a828d11d101ce3e9876d012a026400d8091051a01ca048c7d30eda2384146801a80e74904473401b812a026400d4027a4b22192006c005103200343b68029004e01668ee88c4804f0a34440400d90321db446a828d005223a2002c8c7001a22cc2f88093012e001440c874f282100360068001086a2d0447f836d106617fc18b400d800a20643b680ce800b00045be86770cc223ca000c001067623c419d8001000a214427788f2800b0cec000800526fa23e447884eb11e50006006800110f5006e46992411199000600080050126025c16c81f30eaa077c3928783248a0e9c108889926fa2122000c00110bd0036013800d00020cec04a80990126006c46988c710c6298c46684c7042e290a00dc059004e001400d800d0676283c048814900e60c7c4734091923a2aac478831d0fa24912039c0950132024c1984059803600140068001012a0264437886b24821f6c3ba828d141e2192013c0950132016438e907f0ed6009c00d800d11a60a3421a88e680b30164000833b012a024c4338091118d016600080950126016403981cb028a084442a407390d62114277886c80b34df40024027a482144426489168037003400080950132024c00d894310ee24ac92087db0e4e034200dc01b00b2009c0068aab1276025404c809324821f6c393925914c50166013800d0676025404c809300b223d403992410fb61c9c92c88c680e70cec4784059800a009c0069407018e031448b8005018e031404a8099012e195492084c70fb641fc0b2872700e6480402c40c7800a17ec35f800d012a024c48e80c70a6a242c2f7927b11a5031e00680050cb2497447388d302920c7a062c095013213240498a43042202e69be800880b317ec00280950126016405c9259119502e62fd800500b2241a039c36311c9009e000801b10e20034000886f00e61f640134073812a0264289886c804f0004002937d108a0cec43387730ece1e1401382f516820504431836d047e535c1d1401b801a0014000833b012a026404b856b0036219c43b886f018e49a429f87db0f0e1dd401382f5018a09dc92583d706da069c845884480370cec00680950132024c00d894311fe085c52184c91271006e006833b0036491438e87250f0a0d7c10b82588037003419d80950132024c46388f524d21f6c3938090801b003405c801b129a24ac2758938803701cc00688ed06c6006c00240b980e6224405c843514ed02e603980d3018a001435c865906c64974a4a8517288d01ce006800100e621dc448887110d60004275886c80e701cc04a80930172224453180f7155502e60068095012624ac05c87730e4a034692c88d881730034068407380e6491438e876b051a233427588ce80e7000419d8095012602e4433400d80020cec03980ef10ce003451488db002623ca006c0ef067601cc34288ef24da17bc3d7800c81ef479414640ef812a025c03980ef248a1c743b592710e461ebc39386850132024c93080f1121e28a447440f18ca64e6a077c0730d0a000404c809301de28a443481d910e503be00080f100e5031e0008363018e03bc078c865004e21b43ba907281df025404b92450e3a1dac93880d391ca13ac47040c780020cec04a8093018e219a039c5fb000a1964000833b012a024c039886711f21afc297925d018f236c05cc8c7051a1dcc3928091a4b223c2039c5fb0d0a001403983631452024448689450be6194c04c80930dfe1ebc22c83df15550246297942a80e7220400080950126025c93887730e4a01cc048887124b22aaa048c00110be025404b92710ee61c941b880050126072492c937d10a901ce04a809724e21dd442095051142001444c94f51191009e000833b012a025c432927110cd006e29780c5285500361fb88c6800b003419d88fd000221d40498097000a23042f881f30eaa077c3929245129222444a989270d0a4a02002c01b000a17b44a74005801a026404980050e461c7439387af0ed61a34191868511d6254c5148891122649844a44005800221d404a80930009006e32b88d6801b2504493800110ea0254049832f012a026438e907f064d001619789268003229c19d81cd0036009c32c866d05ea00140488001267e02e2000c005004e031c1a9888500020264049800d1cce38c404c809300e500360028027018e0d4c062800d04f2006c442800106ca196404c81d70d461ae40a7940701de0ce406940ef9f923d3c1cf8fb481a745c4069889909f22232069c097109a02ac12b89830515031e0068005004e0bd406380d3012a0264aab80ef1d2e0cdc7918339061e0c4489591991e1a3b1c78394fd1b6503be0488659004e0bd4336933f0036001405cc5df26250246062800d004e001413c82f50cda006c00083650cb2024404a80990126007c01a81ab0daa52541c780b90c9203bc19c8f231c2a08747948f2505c2184c78e40ef8abe06ac04880950132528c349853901de3fe407d8e97066e3cd408987511b6605fc78140ef8356007c073934503b902e600f809106ca00d436a81ab05ea19b432c8095013251dc09e85df06223c8a058c66d06724682006c001001901ce1cf82e31cb1003609f80b0800b009c17a801b00020d940df80c7001a024c04b835d17e2510c1ab80730622001414a93191bfe) (q (ReplayFast.packedGroup 6 0x1964ad94111862a337a081c37122d503b62fa8c5481af541451a8840816f02dc17a837724d503261b88a6c80d3040c14382da805b03b4556806901922e440aa88190ec201a407680d7005a551c27b8a3281db035c016806902aa20643b080c901da2aac53b954713a903b60aa881923ba13dc53880c999ee19d406440d780d2302a016ccf70cea00b4064c435001d00b60648155103e1b5c40c8b7d005a035c0768b2502222e2a076c7610d1227fc5aa8a0b21f9035e0aa881916fa19440d086890ffe27fc2f88b04805b00b40348c06805b03240aa88190eda1d84034802d047e035c27b8b1514ee003405240d782aa20648c68b90805b055440c876100590326064806917221a240aa88190ca21ffc27b8156819301a40aa881f0dae20643b08b7d1556035c34386890c622e244718b2517020c048b0823f05aa06841b582ab05e6032206bc155103219443ff85ef0bda3042016c4f70059033e2f681cc80d301a406b836b25ea10d41cc8891019e0f7206bccf705ed01a6034803102aa224440c86510d4a1ffc343809280d3035c03480e91122035411f8b7d02aa206456e81de81d31aec07440d78d7619c406b80690262035411f86510ec20c040b386310ffd01a635d88910cea19c45be8155073220643b0843500d2035411f81e307ba039c07680e50d664b8429d8201060243ec0f982ed11160f64aaf80852992175c217420181aa08fc3e981df0bde27b45918b450a1a2d1a076c89116fa055440c843500d2078c07641f381aa08fc3b090fb1319078e06a823f1222077a076c06901aa08fc0aa88190ec20f7407684b503c604fc18388aa83c701a41ee80ed096a26640738aa517ad03b61ee80e7112201a494a80d50d7619c42fd8675006e093c9c3844900aa489c2eb80ec80d3420c1ee84b300d1077e32887ff015247c20eec537048107665848bc881db2ff407641cd8ca207320ebc1e313ea079a0e6d10302a9059e56e90fb085500b60168a62826320640aa41118bda580c506862c80bb17fc35285c90b1217b40e6805d107604c487c8833103e445c3fd86d721ee16b4a0984850222059a0eac24501dd074e0aa881916fa19443ff93f10b6505560aa8981039a055432f86610cea17b40e98b6103aa055433081cd0cbe2d8467b88d10c5219d43288b27001e302c1ee83991122509c23c80cf13e214ec53f41d599ee556400741d38bda2df40aa86610c56189431381d30606576c57841d38ed203c20e6cb7d220205543308abe83972f645bc41a193de2e2a054c1a10c4a18c48754001800202a20e4c001216106f600092f8836f000436741ad800236aa0d4c001041d069e0008de483470004480418f80021bda0bbc0012755059e00092d68033000400c416580021b220a9c0010df9054600087ea829f00043cc414580021b2a0a0c0012189048e6d1818f001101d6ad880748227155c22040f7a11e175a077c5f51145034e3528092818f423c54240c598a630f42778008812b30e451681492345024e564809501260314063847926c103462e79602819f03940738644818f1a2421a8a74818b30e42768c4e81332a741ef8aa881272b240498ac6812b2b245308093158e2b0c2f68be12309024e53080950125025e63594f518c9025604b86691552051c27c8ac129ea55dc56285c715861d942f68be1086a29d434482ef0129025e8218339001102564299611153a31744e9409397b6226c9be8a8f09d62fca048d4b9149502362f8821729a501ce906815880df01bc8cc83670a2a02346f182b080df4004004807300de0b7c8c88065216a014c9478091012a051c0499291002902567538eb70b2a2b542cf84fd09f612c4555409181223aec3078ec0812300240a380910127167c55840918bfa2d4c00a406f80e60d9c6f1812b023601ba039c0091eaa024416f811b00e63eea048d0b500a6060475f40739fde3f9a037c06f1ce63ef2037c60f259101666378a68804f06e40db801f0521006eb088ae92515003609f806e800b195434640018002001440c81550cc2224a002c01b000a0004013843502ce00340aa4027800a1db400081550cc2233c14688e4803722343d5874f012e0314067400d8cc224e2002c76d001a025c00d8907018e2384514801b001a025c4108787123a23343e98761012a0264002823f060218dc288401b801a025c41087870fa61d8438f80950132024c9208073047e0344013801b24b20c1c505886e804f08fc51480591452110c3b687610fde00041808027012218d490b8b7d0b35034604c80950fa649043b6871f0126242c465828d24b2237c201886880e7026404a87d324821db4000807301aa242c20188df051a232a039c0d1000b0014407807281a300141ce84431452016401380bd215a0dac15f823323f9016602c88d4812f2234068874f0126025c069901910fd034e45a88af013202543e9924111761db438f8093051a49644588a2310c103463a780cf800a024c04b80d0801b1d3c0028093012e003406780d183e622fa067c099012a1f4c491924108961db4068823f019d034600080d5127e100c04840cf91aa00045be8761060218c40d1400d8f560314225800116fa0034466892b10260a7421a88b6801b00045be8ff4800b0004006815500021974330800519ee24e2063c28d1199031604c80930be6) (ReplayFast.packedGroup 6 0x1bc2e3863d0c7616f400395c519ba18446644073801201cc0948c850302322a039c129001206140c18cc280df066402280070d321a6c347869700de1064af78ca31a9e010c03986af24521b6c385809b221204b40978cef21b233ea04dc0071a9e062467795c51a62208c6874073813606640378419008a01cc01b91a480e71064af784d9027e328c02185a10322001c0398d4e8137066403784191946060c004406f833201bc04d842c81671dec126409b808a001c31e863b0d361a3c32c85d7013602cc19e82690b8902ce0b081910c7a18ec059409b8cb2175c31e863b013602ceae285c48137196402285d70b42026c6688cbf0086001c66483150096331a04dc659008a001c34d868f01360cf40598311076d02ce67384d9030625ba04dc659008a175c2d0819100ef00fc003831500ee34ac0258d3e80ef0c5401f824d04fe001c26c807319fe348c06e86db0dba42dc37490bf245a34d48958caa80e70cd418a831100962a04694839f19f901be02280070cb2324c64d8c9919460efc9f785d70b4201bc6438073190a136417f84df194244c419a8311191626b45404073831204a2037d3ef049a001c34d869709ca0bfc1ff8c850f3604a491c93df20be05c41428ec303a23222022c0451aaa019603180070d361a5c1268037049e0fd42358284808b08fc31e863b0cb2093464a80451ac2176c2eb84190b42355c2e280071a76042434c869b0d1e1a5cae28d6504c2124c0c18ffe80970adc9d29228808b32040038d3b04fe1964915928f0dba18543748b7d15aa2ac41ef928b154620544ec80bd1959001e00381988063010c0208d16803b196495f4007800e007404f802f01364c0c9794007808a00c419a8d0100961a6c34783b50642338c0f6800702e203dc2d085b91aca3fc46ab404b8096011407b80068097001c31e863b009610742e2404b80ca1684022804b01c6039c07e81cd0006325412d8d14809700c4032804b0d36011434783b50c7a18ec0cb919b080e1712032c045066a00c2025c04500621a6c34782cd29d5011602282e92abe0452022c63d0d2e54a2018c6990d36012c0e3865900620cf40048065008a0b9c32c90771562051ca12802914f9019632c8031067a00242cf80458d1e1964804845e8063002402280308097001c03780b302b2171c16a863b0c821964039833d073a0eac1999527018a257c016815512c2207c36b80651916325c6478c8903de0b0c03581c10e363244149810d191a271c025827f052e320c03b92bb0dce187a032c6990d2e0192062c6990d1e19646428989188502ce0ac865900e60c54059800912be0672059c1590d321a5c004801500ca3212039c1590d321a6c34786590d2e098464a895f00cb04648c8919900ca262423f80d480df01bc00481590d321a6c347869700e6330c1308179062a32fa039c17502fe0444680406f8cb20df434c868f0b0a001c31e863b0cb2411a022cc951a021a6434d868f0d2e059c0bf81ff04c204b403940319a021a6434d868f0d2e32540b3817f21d20982003c007008a01bc003803116fa343c0598659067a0eac6b686990d361a3c34b831502de43a4698801f27de1abc16190711a3a328c083851880df001c016803105aa1a6434d868f0d2e443402283ab16fa05546b68d0f103e1b5c03781590d5e25744b080b3040e3644353941c80df2df468786990d3601bc90681ff016733bc0b9800880df2df4687910d0b3e4fbc0d2816d166634746778173015501165be8d60800f00c405980fb221a0024022869b0d1e001c062806f076a08140b340c58012443434c869b075603140d0820d03ae337c0be8c8a83af00240eb8185190d075e0bd8008834319645588009251e051c0ceccc302f632fa062c6591562002494781470d3218ec34d863f062a07fc103816d06b248342938a7d02b203cc660819d018903ee32c80090d321a6c34786971a1e35840b98cef03fe05b4906815912be1aba059c031008a02cc0d080fb0cb2002434c868f1ff6117a0d0c65905960b7419e81a0816700c400380458cb21a6434782fc806300c402280b283971704ad940b3816607cc01881a38cb250a4ad941158cb244a2059c63d0d2e54a4174404582320474217403182e218f432c86972a5202cc8869005105659dc07d8115008a003c0ed827f0062068c9c38b7d196e362c0f184531ae1068e32c800f04fe112c5be81e2806300b408a8659001e557c5ef910d0c7a068c06a85c30062074a0d1c6970d360abc13a85b70d32075c0e589e8808b18f434b95290166443480280fb2cee20ac0b8811501fa18f434b80450526178a022c659008a18ec34d86970b6e0abc13281a32b664a3c53e95f903be35943078d5a83bf18ec347830f062a1ac40ef8c971a06339411b908683bf19648a441a38cb2011413f863b1a1e328c0ef8cb71ac2362c5458067218e5624afc883704161b7c1878d95034635b2059c2010d2e18ec32c81f32b662be434d868f066a02cc16f82c1076908065be81f3866a3582079c65913b1001e31e863b0cb2452c8ad82e501e6001cad941e399464bdc65b41df9946362c6c29159196d054e3cf8152839b4bfc41e824c82cf059c67141738d321a6c347869702f205cc65191b10d5d02ce32c824d0165068631d8641226903ce32c80f282cf32540bc8d008263))))) (q (q (q (ReplayFast.packedGroup 6 0x56c6644065809601142d08023003a001c34d869700ca09349f7827f0ef60084111806f149a01a469782b72bfa43dc85b875b0db60b6c1ce807080d3001c52686970d3609343bd8223004209fc9f785a100d20e7403b807d010200fc0b8815b059d01de36d86e3216e1d74afe82db056a3482034c697000e1a6c126877b044600849f785a100e21b6c85b95fd00d101c603e8081007e05c40ad962080df007403b404b80de44ac00e822f049e018c01d824d04fe0114011807100ee168404d804b1a5d026e3098d7301b61b74374920f197501c60038d49192632ac69f88a501b501be00380651a22008c6918c93003a293402285a104b5019600e8077004600740328d2f00d3184c6994065808a019402085a100e257fa032c01d1a36184c68f4045803a001c32c85d7006356cc04f8d4e80470074003869b0cb21a5c12a80230bae56cc9788d4f1b1600c40228d1d0552520c5288a4f0c2604ea022c0070d361a5c11680b2806309fc12680071a9e34741408d388047011400e807700460194022801d00621964007839d049a168403486131a3e0104a41806f1afa13b4918406f96ba2972034cd8f1aee346c15d804124521b6c37187950eba566c0348d812be632ca018c02300ca093402285a1003a00c40378d76806300c42d086131afa026c6b94023808a008c00e85b9013f362c3098d9480cb011400e806500ef32743098ca480cb011400e80651aee184c6be4065808a168400e806500de01dc6b98043013741743cf86e5245101de309804480df001c5268d8f1ade0aec0de8d5b061e0c546b581f919d90196003869b0d2e04d415895f300ca346c6c08041202501963098d1f1b0e0104914917522a5011601185a1003a001c6a78d49192616e40858d431aa601946558d3b061e0c5469e8ce1058e07e40de9069008a34fa032c0071a9e352408580651a22010434d86590d2e028c158800f290600b42cf80bb089601bc14493f080df02b497b86eb09ea26da032c0070cb204d410f824d1a7e32ac13f825c8047001c011801d1a92183c6a94045abe6351a011c01d0c22185c6c7401d808a008c00e806500de01da032c023003a011400380651a2234fc03cc59500ef1964b0c4065808a00740188109004601f437187fd00ca16843088d1f1ae616545be85d080e71364a12401d8046007420985c70345007600e802280df32342ca8c9880cb04c4011c63d0d2e01e403b819900ca0114011809b00de107c01880dd018a1b6c3ca90b7013e001c0398d431a4634fc1df80f280e757fc0398d2b077e0ff42498d3281bb01140cc806500ee008c04d806f083e0c3c6808107030a355c6aa8fff09263592062ce2d000e48a467f409f9a32345c1df80c480df001c6a78d1d02120104037409b804601dc0cc8065008a001c20c84131a9e3474018810900df01f436d86dd0e1642dc37495ff1a6203741698d1d000e353c34d8697046a01bc08b8d0f056232dc94c918f038633ea037c09f0496466c1d68d9119de06d493f8cfa804701dc0cc8065008a001c34c869b0d1e1a5c2d0806f0832104caf78d4f0062042403e86dd0dc21e3439795890822361401183bd01361abc26c83e10896114465b8117018249dc0cf85870551026e6c286990c7e50bc8248171037e36dc65b81d11a1e33ec295913903d63644893820923dd01be0cc809b085a168403281150962461ca91806e8137168404d4079892e178203bcca30c7a18ec32c904700ca0c3c64a4073800e350caff8d2c80cb01cc2d0804500ee06640328c8d1a3a346420f80311a2e0efc03c86db0f2a03161fe84931a3d01e600392291a21019e0fe849102a642a2032c0650332328c03980771936107c64c83bf00da325c2d08ca509260ff486e8007192601e40d48c8a80cb01dc003869b0d1e196402080651a8635a4084807d0dc61d741db80c51a0d01960cc8067083e01946b640678082019c0398199000e03dc6b38d3f021201f436d8d73092606b468240f7877e03dc02085a1000e03ec36d879507fa124c6a940fb800e38b467f40f7877e01042d084a50c761a3c32c810900fa1b6c3ca90a907fa0ffc24984e32c3612c450b84c10d624c1c56d40f3844a4d7203cc1ef191501de02280770cb210642ed40779946066420995ef022a347402080071a9e042403e86e30eba1b843e6872f1ada1a6434d868f0d2e15ac25880770d5e13640c1850501aa06fc03c8d0e80ef04fc02080071a9e35b434d868f076e01dc68740dd83d234e2039c0070136353c6518045021235b403980310d361a3c32c8d0f076e01f4371875d018b464c13f800e813719642eb4077830a042432c82b903de0e7c03c8221150201a40df856b09ee01dc51b82a509aa164c86640779ace32bc03c9193037e09fc9f14031806232640278c8c80e719642b18073083e1752039c0451a3a35b46bd8065994601040038d4f05721a6434d868f0d2e343c0f7806509163614af983cb08ba32dc99c826d0d5d019665180071a9e04240c7404580ca0112037d6172c55011606e80c506da026c039806f008a1964ad985a10c7619045be8333156201dc26c8c9881bb026c09f806f0d321a6c32c821f251e2df4558814903ce03ca062c09b00e601bc0228659018a0374ad985a100ed03761888c96818b026c09f819100e5026e03786592b66) (ReplayFast.packedGroup 6 0x2aa06dc2e3138e037405b8f731efe036c76d40dd85c63dbc7be8ed901b7139481240b7938e38e44e640af849a015602a80af20861ecc44886bf0e9a51541878577006e031c66b85fb016e176414d91130bc9015602a80af006e031ca2a4015802a587a063c6bf0425015602a80b3015e018c12788910cd2031a062c6bf16720fd2059c4290331015605788910cd20154063824e815f02bc059811d0232038c33486bf20860d3c59c8199048603145fe842923124ce419c8de702bd031601a90491bce03b2059c0af1ebe423c17440af8cd202bc15380db01664acc4488559022502ce05780db0d7e3eb406e84b50f66410c06285d90d7e02cc18492e081bb02bc08f40c5815e12cc08f40af81ba1a7435082a901be0e6405780e10aae15f2057ca2101ba037c34e85350d420aa429b80af01e203143a640ed8322057a062c57d20862244334887901da0312078d37d02b103b61889042818b0c2411580c481c3161c3a640df8aee515206eca210d7e161408b83dc81b71a7489e40d7841222440dc83932435003687d90fd047e0032069c8910025001e00381dc81a3001c7fc40cb800e0902063c0071b390316003813c816f001c07040b3800e439a056c0072339027e0038bf68137001c8114099800e0ea204bc0072329025600395d08127001c11d4091800e0be2047c00707a9023600383cc8117001c1184079800e193a03bcdd7030a3d4a038c5fb1c5e09dc6388162808b14c4009403f83e20722011c00720c9004e00980c70045004e530803f0046533c011803f1586034c56480130d0a17b403882d505b2228c11f8aa9149642b40cc8a9d0b1a174c0224071804600fc56180d315921a144ff868526fa0ce42f68171073a1dfc40483a70742187c30d810f06e60dd435385ff0c06050400188a3048e069c2af8fb92b1a375a01fcac3001200fc049868501da2aa2037c0b70b6d00fe01f8ac1155213ac55a403f807e292a022c853158900fe00380230d7e0774009403b86e2022a011cac30046003c01d823f158e008c0098b4f005a2b24563868502aa20645308aef153900ee53080d1158d008e0118ac2803b17d498f4013803a2b1c01d937d002500ee01f8008803b011400e8155005a2b24037889710362064342865103a617b401d8065233e2e5a037c01d02aa00b4564806f13c601941b68371168227f2037cb7d005a2b2434284791fe5007600e8a8109da2eea032c6850ca2206440b88210ffe403c3c38ddf0d5501165b3802d0bda074a01fc03f09f62aa201fc01d00de2f04032801d00de2cc40a1804515e60664009803f29ea2f0c122876480df01bc2f6806504220114009803f003a19b4abb8be10122171c1d3877f0fde1d842cc946f14c101be04980650422011401f8199002615ac99885c7012e227c5884065808a00fc4f180930332004ca7a8a2f003a280c4f985ff0bce28b2022c199002600fca7a8093003a01145168a03145e17b432986630bfe01944fe837116e5019601f80450026066404994f5145e28b42e486bf0d0a00c450988531431011600e8013033253d4049804516622da410886630bfe0f3ca7c836d16520d8c3368e9d03ee032a022c01d0026066435f80930ad6019404b80451782035c2f78b9700623082022c0650286195c0498685008a0844454804b172d01962f680070026050c35f8aa906fe509404c80df14e900fe0498685003a3bdc5188bc516d608440a188a9173231b401f85ed009708448b5840b2a6d00fe6368b6b1462024c3428b13063630f2009cac1003a004c54084eb1775004e560803f009627cc5948b5b0026024a025c03f1582274c0258093042e2e5c8eb8c4e8097085c32b85ed01a6024c5cd810314e900fe4e9800701a62b24342801d05ea00fc02588f715e62d041b6838f24d627148068bc1003e00d44ff8c7910724b345e1404b81a600fc0328b0f1682001c0328c650bda034c01f8b0f127a012c32b8ac905ea0db41c7926b138a403400f803518f2319c034c66310690196069803f1496001c7178363042e2b2434282f5168249ac13b85fb06da0e3c1d291eb079e4034078801f006a31e4635404b81a600fc5648685003a0bd45318ae1166209dc2fd8b67074a03c201fcac90d0a007401f8a631662023432a8b50807f00743428657007e2f04342808d18c9011600e8bc0807f00740a68a84807727fc6588b108063001c06f401d805200c400e8b668063423c011cac702aa206467b8a11159100768478ac716fa2e5c1778094800f007401186990d360834003868f0cb2310a011c01d00761a64347818d0046001e0038199003a1a6434d868f0cb21a5c212841b285256cc6bd8cef2c521aba003c199003a1a643478007084a008e2c28114800f066400e80070d321a6c34786590d2e008c10680310236106c8d4812b2852003cad98d610d5e3474188826b15fa5872018c0070cb200c434c869b003a008c1069199000e1a5c31e863b0b7a549c04781e5059e0c5468a82b104d5008e0cc801d0c7a18ec32c818b1ac20454ad990c1004500ee08a8023003a18f431d86590076109420d8d610396007401d84251ac210846aa808f00f2345201dc6590651008e34c868f0b090076011801d000e01142d0804b00ca324c69a8d23149a42fc85b86db000e482403e80811a2200ec01f817127de)) (q (ReplayFast.packedGroup 6 0x15c0cd8141069226e498e82652165015e04f802b0d124fe4338850f03c2037c34a80568027043404f80610056021c177868927f21bfc3d79085027e02240cd8013086609f4930408980561a249fc810d010e209c3b5867106920db435b40878256018607280610bf61aec06980870cde4b842c5932b244e08ac5f68094810f02ac015811501a604341778689016e199c264901f2c31018667b800e805700ac04380c6806b1a1c1ef809d100646b408a402b886a031a013c13f064a026408880c92849008e3bd822d187d007e17a926b003e16dc011812f00be009a011c01f252609dc1b185b7047e2d0417a926b288617ecb0c802300560c4c80285e5011201742c595b301564fbc030815501c2043434288a28057007c949827706c651e49ee80ab0246007c2db823f25260bd4935836304ee510c2fd9619004604ccad0802700c604e4071810d24a2162c2eb95b31ac6228a013c2770bf62fea00fc2f524d609dc2fd82b30046009c00f8035027602d406080e7005502d62fd82b3168209dc05a8aff0719009e13b85fb24a21d4c02d802681c701140aa847481af398479281c51d7503561d8961881435094039813f04fa4c9204fc537225102761ef821a81370b648b140998046021e014800e805700ac2f240258c92192c4d1815a804710d41b28087004614dc012934703562d0403285fb01322fe43a985e2813317ec1a685b6810f021c09a813706ca09dc5df80cb06b602840a9832d0d89021e9a380e52c32021c04c809d0d0a194ca444099833602749348433108d021e0cd809d013214fc07992c30fb220fcaac8086813309dc2fd853901364c8c36280991681027606b80d509d6036a030d5a102be038c4ee809d001d0146028908f00b301640784051827e0da43618061076e2dfca9f8a970a6e0da40f0809f05460144004952713f10186a9f8a97022e1b0c29b8ffb00c1057e28381ba802714a4009415b8a56004a0aac4430025054e222801282831484009413d8a3e004a09dc1b3002504de0d78012826b14cc009406780da019a080c10122e504c62fc82ea825b194c625412ba73203a2064c5ed2c3100ee01d80c882532aec5248ab904a2297a08fca6314ee135c50d402d805a579a08ec02d161901660168058823300b413940c3805a030a08ac02d15b1021e0168086822700b44f34111805a2e32086c02d20ed042e0168ba2820f00b49014103805a30d207dc02d172903de0168c5881e700b460a40f1805a2762076c02d165503a60168b5681cb00b456740e1805a2b6a06fc02d160d03760168af481b700b463140d7805a31ea06ac02d189903460168b82819f00b457640c9805a2802063c02d14f903160168a3a817b00b455140b7805a2af2057c02d15c902ae0168a68815300b45454097805a28aa045c02d156101e60168a1e801b1b4441390790ed60032037c147284901961a9943480bb0bd403c402d80ba00b45ba405d80ba00b453289d700ca01bc0148a7880df055440c8761005a01ba032c05d005a275c532815510321d840328a7900df551c5564065805a2b2c543806f0a6a19d400785fd06c6025c56b8155233e0192037c05d005a29945be80d5047e285c054405d82aa20643b68761103600b433a865100ba14dc532806f150e003c1b5808b153e2eb4009889115ae03242018a7881170554410878710321db43b0802d001a02f453c9293212a2d02037c05d0d86023c2cf405d959600b65be805d183e017401685ed0d0a0554a348818805b00b405b806f00ba0554410878710322df405585ed170a02bc17a946901162b7c2a740b78156167a057c02d177101be34480ce80bb01bc055805d170217b40aa8819231a2d0a02ec02d182e01746099559011501be05780b705ea022c71785ed02aa20643e987ef16fa17ec935806f0806066c30c823f002610cc22b8598816f17b40168155103219445c787fe815f02ac06a823f16fa153c0aa88190ca22482055c02d02aa2064055823f015e2dc44ff40af811617f4056c2770052009a055c15510322df42a789fe8127184c7dc408f86d214e4056408b85ee17b404581551032194401492fd147d023629280128117022c17b815516fa206449b8cf714d5022e34291c902a901d616b836e80c34c3c16040558116093a013c36328f22812005c74d20861ecc005833917d619a41888309011a066420f800913f20184062400b8016410c35f80550a6a01d4059857b004e0c243a6407580aa12c40cc4055a6fa410c3a6831100aa2c0400580af211e0024171839100ea27e450e813f12620b6488d94251479009e334808f018d002e005937d042a1eca005c7b3001610940cc400ba11e015417181990d7e2ce4ac785370afa002c44880352b02024c02a9543004e0564074898b0155009e35f8b392b1e1a8429b857d0016224401a95810126155c02a954320860e64334818d236e02ac22080d7004d024e02a89c7003e00cc02a95432086423c05786690d7e066412182e301b631f486781f5026e03a407280fd012602dc7b78e371d523d947b3877d0ddd02de9e980b71c75002e84780550afa155c29d958f0a6e1afc59c954320860e640578891002619a4ae08de7001602ac26289c701b610cc068850b05da1f5483c8301139102aeac78537015e015470f8e191096252c9be826b1d1a) (q (ReplayFast.packedGroup 6 0xec61f80448003066401a8fb3013a00649728bef0e1e3f6c7ef8e93057600047eb90af133a397c07e811b1d32374c7a6803d03e2061403d86df029d000601a92e500023f6a04fc04d00b100067ef82bb000218447ee4001891a109420f8dd31f9e00040f88f4c813b3ecc3098fde8133137c04340978bca17a43488643008901f6103807c812b00ec024402f806600bc010875304f6178a047cb15023d022e54f8245148900de27c84ef156d002e00580410011002e0029033006d00160058004811302c4002401d803a4262043c01d2049019600e8064802f007400b4085820a0012041c01d1fed020600e900480ff0074886407d8472001203cc01d169d01d600e907a80c70074a194061a9e6001202fc01d2975016e846800480b3412c00240578cf2001202ac01d150d014600e8a80809f007452c404d8ba60012025c01d05c501263408004808b19fc0024043803a2902020c339000900e69988004806f2a9c27c8ab68063009c4e7402d803a2a0a00cc02d001200ac1bc80050bda0664336867f0d2a1a440159043005200c42e985c7003235646ae87f514ce2b340ea89a5260a01040228811000500c6002802d007100660028199194e00148218005033200dc9f78019006207fc6f3866d00863f948ed80d904de04f402a4043803a06640248fe7006e00b402584df1fb2105420e84111fa2375407c8481200a010c9748fb7000606dc2a380288097001400c803103fe4fbc6f3823f03362aec002801d150619b4014837914be20343f682f514e500c6002866d0062065402a824f045a37e2024c005005a171c01cc58d0011006600280310b1a001400e81992086329c6ac85c700723ddc00c82e3017624c47db8c7f0bda0b643fa8a50803300c400c8fe9008b001400e8fa904e20664821802901d6329c2ff827714ce2a2453d8371210e3f2c09f95132132466c0c94019800a09fc01c8199194e0064001803b0cfe1a4434a8041803a097a01dc66d0009006600281990062410c01480391eee089c792802d00d6470436d8733007637540428423083a01147e88fd9009e0efc124822900324c9c887403b808201fa01cc02d25fe00dc9f7824d007600e4117822d1f52000c0248dd523821b6c04090c7021239841508fb680930074002819925fe4fbc01b803b007208b4001806b045e3ea4111824d050609fc01890431e4a0214211841d1fa23f641df8045009205140b287470f2e099c8548fcb1fca54f49be800e80933c940cc8031010a011415e802d009201347308ebb0542061c7db8ee91ea213940bb84931fd1011609381251dd2200475d403b833200c4792808300c6016c02f8dd51fa2398406b8ebb01fe1cea01ad043000900c6004802d805a37540c28f50805b3d440bd81811dd2433c75d402b9d3a0012014cab3157e00a42758ad08053001405c8abf09de2aca013caa7004e0664002937d15560ce46538aad155e410c3178ab2804f2a9c01390330011009e0048199000a2974005802729e62a6a013c01d02862a0410886570bde509439081cf014e2acc5388a470d0a012a00fc01d06da2a045a08ed2803b423c002401b808601f2000c0011e99004e2728aba801f03d4848400d8dfe1b443f987c102d100160558005001a00a4063400d801a03c4064868905de5844045400d800a003400986bd011d003604c800d000a0144894400d8216032408c40058152003c00680ab000a032400f85fb0216006c06281070075006e05580c9001a007c085808b0036052432b88290f861a343b496112a8e18dc06a80d0803702ac32b80c9001a007c085868d0ed2022c0a488290f8617ecb08939f003618dc1ed819910fa12c4071401b8ed2007c002801d09d600aa006c00d000a03c2006c0ab011603240a480cd0e4250941ed802728d21dfcb0c814d001a006c063400d819e003408e40278292004c2fc868701a60554022847d01464964a0d819b14ee2efc007400d8026009c0074005801a004c07080a900620264342800d0026027c06493f9006a015c06780df015e030c1778005250216c48b5908514360dec3c387750fe60b5c0a5869f2a7620948e3802d0202154430b81b080af0264063809f01560dac01a80a906e20dea01ac00d017900c605480990062032434282d90b620dc40634031813203b407485550f0e1a140648004805b037403a91451361003600793f9005a032400680aa805b0264063400d8d120032015c0f701f6025c08180db22be2a0a013c01f0d7600c200ec02d0149004e043810d00565094030856b021a00ac344801d03b2129c9fc87ff0fd200d429d8575004e01e4413876b00261af40e0834906da4d2a01acf570025009e03084eb016d0076030856b06fa0e2c009c0610ad6076400980610056021c177810d0ad61a249fc882720fe421409f8027003a040c88e95530336015c4c7401d80561a249fc810d00c2021c1779085002619c4b0c801d006a1a4434e869f0bf64c741bd8112804f2a04015868927f2043403086d120f2021c87d80132c3200d412285fb01b9004e0308013150213ac54140138056021c177810d0d12004c02c908480270184253808700560434344856b27f2209c3b586ff0f5e19c4009802700e6028422d819b01460d24129931c802700ac9fc80610d1215ac009810d010e209c3b58671004e) (ReplayFast.packedGroup 5 0x114348802b0002012c11e813108660042000c03b008a00fc0248199013e1a4c34880590a760004255801900263b3402390ca8003016429d803f010200ac0118003003a004403384331f7a0004251401d807e066404f803b008a1a440118035173a2dbc13b801d0531016601f808100b21264250801901263fb202cc03f01ce00d402c801d00ba01c47f6405d8332016401a803f003a039c02e84ab00e2432a02ec03f0102039c01580230006000400c80710125016601d8045007e0204348802b00460a642f08053886610fc008403f80b201b40cc803b0092109400c8013833200ec024841d013e00ac0118003007e07ec6fc809100ba014c9ba8fdb00263baa029c423083a15b45318aab14ee018c26c807300f6055c0298df702b9018e7e780771fa900fe0cc803b0092108c20e809f0046000c035802b219e018c5318aab00f613640a381491f9e3f547a58fd309220b14087803e80f73af47608eb900ef137c2d58aba80db00ac011803518650166015803b004600d402c8567061a05ac8bd405980ee00ac01d804903320de42f69171013e171c00d806d00b22aea03bc03b0332027c03ac0450d22076c208406d805600ec024819906f245c404f85c70046000c00d806d0a8213ac9ba8aae80db17b402c8acc80c715cc2b68f528047018c011807f0102436a011c06d0076011434a8691004501b601d806d0091018e01d804500921a4434a806300db00849784063855e0ab401092ea80b3162434287ff0fea43b43fc84a507b616b41fc80b2807b1a145338ad303aa2942019c059004301340cc401b806a00a2000c4b7013e01d401a92e50002004474983c30b5610cc00d84df1575006e0cc809f006a4b947dc8fed0042000c308801b1fd604242128dd680434bc404b401b8c2216ac7f583fd084a107c3cf8dd71fa61b9400d4011800201b40cc809f006a0274050801125ca2fbc3878fe11fda26748578e93057603f408d8e6300ee375c051803d00f61b6c3a18151035a07b417d8fcd1dd6019403183211f560cfc89d8002802300d40cc809f000202740508019014a008400182b71fda3f8c24f80a30ace00441038eec804300d4010800f1fd9008604f92f104c60084019803b008a1a445fd40a5803200d4000809d0c260282051c0351ea63d3c007849f00fb0c3403e856681433ed47dc849f25ca0c342b380191e8e3ef47d78207058e0044770409d8002066404f803509be2aec0338fbd1e8e15bc2ff8c5a80cf066404f800109be2aec043806709b60062033c09f006a12945f7809d000602fc80a82b70b56109420f8dd91faa04240148a1700ce37ba04ed2f125d2)))) (q (q (ReplayFast.packedGroup 4 0x21427c87e714c5005600a868500490056008801514ca04b40108a66804b002c01440158022171c00a801b001230bc0268025028e04841bc4015802200640038014804b2ab40968aae802b006c00a906d142e01840cc40118036004400440238052295c0274011807200dc0088039155500462b58010801f003c0118a76801f50940074023a1fa41e432b81572b9900762fd80ac80030224000401b8082000200cc0570001004e09a80ca802340cc27c8aa68017002c000400f89f229c2001c15904fe0054001800900960b646658011001e009a008c24d138e3a92007c5f1042251a4a68400380120144277802c8003000404a80030b8e00cc252801b183a45c43fa803c800700cc0cc80010076011402486910d26000c20e84151d9a2c0400784a10076011434895890d260044046864916dd00468b88001007601242e380450d22006c3428b9d16de4bc4325832b06da50ec094400f807601d2001c0010056012c00c80030022003c7dc8001010e004c275805f1349003e0158035001e01f2009c001049a00ec0228695006a00ac04784d705ea26147bc401180020934025856d09ae3dd404c8f6a80070004025800300220bd407c803b008a1a543498691005600d401782630656128c2f0809701b2019401240118056014a001c0f90076) (ReplayFast.packedGroup 3 0x1e008802b009a002c014801b001245c40038147155e007c0344007805a005411f801d002200ac0058029003600248b880190b8e009c0098007001d009e3428031004e01bc0068a6e805b005411f801d0056006c0048079006213bc0378a72804f009c02a402b801600a400d8009002a08fc2f68a1700aa2ab400e8079028e009e53c916d13ad005600580290d0a005400885c7004e291c52e80ef1559009e0148685002a195400d80090056009c58087e7147a006c014868500063a6c011836505ea026a015c04f0086051c2f8906c804f004400a80290036002401384ef1491009e32a86850b8e000c2f882d90a72)) (q (ReplayFast.packedGroup 2 0x298c2758a5e800f004400a801b0016001c0068199005200248b8804d183a004c12294fb14a213e433185ff001e135a009caad09f2018426b400d800e002c014801b001245c400a8011033201345ae801501162c0434280110b8e051c00685ff10a6020c4054007800e0662007cb5900b50036569800d1541) (q (ReplayFast.packedGroup 1 0x17fc33185ed22e22dca001c0070022001401485c70d0a005c2f8804f22e2002434280170be245c42e380850a6e006c0014009934e298a002ca5d000a) (ReplayFast.packedGroup 0 0x12800714ca00440018a3d00421a94533800506da008c1b18000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30657 : (runProg 6 (evenMask 217) (s30657,get4 s30657 0) p30657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7831 u119 119),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4977,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u36 36),(R Z5691 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u56 Z2832 56),(R Z6907 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4135 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1077,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1077,Z1077⟩,⟨Z1977,(R Z5915 u28 28),Z1977,Z1977⟩,⟨(R Z3121 u108 108),(R Z7035 u119 119),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4469 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5262 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6310 u28 28) u80 80),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3412,(R Z7300 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u44 Z559 44),(R Z4774 u106 106),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1581,(R Z5532 u106 106),Z1581,Z1581⟩,⟨(R Z2504 u80 80),Z6654,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,Z7564,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R Z5020 u106 106),Z783,Z783⟩,⟨Z1857,(R Z5726 u114 114),Z1857,Z1857⟩,⟨(R u57 Z2936 57),Z6929,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5143 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3209 126),(R Z7075 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4564 u106 106),Z387,Z387⟩,⟨(R u91 Z1384 91),Z5312,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨Z3454,Z7350,Z3454,Z3454⟩⟩,⟨⟨Z620,(R Z4847 u36 36),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5576 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6737,Z2613,Z2613⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R (R Z5060 u20 20) u84 84),Z873,Z873⟩,⟨(R u117 Z1903 117),(R Z5772 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2953 121),Z6964,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,Z4247,Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),Z6106,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3303 126),(R (R Z7136 u28 28) u119 119),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z446,Z4643,Z446,Z446⟩,⟨Z1459,(R (R Z5361 u36 36) u90 90),Z1459,Z1459⟩,⟨Z2407,Z6503,Z2407,Z2407⟩,⟨Z3506,(R (R Z7413 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z4892 u114 114),Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5626 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z6807,Z2663,Z2663⟩,⟨Z3710,Z7705,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,(R Z5810 u107 107),Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z6996 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4383 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z5200 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2196 44),Z6190,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3355,(R Z7238 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z493,Z4750,Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),(R Z6562 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩,⟨⟨(R Z701 u80 80),(R Z4927 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1734 u36 36),(R (R Z5667 u36 36) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),Z6885,(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩,⟨Z3753,(R Z7756 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z751 71),(R (R Z4993 u36 36) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u107 107),(R (R Z5697 u36 36) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2879 56),Z6914,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z189,(R (R Z4147 u20 20) u84 84),Z189,Z189⟩,⟨Z1095,(R (R Z5122 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u7 Z1987 7),Z5966,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4519 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1368 91),(R Z5276 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2310,(R Z6325 u80 80),Z2310,Z2310⟩,⟨Z3420,Z7320,Z3420,Z3420⟩⟩,⟨⟨Z575,(R Z4797 u90 90),Z575,Z575⟩,⟨(R u91 Z1585 91),(R Z5543 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2509 57),Z6677,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7580,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5024 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u108 108),(R Z5742 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2940 57),(R Z6934 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R (R Z4184 u20 20) u84 84),Z268,Z268⟩,⟨Z1124,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1124,Z1124⟩,⟨(R Z2052 u36 36),Z6031,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3232 u64 64),Z7087,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4584 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1388 91),(R Z5332 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2345 u125 125),Z6414,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R (R Z7361 u28 28) u119 119),Z3469,Z3469⟩⟩,⟨⟨Z629,(R (R Z4862 u106 106) u114 114),Z629,Z629⟩,⟨Z1634,(R Z5590 u36 36),Z1634,Z1634⟩,⟨Z2630,Z6753,Z2630,Z2630⟩,⟨Z3671,(R Z7647 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3979 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1919,(R (R Z5778 u106 106) u114 114),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z6970 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4267 u36 36) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5171 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z7183,Z3319,Z3319⟩⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨(R Z1470 u30 30),(R Z5366 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2422,Z6514,Z2422,Z2422⟩,⟨Z3524,(R Z7439 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5641 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2667 56),Z6831,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3726,(R Z7735 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,⟨(R u121 Z3045 121),Z7004,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5225 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2215,Z6209,Z2215,Z2215⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4755 u20 20) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1542 126),(R Z5392 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2453 u107 107),Z6574,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3570,Z7507,Z3570,Z3570⟩⟩,⟨⟨Z705,Z4936,Z705,Z705⟩,⟨Z1739,(R (R Z5673 u36 36) u107 107),Z1739,Z1739⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6889,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩,⟨Z3759,(R (R Z7762 u28 28) u119 119),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z770,(R Z5002 u106 106),Z770,Z770⟩,⟨(R Z1817 u107 107),(R (R Z5711 u106 106) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2885 56),Z6919,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z194,(R (R (R Z4154 u20 20) u84 84) u107 107),Z194,Z194⟩,⟨(R Z1102 u30 30),(R (R (R Z5130 u20 20) u36 36) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),Z5982,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z7058 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4532 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1373 91),(R Z5286 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2320 u46 46),Z6358,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,Z7334,Z3428,Z3428⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4826 u36 36),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u91 Z1592 91),(R Z5552 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6702,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3637,(R Z7588 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u108 108),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2944 57),(R Z6940 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,Z4199,Z287,Z287⟩,⟨Z1128,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1128,Z1128⟩,⟨Z2067,Z6079,Z2067,Z2067⟩,⟨(R (R Z3259 u119 119) u125 125),Z7120,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4596 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R Z5344 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2382 126),Z6442,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3475,Z7380,Z3475,Z3475⟩⟩,⟨⟨Z638,(R Z4869 u107 107),Z638,Z638⟩,⟨Z1650,Z5603,Z1650,Z1650⟩,⟨Z2642,Z6768,Z2642,Z2642⟩,⟨Z3677,(R Z7689 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5068 u20 20) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1931,(R Z5791 u107 107),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6977,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4280 u90 90) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5177 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R Z7197 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z464,(R Z4691 u114 114),Z464,Z464⟩,⟨Z1485,(R (R Z5374 u90 90) u106 106),Z1485,Z1485⟩,⟨Z2427,Z6527,Z2427,Z2427⟩,⟨Z3530,(R (R Z7448 u28 28) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z683,(R (R (R Z4912 u20 20) u84 84) u107 107),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5656 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6838 u119 119),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3733,(R Z7743 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1968,Z5831,Z1968,Z1968⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7019,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4431 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),(R Z5235 u36 36),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2248 44),Z6245,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3380,Z7275,Z3380,Z3380⟩⟩,⟨⟨Z546,(R (R (R Z4759 u20 20) u84 84) u107 107),Z546,Z546⟩,⟨Z1557,(R Z5410 u90 90),Z1557,Z1557⟩,⟨Z2463,Z6622,Z2463,Z2463⟩,⟨Z3594,Z7515,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4943 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u114 114),(R (R Z5679 u36 36) u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6893,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3778,Z7798,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R Z5013 u106 106),Z777,Z777⟩,⟨Z1850,(R Z5718 u107 107),Z1850,Z1850⟩,⟨(R (R u56 Z2899 56) u64 64),Z6924,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4163 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R (R Z5136 u20 20) u36 36) u84 84),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z5998,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3205 126),Z7063,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4556 u106 106) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1377 91),Z5297,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2328,Z6374,Z2328,Z2328⟩,⟨Z3445,Z7340,Z3445,Z3445⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4840 u36 36) u107 107),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u91 Z1598 91),Z5564,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z6720,Z2582,Z2582⟩,⟨Z3645,(R Z7592 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z5046 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u53 53),(R (R Z5762 u106 106) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2948 57),Z6953,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z291,(R Z4219 u107 107),Z291,Z291⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z6097 u119 119),Z2078,Z2078⟩,⟨(R u126 Z3291 126),(R Z7130 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4619 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1430 91),(R (R Z5355 u36 36) u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2394 126),Z6486,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7390,Z3500,Z3500⟩⟩,⟨⟨Z649,Z4876,Z649,Z649⟩,⟨(R Z1657 u80 80),(R Z5616 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2649,(R Z6782 u80 80),Z2649,Z2649⟩,⟨Z3691,(R Z7694 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1949 u46 46),(R Z5800 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6986,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4311 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1197 56),(R (R Z5185 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2151 44),Z6162,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3341,Z7207,Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4741 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R (R Z5381 u90 90) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2437,(R Z6549 u28 28),Z2437,Z2437⟩,⟨Z3546,(R Z7481 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z695,(R (R Z4919 u20 20) u84 84),Z695,Z695⟩,⟨(R u65 Z1704 65),(R (R (R Z5663 u36 36) u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6847 u28 28) u119 119),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3739,(R Z7749 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4122 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1064 117),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,Z5846,Z1973,Z1973⟩,⟨Z3115,(R Z7026 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z332 71),Z4443,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5250 u36 36),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2255 44),Z6273,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3386,(R Z7294 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z551,(R (R Z4763 u20 20) u84 84),Z551,Z551⟩,⟨(R Z1574 u27 27),(R Z5525 u36 36),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2488,Z6641,Z2488,Z2488⟩,⟨Z3610,(R Z7528 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R Z4951 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5685 u36 36),Z1765,Z1765⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6898,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3786,Z7815,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7846,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4983,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z5692 u36 36),Z1791,Z1791⟩,⟨(R u56 Z2833 56),Z6908,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z182,(R (R Z4138 u20 20) u84 84),Z182,Z182⟩,⟨Z1079,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5954,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3123 u108 108),(R Z7036 u119 119),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4473 u36 36) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5267,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6314 u80 80),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3413,(R Z7301 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u44 Z561 44),(R Z4778 u114 114),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1582,Z5540,Z1582,Z1582⟩,⟨(R (R Z2505 u80 80) u108 108),Z6661,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3617,(R Z7568 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5021 u107 107),Z811,Z811⟩,⟨Z1860,(R Z5732 u114 114),Z1860,Z1860⟩,⟨(R u57 Z2937 57),Z6930,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z247,(R (R Z4172 u20 20) u84 84),Z247,Z247⟩,⟨Z1118,(R (R Z5146 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z2024 u119 119),Z6022,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7077 u80 80),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4567 u106 106) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1385 91),(R Z5329 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3455,(R Z7356 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z621,(R Z4848 u36 36),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z6738 u28 28),Z2619,Z2619⟩,⟨Z3663,Z7630,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z881,(R (R (R Z5061 u20 20) u36 36) u84 84),Z881,Z881⟩,⟨(R u117 Z1905 117),(R Z5773 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),Z6965,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,Z4251,Z296,Z296⟩,⟨(R u7 Z1146 7),(R (R (R Z5166 u20 20) u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6110 u80 80),Z2083,Z2083⟩,⟨(R u126 Z3306 126),Z7158,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z452,Z4647,Z452,Z452⟩,⟨Z1461,(R (R Z5363 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2413,Z6506,Z2413,Z2413⟩,⟨Z3517,(R (R Z7424 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z654,(R Z4893 u114 114),Z654,Z654⟩,⟨(R u1 Z1672 1),Z5627,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u119 119),(R Z6808 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3713,Z7713,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4059 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,(R Z5816 u107 107),Z1955,Z1955⟩,⟨(R u57 Z3029 57),(R Z6998 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4384 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5202 u90 90) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2197 44),(R Z6194 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3357,Z7240,Z3357,Z3357⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4751 u20 20) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1535 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2450 u107 107),(R Z6563 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z702 u80 80),Z4929,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1735 u36 36),(R (R Z5670 u36 36) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),(R Z6886 u80 80),(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩,⟨Z3754,(R (R Z7758 u28 28) u119 119),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z761,(R Z4994 u36 36),Z761,Z761⟩,⟨Z1814,(R Z5700 u36 36),Z1814,Z1814⟩,⟨(R u56 Z2881 56),(R Z6916 u119 119),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5125 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5970 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),Z7048,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4523,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1369 91),(R (R Z5279 u107 107) u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2316 u46 46),(R Z6329 u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3422,(R Z7322 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z580,(R Z4798 u90 90),Z580,Z580⟩,⟨(R u91 Z1586 91),(R (R Z5545 u106 106) u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6682,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,Z7581,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),(R Z5027 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨(R u57 Z2941 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R Z4186 u20 20) u84 84),Z269,Z269⟩,⟨Z1125,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1125,Z1125⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨(R Z3233 u64 64),Z7096,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z410,(R Z4587 u106 106),Z410,Z410⟩,⟨(R u91 Z1389 91),(R Z5338 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2346 u125 125),Z6418,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,Z7365,Z3470,Z3470⟩⟩,⟨⟨Z631,(R Z4866 u106 106),Z631,Z631⟩,⟨Z1637,(R Z5591 u36 36),Z1637,Z1637⟩,⟨Z2632,(R Z6754 u28 28),Z2632,Z2632⟩,⟨Z3672,(R Z7649 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3980 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5065 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z5781 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4271 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z6127,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,(R Z7188 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z460,Z4668,Z460,Z460⟩,⟨(R Z1471 u30 30),(R (R Z5367 u90 90) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,Z6515,Z2423,Z2423⟩,⟨Z3525,(R (R Z7445 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4909 u20 20) u36 36) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5653 u36 36) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6832,Z2668,Z2668⟩,⟨Z3727,(R Z7736 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4083 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u53 53),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,(R Z5823 u114 114),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z7006,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4415,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5229 u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2243 44),Z6213,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z525 91),(R (R (R Z4756 u20 20) u36 36) u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u126 Z1546 126),(R Z5395 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z6582,Z2454,Z2454⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4940 u36 36) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R (R (R Z5674 u36 36) u107 107) u114 114),Z1751,Z1751⟩,⟨Z2772,Z6890,Z2772,Z2772⟩,⟨Z3763,(R Z7766 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z5004,Z771,Z771⟩,⟨Z1845,(R Z5712 u106 106),Z1845,Z1845⟩,⟨(R u56 Z2888 56),Z6920,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R (R Z5131 u20 20) u36 36) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5986,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),Z7060,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1374 91),Z5290,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2321,Z6359,Z2321,Z2321⟩,⟨Z3430,Z7336,Z3430,Z3430⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4827,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1594,(R (R Z5553 u107 107) u114 114),Z1594,Z1594⟩,⟨Z2570,(R Z6705 u119 119),Z2570,Z2570⟩,⟨Z3641,(R Z7589 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z5036 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5756 u106 106) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z6941 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z4203,Z288,Z288⟩,⟨Z1129,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2071,Z6082,Z2071,Z2071⟩,⟨(R Z3260 u125 125),Z7121,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4599 u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),(R (R Z5352 u36 36) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2384 126),(R Z6446 u119 119),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3488,Z7383,Z3488,Z3488⟩⟩,⟨⟨Z644,(R (R Z4870 u107 107) u114 114),Z644,Z644⟩,⟨(R Z1653 u80 80),Z5606,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2643,Z6773,Z2643,Z2643⟩,⟨Z3679,(R Z7690 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5071 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1937,(R Z5794 u107 107),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6979,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4283 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6145,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3328,(R Z7199 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z477,Z4731,Z477,Z477⟩,⟨Z1487,(R (R Z5375 u90 90) u106 106),Z1487,Z1487⟩,⟨Z2429,(R Z6530 u119 119),Z2429,Z2429⟩,⟨Z3531,(R (R Z7450 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z684,(R (R Z4913 u20 20) u84 84),Z684,Z684⟩,⟨(R u65 Z1700 65),(R (R Z5657 u36 36) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2700,(R Z6841 u28 28),Z2700,Z2700⟩,⟨Z3735,(R Z7745 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4099 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1054,Z1054⟩,⟨Z1969,Z5837,Z1969,Z1969⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7020,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4435 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z5239,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2249 44),Z6247,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3382,Z7278,Z3382,Z3382⟩⟩,⟨⟨Z547,(R (R Z4760 u20 20) u84 84),Z547,Z547⟩,⟨Z1562,(R Z5521 u36 36),Z1562,Z1562⟩,⟨(R u44 Z2472 44),(R Z6626 u119 119),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3595,Z7517,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R Z4944 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5680 u36 36),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u62 Z2789 62),Z6894,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3780,Z7801,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R Z5014 u106 106),Z778,Z778⟩,⟨Z1851,(R (R Z5719 u107 107) u114 114),Z1851,Z1851⟩,⟨(R (R u56 Z2900 56) u64 64),Z6925,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z6002,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),(R Z7068 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4557 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1378 91),(R Z5301 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2330,Z6382,Z2330,Z2330⟩,⟨Z3447,(R Z7342 u119 119),Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z4841 u36 36),Z599,Z599⟩,⟨Z1603,Z5565,Z1603,Z1603⟩,⟨Z2584,(R Z6721 u28 28),Z2584,Z2584⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u65 Z854 65),Z5056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u53 53),(R Z5763 u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2949 121),Z6954,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,Z4223,Z292,Z292⟩,⟨(R u7 Z1139 7),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),(R Z6098 u119 119),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3293 126),(R Z7132 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1439,(R (R Z5356 u36 36) u90 90),Z1439,Z1439⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3501,(R Z7391 u119 119),Z3501,Z3501⟩⟩,⟨⟨Z650,Z4882,Z650,Z650⟩,⟨(R Z1658 u80 80),(R Z5617 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2660 u119 119),(R (R Z6783 u28 28) u80 80),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3692,(R Z7695 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1950 u46 46),(R Z5801 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3018,Z6987,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),Z4371,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R (R Z5192 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2161 u46 46),Z6163,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,Z7210,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4744,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R (R Z5382 u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2441,(R Z6550 u28 28),Z2441,Z2441⟩,⟨Z3547,(R (R Z7482 u80 80) u119 119),Z3547,Z3547⟩⟩,⟨⟨Z696,(R (R Z4920 u20 20) u84 84),Z696,Z696⟩,⟨Z1712,(R (R Z5664 u36 36) u106 106),Z1712,Z1712⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6864,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3741,(R Z7751 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4123 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u117 Z1067 117),(R (R Z5110 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨(R Z3118 u108 108),Z7028,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4447 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R (R Z5252 u36 36) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2258 44),Z6286,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3388,(R Z7295 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4766 u20 20) u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1578 u27 27),(R (R Z5526 u36 36) u114 114),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2501 u108 108),Z6646,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3611,(R Z7529 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R Z4967 u36 36),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u36 36),(R Z5686 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6899,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3789,(R Z7817 u119 119),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7852 u119 119),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z4991 u36 36),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,(R (R Z5693 u36 36) u114 114),Z1794,Z1794⟩,⟨(R u56 Z2834 56),Z6911,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z185,(R (R Z4139 u20 20) u84 84),Z185,Z185⟩,⟨Z1082,(R (R Z5119 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5958,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7038 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4487 u36 36),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1312 u28 28),(R (R Z5271 u106 106) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6318 u80 80),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3415,(R Z7302 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u44 Z564 44),Z4783,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1583,Z5541,Z1583,Z1583⟩,⟨(R (R Z2506 u80 80) u108 108),Z6666,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3618,(R Z7578 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z5022 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,Z5736,Z1863,Z1863⟩,⟨(R u57 Z2938 57),(R Z6931 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z265,(R (R Z4182 u20 20) u84 84),Z265,Z265⟩,⟨Z1121,(R (R Z5147 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2030,(R Z6026 u119 119),Z2030,Z2030⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4568 u106 106) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1386 91),(R (R Z5330 u90 90) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2342 u125 125),Z6407,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,(R Z7357 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z626,(R (R Z4859 u106 106) u107 107),Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5587 u36 36),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2620,(R Z6749 u80 80),Z2620,Z2620⟩,⟨Z3665,(R Z7631 u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3975,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R (R Z5062 u20 20) u84 84),Z882,Z882⟩,⟨(R u117 Z1911 117),(R (R Z5774 u106 106) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),Z6968,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R Z4259 u90 90),Z297,Z297⟩,⟨(R u7 Z1148 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3315 u120 120),(R Z7172 u119 119),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z453,(R Z4651 u114 114),Z453,Z453⟩,⟨Z1464,(R (R Z5364 u90 90) u107 107),Z1464,Z1464⟩,⟨Z2415,Z6507,Z2415,Z2415⟩,⟨Z3519,(R Z7431 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z657,Z4903,Z657,Z657⟩,⟨(R u1 Z1674 1),Z5630,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2665 u119 119),(R Z6829 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3718,(R Z7717 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,⟨Z1023,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z1023,Z1023⟩,⟨Z1957,(R Z5817 u114 114),Z1957,Z1957⟩,⟨(R u57 Z3030 57),Z7002,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4387 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5206 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2198 44),Z6198,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨Z515,(R (R (R Z4752 u20 20) u84 84) u90 90),Z515,Z515⟩,⟨(R u126 Z1536 126),(R (R Z5389 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2451,(R (R Z6566 u28 28) u119 119),Z2451,Z2451⟩,⟨Z3568,Z7493,Z3568,Z3568⟩⟩,⟨⟨Z703,(R Z4931 u114 114),Z703,Z703⟩,⟨(R Z1736 u36 36),(R (R Z5671 u36 36) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),Z6887,(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩,⟨Z3756,(R Z7760 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z762,(R (R Z4996 u36 36) u114 114),Z762,Z762⟩,⟨(R Z1815 u107 107),(R Z5707 u36 36),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2882 56),(R Z6917 u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7054,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4527,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1370 91),(R Z5283 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2318 u46 46),(R Z6337 u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,Z7326,Z3425,Z3425⟩⟩,⟨⟨Z586,(R Z4816 u106 106),Z586,Z586⟩,⟨(R u91 Z1590 91),(R Z5549 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2547 121),(R Z6685 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5030 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u108 108),Z5752,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2942 57),(R Z6938 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R (R Z4187 u20 20) u84 84),Z270,Z270⟩,⟨Z1126,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1126,Z1126⟩,⟨Z2058,(R Z6062 u28 28),Z2058,Z2058⟩,⟨(R Z3234 u64 64),(R Z7097 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4591 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1390 91),(R (R Z5340 u36 36) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2347 u125 125),Z6422,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7375,Z3471,Z3471⟩⟩,⟨⟨Z632,(R Z4867 u106 106),Z632,Z632⟩,⟨Z1641,(R (R Z5592 u36 36) u114 114),Z1641,Z1641⟩,⟨Z2634,Z6761,Z2634,Z2634⟩,⟨Z3674,Z7665,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5066 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1925,(R Z5788 u106 106),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4275 u90 90) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z6130 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3322,(R Z7191 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z461,Z4671,Z461,Z461⟩,⟨(R Z1472 u30 30),(R Z5371 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,Z6521,Z2425,Z2425⟩,⟨Z3527,(R (R Z7446 u28 28) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4910 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5654 u36 36) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),Z6833,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3729,(R Z7738 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5103 u20 20) u36 36) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1965,(R Z5826 u114 114),Z1965,Z1965⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7016,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4419,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨(R u44 Z2245 44),Z6214,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3376,(R (R Z7256 u28 28) u119 119),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4757 u20 20) u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1553,(R Z5401 u90 90),Z1553,Z1553⟩,⟨(R u44 Z2459 44),Z6594,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R Z4941 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5675 u36 36) u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6891 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3775,(R (R Z7767 u28 28) u119 119),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z773,Z5010,Z773,Z773⟩,⟨Z1847,(R Z5715 u106 106),Z1847,Z1847⟩,⟨(R u56 Z2891 56),(R Z6922 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R (R (R (R Z5132 u20 20) u36 36) u84 84) u114 114),Z1104,Z1104⟩,⟨(R u7 Z1997 7),(R Z5990 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7061,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4551,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1375 91),(R Z5292 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2323,(R Z6362 u28 28),Z2323,Z2323⟩,⟨Z3441,Z7337,Z3441,Z3441⟩⟩,⟨⟨(R Z596 u108 108),Z4830,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1595,(R Z5557 u107 107),Z1595,Z1595⟩,⟨Z2576,(R Z6710 u119 119),Z2576,Z2576⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R (R Z5759 u106 106) u107 107),Z1873,Z1873⟩,⟨(R u57 Z2946 57),Z6947,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z6089,Z2074,Z2074⟩,⟨(R (R Z3261 u119 119) u125 125),Z7123,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4600 u107 107) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1426 91),(R (R (R Z5353 u36 36) u90 90) u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2388 126),Z6450,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z7385,Z3491,Z3491⟩⟩,⟨⟨Z646,(R Z4874 u107 107),Z646,Z646⟩,⟨(R Z1655 u80 80),(R (R Z5611 u106 106) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2647,Z6776,Z2647,Z2647⟩,⟨Z3689,(R Z7691 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R (R Z5072 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1945 u46 46),(R (R Z5796 u107 107) u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6981 u119 119),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4291 u90 90) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1182,Z1182⟩,⟨(R u44 Z2138 44),Z6150,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3333,(R Z7200 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4733 u20 20) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1490,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1490,Z1490⟩,⟨Z2430,(R Z6538 u28 28),Z2430,Z2430⟩,⟨Z3533,(R (R Z7451 u28 28) u80 80),Z3533,Z3533⟩⟩,⟨⟨Z686,(R (R Z4914 u20 20) u84 84),Z686,Z686⟩,⟨(R u65 Z1701 65),(R Z5658 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6843 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3737,(R (R Z7747 u28 28) u119 119),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5107 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,(R Z5841 u114 114),Z1971,Z1971⟩,⟨Z3071,(R Z7021 u119 119),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4439,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5245,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2252 44),Z6269,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩,⟨⟨Z548,(R (R Z4761 u20 20) u84 84),Z548,Z548⟩,⟨Z1563,(R (R Z5522 u36 36) u106 106),Z1563,Z1563⟩,⟨(R (R Z2478 u46 46) u64 64),Z6633,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3596,(R Z7524 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4946 u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5681 u36 36) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u62 Z2790 62),Z6895,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3782,Z7806,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,(R (R Z5015 u106 106) u114 114),Z779,Z779⟩,⟨Z1854,(R Z5723 u107 107),Z1854,Z1854⟩,⟨(R (R u56 Z2902 56) u64 64),Z6926,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5140 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6010,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3207 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4559 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1379 91),(R Z5302 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z6394,Z2332,Z2332⟩,⟨Z3451,(R Z7343 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z609,(R Z4842 u36 36),Z609,Z609⟩,⟨Z1606,Z5570,Z1606,Z1606⟩,⟨Z2585,Z6731,Z2585,Z2585⟩,⟨Z3649,(R Z7595 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),(R Z5766 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),Z6957,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,Z4227,Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R Z6099 u119 119),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3294 126),(R Z7134 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z436,Z4624,Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5357 u36 36) u90 90) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2402,Z6498,Z2402,Z2402⟩,⟨Z3503,(R Z7396 u119 119),Z3503,Z3503⟩⟩,⟨⟨Z651,Z4887,Z651,Z651⟩,⟨Z1659,(R (R Z5619 u107 107) u114 114),Z1659,Z1659⟩,⟨(R Z2661 u119 119),(R Z6791 u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3696,(R (R Z7696 u28 28) u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4050 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1951,(R (R Z5805 u107 107) u114 114),Z1951,Z1951⟩,⟨(R u57 Z3019 57),Z6989,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4375 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z5197 u90 90),Z1210,Z1210⟩,⟨(R u44 Z2191 44),(R Z6166 u119 119),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4745 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z5383 u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2443,(R Z6551 u28 28),Z2443,Z2443⟩,⟨Z3550,(R Z7486 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z699 u80 80),(R Z4921 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1718,(R (R Z5665 u36 36) u106 106),Z1718,Z1718⟩,⟨(R u117 Z2755 117),Z6875,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3750,(R Z7752 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1070,(R (R Z5113 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1975,(R Z5855 u114 114),Z1975,Z1975⟩,⟨Z3119,(R Z7030 u119 119),Z3119,Z3119⟩⟩,⟨⟨Z334,Z4463,Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5253 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2261 44),(R Z6298 u80 80),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3390,(R (R Z7297 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4767 u20 20) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1579 u27 27),(R Z5527 u36 36),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6650 u119 119),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3613,Z7539,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),Z4971,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u36 36),(R (R Z5687 u36 36) u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2818 126),(R Z6900 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3799,Z7818,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R (R Z4992 u36 36) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R (R Z5696 u36 36) u114 114),Z1797,Z1797⟩,⟨(R Z2851 u53 53),Z6912,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4142 u20 20) u36 36) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1088,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5962,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7042,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4515 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5275 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z6322 u80 80),Z2295,Z2295⟩,⟨Z3417,Z7314,Z3417,Z3417⟩⟩,⟨⟨Z574,(R (R Z4793 u90 90) u114 114),Z574,Z574⟩,⟨(R u91 Z1584 91),(R (R Z5542 u106 106) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2507,(R Z6670 u119 119),Z2507,Z2507⟩,⟨Z3619,Z7579,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R (R Z5023 u107 107) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1865 u108 108),(R Z5741 u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2939 57),(R Z6932 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R (R Z4183 u20 20) u84 84),Z267,Z267⟩,⟨Z1123,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1123,Z1123⟩,⟨(R u56 Z2044 56),Z6030,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3231,(R Z7085 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R Z4583 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1387 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2344 u125 125),(R Z6410 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,(R Z7359 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z628,(R Z4861 u106 106),Z628,Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5589 u36 36) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6750,Z2623,Z2623⟩,⟨Z3670,(R Z7646 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,(R (R (R Z5063 u20 20) u84 84) u106 106),Z884,Z884⟩,⟨(R u117 Z1914 117),(R (R Z5777 u106 106) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z6969,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4263 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7182,Z3318,Z3318⟩⟩,⟨⟨Z456,Z4665,Z456,Z456⟩,⟨(R Z1469 u30 30),(R Z5365 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2420,Z6510,Z2420,Z2420⟩,⟨Z3521,(R (R Z7434 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R Z4904 u20 20) u84 84),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z5638 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2666,Z6830,Z2666,Z2666⟩,⟨Z3725,Z7730,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1960,Z5818,Z1960,Z1960⟩,⟨(R u57 Z3032 57),Z7003,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4391,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),Z5224,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨Z3372,(R Z7247 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4754 u20 20) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u126 Z1541 126),(R (R Z5391 u90 90) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2452 u107 107),Z6570,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3569,Z7504,Z3569,Z3569⟩⟩,⟨⟨(R Z704 u80 80),Z4935,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1738 u36 36),(R (R Z5672 u36 36) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6888,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3757,(R Z7761 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,(R Z4997 u36 36),Z769,Z769⟩,⟨(R Z1816 u107 107),(R (R Z5708 u106 106) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2884 56),Z6918,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),Z5978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),Z7055,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4531 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1372 91),Z5285,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2319 u46 46),(R Z6342 u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,Z7332,Z3427,Z3427⟩⟩,⟨⟨(R Z593 u80 80),(R Z4817 u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u91 Z1591 91),(R Z5550 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u119 119),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7587 u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u108 108),(R (R Z5754 u106 106) u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2943 57),(R Z6939 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z285,(R Z4191 u90 90),Z285,Z285⟩,⟨Z1127,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1127,Z1127⟩,⟨Z2061,Z6070,Z2061,Z2061⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7118 u28 28),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4595 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),(R (R Z5342 u90 90) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2377 126),Z6430,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z7378,Z3472,Z3472⟩⟩,⟨⟨Z635,(R Z4868 u107 107),Z635,Z635⟩,⟨Z1643,(R Z5602 u114 114),Z1643,Z1643⟩,⟨Z2635,Z6762,Z2635,Z2635⟩,⟨Z3675,(R Z7688 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3995,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5067 u20 20) u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1928,(R (R Z5790 u107 107) u114 114),Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),Z6976,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4279 u90 90) u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1167 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R (R Z7192 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z462,(R Z4687 u114 114),Z462,Z462⟩,⟨Z1475,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1475,Z1475⟩,⟨Z2426,Z6526,Z2426,Z2426⟩,⟨Z3528,(R (R Z7447 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5655 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),Z6834,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3732,(R Z7741 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R (R Z5104 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1966,(R Z5827 u114 114),Z1966,Z1966⟩,⟨(R u121 Z3055 121),Z7017,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4427,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z5234,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2246 44),Z6226,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3378,Z7273,Z3378,Z3378⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1555,(R (R Z5407 u90 90) u114 114),Z1555,Z1555⟩,⟨(R u44 Z2461 44),Z6610,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3593,Z7514,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4942 u90 90) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u106 106),(R (R Z5678 u36 36) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6892,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3776,(R (R Z7768 u28 28) u119 119),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z774,(R (R Z5012 u106 106) u107 107),Z774,Z774⟩,⟨Z1848,(R Z5716 u106 106),Z1848,Z1848⟩,⟨(R u56 Z2897 56),Z6923,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R (R Z5133 u20 20) u36 36) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5994,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3204 126),Z7062,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4555 u106 106) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1376 91),Z5296,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2325,Z6370,Z2325,Z2325⟩,⟨Z3443,Z7338,Z3443,Z3443⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4839 u36 36) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u91 Z1597 91),(R Z5560 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,Z6713,Z2581,Z2581⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5045 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5760 u106 106) u107 107),Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z6951,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R Z4215 u106 106),Z290,Z290⟩,⟨(R u7 Z1135 7),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z6094,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7129 u28 28),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4616 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),Z6471,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7389,Z3498,Z3498⟩⟩,⟨⟨Z647,(R Z4875 u107 107),Z647,Z647⟩,⟨(R Z1656 u80 80),(R Z5612 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2648,(R Z6779 u80 80),Z2648,Z2648⟩,⟨Z3690,(R Z7692 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1948 u46 46),(R Z5797 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4307 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5182 u20 20) u84 84) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2140 44),Z6158,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩,⟨⟨(R Z488 u106 106),Z4734,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1495 u125 125),(R (R Z5380 u90 90) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2435,(R Z6542 u28 28),Z2435,Z2435⟩,⟨Z3534,(R (R Z7460 u80 80) u119 119),Z3534,Z3534⟩⟩,⟨⟨Z687,(R (R (R Z4915 u20 20) u84 84) u114 114),Z687,Z687⟩,⟨(R u65 Z1703 65),(R Z5661 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6845 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3738,(R Z7748 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,⟨(R u117 Z1058 117),(R (R Z5108 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,(R Z5842 u114 114),Z1972,Z1972⟩,⟨(R (R Z3093 u28 28) u64 64),Z7024,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4440,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5247 u36 36),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2254 44),Z6271,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3385,(R Z7293 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4762 u20 20) u84 84) u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1569,(R (R Z5523 u36 36) u107 107),Z1569,Z1569⟩,⟨Z2482,Z6634,Z2482,Z2482⟩,⟨Z3609,(R Z7526 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),(R Z4950 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5682 u36 36),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u62 Z2792 62),Z6896,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3784,Z7810,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R Z5019 u106 106),Z780,Z780⟩,⟨Z1856,(R Z5724 u107 107),Z1856,Z1856⟩,⟨(R (R u56 Z2904 56) u64 64),Z6927,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4170 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6017,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),(R Z7074 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4563 u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1381 91),Z5305,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2334,(R Z6398 u119 119),Z2334,Z2334⟩,⟨Z3452,Z7348,Z3452,Z3452⟩⟩,⟨⟨Z615,(R (R Z4843 u36 36) u114 114),Z615,Z615⟩,⟨Z1614,(R Z5575 u114 114),Z1614,Z1614⟩,⟨Z2586,(R Z6733 u80 80),Z2586,Z2586⟩,⟨Z3651,(R (R Z7596 u28 28) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R Z5059 u20 20) u84 84),Z864,Z864⟩,⟨(R u117 Z1900 117),(R (R Z5768 u106 106) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2952 121),(R Z6961 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4231 u114 114),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),Z6102,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7135 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,(R Z4627 u114 114),Z440,Z440⟩,⟨Z1447,(R (R Z5358 u36 36) u90 90),Z1447,Z1447⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨Z3505,(R Z7400 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z652,Z4888,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5624 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u119 119),Z6795,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3707,Z7698,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4051 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z954 91),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1953,(R (R Z5806 u107 107) u114 114),Z1953,Z1953⟩,⟨(R u57 Z3020 57),(R Z6994 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4379,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5198 u90 90) u106 106),Z1222,Z1222⟩,⟨(R u44 Z2194 44),(R Z6174 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4749,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R (R (R Z5384 u90 90) u107 107) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2448 u107 107),(R Z6558 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3563,(R (R Z7488 u80 80) u119 119),Z3563,Z3563⟩⟩,⟨⟨(R Z700 u80 80),Z4926,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1729,(R (R (R Z5666 u36 36) u106 106) u114 114),Z1729,Z1729⟩,⟨(R u117 Z2764 117),Z6884,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3752,(R (R Z7753 u28 28) u119 119),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1076,(R (R Z5114 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1976,(R Z5862 u114 114),Z1976,Z1976⟩,⟨(R Z3120 u108 108),Z7034,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z4467,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1296,(R Z5258 u106 106),Z1296,Z1296⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6306 u80 80),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3405,(R Z7299 u80 80),Z3405,Z3405⟩⟩,⟨⟨Z557,(R Z4768 u90 90),Z557,Z557⟩,⟨(R u91 Z1580 91),(R Z5530 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6653,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3615,Z7547,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z4973 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1789 u36 36),(R Z5688 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2830 56),Z6905,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3818,Z7830,Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30657 ok30657)
