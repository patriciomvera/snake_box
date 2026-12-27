import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31843 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 972885278631592004) (lf 90117)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1026930672914841672) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 828753600296828940) (lf 7315742765) (lf 7315742765))) (node (node (lf 900799099506311300) (lf 9060401192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 1026930672914726952) (lf 103915460059301) (lf 103915460059301)) (node (lf 981901281160872082) (lf 666609718516678668) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 882786896194338836) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1116987273641803820) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 666607517010395144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 972862187813208090) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 704536) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644342851) (lf 15435907174) (lf 6644342851) (lf 6644342851)) (node (lf 7181492323) (lf 7453367386077380771848) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 7305793448880598712356) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 100064886702087) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 900805693153017884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181393995) (lf 9150620998433449492552) (lf 7181393995) (lf 7181393995)) (node (lf 1958063) (lf 76972793921548) (lf 1958063) (lf 1958063))) (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1117012562409111592) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 1103489670777962516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958573) (lf 747680004065984534) (lf 958573) (lf 958573))) (node (node (lf 46730922074131) (lf 126453166162006) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 8191029983444245594120) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 101166210138144) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521677) (lf 954873077803057176) (lf 51129505521677) (lf 51129505521677)) (node (lf 6778691653) (lf 9150566945342316298294) (lf 6778691653) (lf 6778691653)) (node (lf 1099004218327990436) (lf 972852293282758664) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 999900283486847014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 125353386082328) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285399777292) (lf 1026937270387376212) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 679987) (lf 7305604288900155785236) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 1958063) (lf 125355869110316) (lf 1958063) (lf 1958063)) (node (lf 48934106603545) (lf 134702523793446) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 747680006884605974) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 1117019160754192486) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 13422477384) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 74773770272776) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 909835981346619424) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 126450683002904) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 9150566947541339553850) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 666609717644263436) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 909828291610361904) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 1008892087498440732) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 15301640232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 9150593986731289870426) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 6125057704176870785044) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 100064887128118) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 900814490588217388) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 5534653800828964536328) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 909809593470238742) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 123151745089560) (lf 48929945346057) (lf 48929945346057)) (node (lf 1532079) (lf 15301640278) (lf 1532079) (lf 1532079)) (node (lf 53332690018337) (lf 747672311913824264) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440961) (lf 7969741127546529169444) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919787536) (lf 85767678656540) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 8265096213702441074752) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 693631313797922828) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 108864000032838) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 999907975236288582) (lf 155659)) (node (lf 88255274378863047984037892) (lf 136349911810076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527523827993837576) (lf 8265123239698251857992) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941733) (lf 7305703363693911605260) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 125353654517800) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1026937269984591912) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 1103472078054785036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 7969885233938512265236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 5682272789415183171592) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 101165405175834) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 15435874328) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 900819986804178998) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 891802893152731172) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 9328459800) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 900805694495195164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 1035944469373567060) (lf 119860392116362) (lf 119860392116362)) (node (lf 15973843120) (lf 675621310113693716) (lf 15973843120) (lf 15973843120))) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035953265466703912) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 101165137092630) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 891795194289324054) (lf 2007261) (lf 2007261))) (node (node (lf 46731190509573) (lf 1008926172627337306) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414197357163397146) (lf 12483117114) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 794717) (lf 6125012661583527231496) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 91266444738592) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1026930672914726936) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 7822284280641524072506) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391796839) (lf 666609712812425228) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490139) (lf 891803991053746214) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 9329000472) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 11543085096) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 1008926169741606998) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 693635713455046676) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 7379517379178834346028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 134703463465030) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 101165136740374) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 774704900767711256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 126457259802696) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 7305649318299359805448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 108858631045152) (lf 3408183) (lf 3408183))) (node (node (lf 1302683) (lf 119853881704472) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768226848774) (lf 1035930175990972474) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 7231799293808627335180) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 882802289357127728) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 85771235967004) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1026920777309929512) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 1117012562409242714) (lf 6510223433) (lf 6510223433)) (node (lf 8121147495) (lf 7305658332095684329492) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1008908580441292858) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 8412670155297269645356) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 7305541231908302716936) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 82470352060438) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 136347495235608) (lf 48930482233353) (lf 48930482233353)) (node (lf 864793395251757214) (lf 123159932829786) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 12986944728738600517712) (lf 828759097586614280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162439) (lf 7453250307880231714852) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 1116978477548240924) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 9150593972437638709312) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004648) (lf 792710503452639244) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309935) (lf 111063023288394) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 972888577166475338) (lf 548883)) (node (lf 125355869642914) (lf 8264979100320919928860) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 9150566955237920948296) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 101164465848332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 614411) (lf 136348502523944) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 119852807929896) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237843) (lf 1103492968776024076) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905708437688) (lf 972858889278717972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 6272568599774962565128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 972862188887408666) (lf 3522845) (lf 3522845))) (node (node (lf 8043618171440365453450) (lf 900822184887795736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 900819988146356278) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 891787499989942280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 828759099599880230) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 105562176487448) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 8486457122796149047324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241738821) (lf 8412697198885266473044) (lf 6241738821) (lf 6241738821)) (node (lf 958563) (lf 675621313334919188) (lf 958563) (lf 958563))) (node (node (lf 774704907278172292) (lf 14228217940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 16443179040) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 82470351667222) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670547) (lf 123154631311456) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648923) (lf 12885606464) (lf 103916399648923) (lf 103916399648923)) (node (lf 761885) (lf 747672307484590088) (lf 761885) (lf 761885)) (node (lf 3162411) (lf 108863999754272) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 116554004594712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404162) (lf 8265042167208377647162) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808365639) (lf 6493920523659648335884) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 999890383721447462) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 12214255656) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989323) (lf 1117012562409111638) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 792714901499150356) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 900819990092513334) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 837764094462738476) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 134704671424600) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 100065692762246) (lf 85767678558232) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953542815) (lf 119860995244116) (lf 12953542815) (lf 12953542815)) (node (lf 15101321435) (lf 6272640657369000624136) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 6979977248) (lf 3359035) (lf 3359035))) (node (node (lf 1826975) (lf 1117015860944044056) (lf 1826975) (lf 1826975)) (node (lf 127007486173379) (lf 8043681241621995257920) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720617126) (lf 675616916899020812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424615) (lf 96764003221552) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 102261695397928) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362289702) (lf 1035922479141011500) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136354476007636) (lf 5682263782215928414216) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195157) (lf 747682203089240090) (lf 3195157) (lf 3195157))) (node (node (lf 10330573015638421438472) (lf 1008900880973791256) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 21475368992) (lf 136354072559706) (lf 21475368992) (lf 21475368992)) (node (lf 123709958095064) (lf 792708308187611144) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293511) (lf 792723701350400036) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 8264916049926136627228) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 8043735289215570313288) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 909804095509102604) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 122058139566174) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 999917871512141912) (lf 1138821)) (node (lf 125355869642884) (lf 8486367050803601473564) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760746303624) (lf 8486529204579442917448) (lf 118760746303624) (lf 118760746303624)) (node (lf 1958119) (lf 7453376395475658784780) (lf 1958119) (lf 1958119))) (node (node (lf 1663115) (lf 1008900883591462956) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 136347495612456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237829) (lf 693635714730115092) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007723) (lf 6125012669280108625942) (lf 1007723) (lf 1007723))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 105565599039546) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 7305586267904576503816) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 891802890870751264) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 981890277923356696) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899512387) (lf 1035927976699150390) (lf 4899512387) (lf 4899512387)) (node (lf 107598678076773038304034852) (lf 8191264170624869285896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408215) (lf 891813892429758502) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 9060401176) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 9150566931048665137180) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529797) (lf 8486511196778003169364) (lf 7315529797) (lf 7315529797)) (node (lf 1007715) (lf 6125012668180596998164) (lf 1007715) (lf 1007715))) (node (node (lf 647179) (lf 14630871130) (lf 647179) (lf 647179)) (node (lf 1433771) (lf 116559775957036) (lf 1433771) (lf 1433771)) (node (lf 1777753) (lf 111058526748704) (lf 1777753) (lf 1777753)) (node (lf 2023647) (lf 7453223278585886048278) (lf 2023647) (lf 2023647))) (node (node (lf 116558702747794) (lf 1035953267949748324) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550758555) (lf 126456722931776) (lf 12550758555) (lf 12550758555)) (node (lf 15101305045) (lf 909801896485847048) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 891820483057057824) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 1117009263874179096) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 8486457139288823463994) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 7453151215494289850380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440993) (lf 101166479114282) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 900805696441352220) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1035953265466703958) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 909808493555613716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 8265006130714777223212) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865689) (lf 134703328395332) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 7453376400973216923670) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 327704) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581215) (lf 14227947604) (lf 1581215) (lf 1581215)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (node (lf 3506491) (lf 828753601907441700) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293657) (lf 10469310492) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177416278150) (lf 900825485704495168) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273498665) (lf 828747003226963980) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 107764488405060) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605869320014209030) (lf 105562444922920) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532857727317475340) (lf 1026926274868150312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 134702523547656) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 101165002522644) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 1026926277217255488) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1008900881645305900) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 828743704423596040) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 882790193923620890) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 12482723864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 136354475212896) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101296856) (lf 972878683709308936) (lf 15101296856) (lf 15101296856)) (node (lf 3342667) (lf 972878685588357156) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 109961632350236) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 954873079279550536) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 76972793528332) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3252619) (lf 891820485338775620) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 999906876395864132) (lf 155653)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1035937872303800392) (lf 57729796874249) (lf 57729796874249)) (node (lf 893029) (lf 7305658327697637818380) (lf 893029) (lf 893029))) (node (node (lf 109960357789828) (lf 9328836648) (lf 109960357789828) (lf 109960357789828)) (node (lf 95119232770189) (lf 1035937872303685672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 66528440295513) (lf 882786897804951572) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812111379) (lf 1008916277022687304) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 7969660047360073564168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162395) (lf 828753601236353050) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 14630469656) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 882780299124572168) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 882795692287361060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 85770966892568) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 8043681221830785957916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1117002666804592712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 972854492306014220) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 12483354682) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719403) (lf 1026943867054456872) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 134700107169812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 792716001010778134) (lf 893021) (lf 893021))) (node (node (lf 46731190509587) (lf 9329000534) (lf 46731190509587) (lf 46731190509587)) (node (lf 32439015923739) (lf 123157785346106) (lf 32439015923739) (lf 32439015923739)) (node (lf 761947) (lf 675614717875765256) (lf 761947) (lf 761947)) (node (lf 3211559) (lf 891803990382395424) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875818004) (lf 109956934729752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 117111478853827) (lf 8486511180285328752694) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 999873891047030792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391835) (lf 101166210678822) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 126452897726488) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1026906484061798428) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802430476) (lf 1035944469642133588) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 111830139851395718072385586) (lf 7453178241490100633620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 15436177510) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 101166210834470) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 747680008495218710) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 136348502524010) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107357) (lf 119860189937736) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034775) (lf 6125057697579801018376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 108857020432416) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 7114244120) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 8412724206189379584058) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 8781316788803793485836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 972878686393663536) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 1008892087766876188) (lf 581639) (lf 581639)) (node (lf 837765199746654346) (lf 15435874344) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714439) (lf 1026940568922259546) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7453223277486374420500) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 954865384912748602) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 103971162662587912732344344) (lf 5682227753418909384712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162383) (lf 7969903249436533407766) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 125351036780568) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532063) (lf 15435874390) (lf 1532063) (lf 1532063)) (node (lf 53332689952801) (lf 8781397851398063046664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506497) (lf 8191102056431446442020) (lf 3506497) (lf 3506497))) (node (node (lf 87046201075363972785569808) (lf 1008892084880736284) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729259987013) (lf 954868681233039424) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738601) (lf 7969687071156861091852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162479) (lf 1071965575314260038) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 108858631127110) (lf 286731)) (node (lf 125905692565667) (lf 7379517370382741323804) (lf 125905692565667) (lf 125905692565667)) (node (lf 99135754527527676485877768) (lf 8412697192288196706376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941677) (lf 792710507210866700) (lf 1941677) (lf 1941677))) (node (node (lf 106507) (lf 126452897726504) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 1035944469373550632) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974708232082422267924) (lf 134702523580428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988130267224) (lf 891794097059708948) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659219) (lf 116557292945492) (lf 10134659219) (lf 10134659219)) (node (lf 12282290327) (lf 12214517814) (lf 12282290327) (lf 12282290327)) (node (lf 121510733373595) (lf 675614713043927048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 882790196339834906) (lf 3326235) (lf 3326235))) (node (node (lf 6862900449933387776138) (lf 868376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 891787498379329544) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 90166933454884) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 1105944) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 116555346788436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973843120) (lf 6124994653782087483412) (lf 15973843120) (lf 15973843120))) (node (node (lf 702640716170477700) (lf 13422878792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 125351439925288) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 765696606900404250) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007229) (lf 82468741054486) (lf 2007229) (lf 2007229))) (node (node (lf 10182728842672787832836) (lf 119856096428122) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104749883086422042) (lf 136351925076026) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 828747002958528520) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 891806189405683744) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186389) (lf 1035937872303685656) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853765) (lf 7822320309438543102010) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 6051198665889813790732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539291) (lf 891803992664358950) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 85770966990876) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1026915279751708712) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 1026940568519524438) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 738671705165398036) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 7822239236948668891180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106505241) (lf 134703731900490) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 10469212184) (lf 100615985488019) (lf 100615985488019)) (node (lf 864795044787617948) (lf 13422641224) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393488019486) (lf 738665111048454152) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424567) (lf 972888576092618784) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 1026943867054456856) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1116994970223198266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 7305586270103599759372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 882802290967740464) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 94567328481320) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 900822184887795752) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 8486529217773582450784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 7453232284685629177876) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 1026922978950807610) (lf 2214731785) (lf 2214731785)) (node (lf 837769598262853778) (lf 954857686116761644) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930377) (lf 7453115184498247565320) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 972859989864153110) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421454868) (lf 11543085080) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1581121) (lf 125358956118106) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 7305703361494888349704) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 765702103586127908) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 101164465258508) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342703) (lf 118759604551760) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 999910174930747466) (lf 548899)) (node (lf 1026915284114751620) (lf 7379562406379015110684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 8486511190180933402696) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493627121710) (lf 7305793435686459179020) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1155211) (lf 136348770959400) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 123151745466408) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 134699570298892) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 81370840432660) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 1008922874092453972) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 126456051843126) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 6493929528659879837704) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 747687700647411744) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 102260353220632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 8265096208204882935862) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 8781541966586139164680) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 7305703377987562766374) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 954848890023739420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480645) (lf 981901274113589332) (lf 7315480645) (lf 7315480645)) (node (lf 1007735) (lf 7969669061156398088212) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 1106006) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 102266124582956) (lf 1450159) (lf 1450159)) (node (lf 52232641372183) (lf 12349038624) (lf 52232641372183) (lf 52232641372183)) (node (lf 134156258083004) (lf 1071939182068498454) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 117108525670533) (lf 1117015860944044039) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399583387) (lf 119859653066816) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 101164196823048) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 12348686368) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873428) (lf 981901273039798296) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 954873085387358340) (lf 8412616119798322495546) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 56631493189671) (lf 828743704692031500) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342687) (lf 7305703380186586021930) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 12482723880) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1026943867054456918) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 101165002129428) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 954863185889493046) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8486340038001930223660) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 134705074077790) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529))) (node (node (lf 100066162565254) (lf 1035913683047514136) (lf 100066162565254) (lf 100066162565254)) (node (lf 1581243) (lf 123159530176596) (lf 1581243) (lf 1581243)) (node (lf 15101321423) (lf 6494001586253917896712) (lf 15101321423) (lf 15101321423)) (node (lf 3391803) (lf 118754235842592) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732825) (lf 126450951569432) (lf 35736342732825) (lf 35736342732825)) (node (lf 927851487757353094) (lf 8265042170506912530496) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 6051225687487578062860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 909834889216999492) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886702120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 105558888153128) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1035953265735155812) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 765693305882492948) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 900825487650652224) (lf 5436088337) (lf 5436088337)) (node (lf 1396180759362289686) (lf 981879283881033772) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136354006204616) (lf 666607513789169672) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 765696601867157530) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1035922479140667416) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 125359358771296) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958095064) (lf 891813890416492552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 891813892295540772) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 100066027552796) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 8265096218100487585864) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 76971182915596) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 130854232637544) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 864776897476165660) (lf 56628003282983) (lf 56628003282983)) (node (lf 118760746287240) (lf 1026930673317609544) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911055) (lf 891789697402585100) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 1026915282369413164) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1008926169741606952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510599237781) (lf 81372115107860) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007707) (lf 7305604289999667413014) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 123154362794070) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 109963645616186) (lf 16644513974) (lf 16644513974)) (node (lf 999919527894007962) (lf 7453160220494521352200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326241) (lf 999889283538255904) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 1026926274868150296) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704851525) (lf 1116992771199778870) (lf 5704851525) (lf 5704851525)) (node (lf 125909316706469) (lf 972852292208951304) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 909828290939273254) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 119855827861528) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8412724189696705167388) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436383245) (lf 1008922871877861460) (lf 5436383245) (lf 5436383245)) (node (lf 1007699) (lf 6272586620770541846548) (lf 1007699) (lf 1007699))) (node (node (lf 385031) (lf 15033491552) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 134702523777060) (lf 53332287348821) (lf 53332287348821)) (node (lf 1958111) (lf 738672809240461334) (lf 1958111) (lf 1958111))) (node (node (lf 116558232961156) (lf 125353654567012) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 12885770304) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 74772159660040) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 107757508788256) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 119852807929880) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404100) (lf 954865382698156090) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563847118798886) (lf 666609716033650700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490145) (lf 891806190077001770) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 900805696709787676) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 704552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 126450951569494) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 81369229426708) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 1008906381418037302) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 864785693569187884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 134703328591940) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 891795194960723990) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 105557411561496) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550856879) (lf 136353669906516) (lf 12550856879) (lf 12550856879)) (node (lf 1008928926708908190) (lf 7453232278088559411208) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 7305658340891777351716) (lf 3522875) (lf 3522875))) (node (node (lf 87045020344130017658339344) (lf 819740897712603164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 9150485886046581620800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 7231817308207136849932) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 909835988728627270) (lf 3359083) (lf 3359083)))) (node (node (node (lf 110510650499205) (lf 109960223064104) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532859376786243596) (lf 1116998268757737512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 972878684514615316) (lf 2023655) (lf 2023655))) (node (node (lf 11879456905) (lf 1035933476472012864) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 1026915280154820652) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 7231790284410349322248) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 891797393312579610) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 12885426200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115490054320) (lf 126459138850916) (lf 106115490054320) (lf 106115490054320)) (node (lf 1859683) (lf 101164197412872) (lf 1859683) (lf 1859683)) (node (lf 3440973) (lf 999900283352629284) (lf 3440973) (lf 3440973))) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 828752500785184780) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 909834883848290372) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 909835983359918150) (lf 286725)) (node (lf 55528357437477) (lf 126454307012636) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745161) (lf 109958277021768) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 828755799320117260) (lf 7315693613) (lf 7315693613))) (node (node (lf 109960827576454) (lf 123154362794024) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739125901) (lf 116554004594728) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 666609718919331852) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 7453376399873705295892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422724115) (lf 1035937874518523976) (lf 3422724115) (lf 3422724115)) (node (lf 12282388647) (lf 105565330604086) (lf 12282388647) (lf 12282388647)) (node (lf 104576584816600607743361050) (lf 8191020976244990836744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 828755800259641370) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 15033171992) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 16643981418) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7969876220142187741192) (lf 15369789635) (lf 15369789635)) (node (lf 3260753) (lf 882795693897973796) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597575) (lf 85771235328024) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 8265042150715703230492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113263322349706) (lf 1008922871206690900) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040960177) (lf 999876090070286348) (lf 16040960177) (lf 16040960177))) (node (node (lf 95118293082253) (lf 12483387450) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 1035951066443415592) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1103472078725873686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711434936395595868) (lf 101165136347158) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46731190542357) (lf 136348502523990) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357163462698) (lf 125356808634426) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 6241869853) (lf 8781325793804024987656) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 91264834125856) (lf 3227943) (lf 3227943))) (node (node (lf 10478164982626875817996) (lf 981894675969933336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125907571876035) (lf 9150593966940080570422) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820014244) (lf 5534689831825006821388) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440987) (lf 1071957877524906022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 126453166161944) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 9150620974244193681436) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9150621005030519259220) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 693635711844433940) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 1106026) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 11543593004) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769431) (lf 134702523826218) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7305676347593705472022) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 136348770959466) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 6493992579054663139336) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 972886377069330464) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 136347495612440) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 8486529196882861523002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 101166881767472) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 1122439) (lf 1122439)) (node (lf 837764100167843978) (lf 868392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040845519) (lf 1035947768177016922) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 738671709728833556) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 102263910219834) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 954857684774584364) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 630578716770140168) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 909809595080851478) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 126450682626072) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499311) (lf 868438) (lf 1499311) (lf 1499311)) (node (lf 53332555735073) (lf 828755799051681800) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522881) (lf 747687705076613156) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1026926274868330560) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 738667307118886924) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244399) (lf 111063023091786) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 972886378143219782) (lf 548875)) (node (lf 125905692565637) (lf 7822239228152575868956) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 8486484168583169130568) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 891813890684928012) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 126453166161960) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 116555346772008) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726246480931749908) (lf 101164466003980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775325369) (lf 909808493958610964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 116557561380948) (lf 10403094675) (lf 10403094675)) (node (lf 16577388711) (lf 119858981978166) (lf 16577388711) (lf 16577388711)) (node (lf 122610245066955) (lf 6051207670890045292552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 891797393983979546) (lf 3391773) (lf 3391773))) (node (node (lf 8043492070650799079562) (lf 16643981336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 8265042165009354391606) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 7969885227341442498568) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 999889284209819684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1138712) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 8043735265026314502172) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 1117009263874195540) (lf 5436432453) (lf 5436432453)) (node (lf 1949872) (lf 828744804740546580) (lf 1949872) (lf 1949872))) (node (node (lf 774698310208405636) (lf 13422911560) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 126450951569448) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 134702523695130) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 972859988789952534) (lf 1941725) (lf 1941725))) (node (node (lf 83418980732527781374738436) (lf 1026943869403299936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107371) (lf 109964048269376) (lf 12685107371) (lf 12685107371)) (node (lf 761941) (lf 7305604282303086018568) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 891809487940616224) (lf 3457321) (lf 3457321))) (node (node (lf 103914386186381) (lf 109958276907032) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571875973) (lf 900822185827434554) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 6124985642184786214924) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211615) (lf 91266445082662) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 85771235426332) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 94565113888808) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 1035947767908483158) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 747678904554356756) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 837769595577647158) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 8486322023603420708908) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 111063023444042) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 101165136936982) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 900805692213133336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953542839) (lf 136352864600136) (lf 12953542839) (lf 12953542839)) (node (lf 12913148743045081579550) (lf 8191093033839028895752) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506487) (lf 111057654333472) (lf 3506487) (lf 3506487))) (node (node (lf 1302679) (lf 1035951066443415576) (lf 1302679) (lf 1302679)) (node (lf 127007083520195) (lf 7822320312737077985344) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 7453160222693544607756) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 891809488611885104) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 1105960) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1026922976333217832) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 747678908983590932) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 1035930178205564986) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1008900880974135340) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554312) (lf 630578719991365640) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 999881587628425238) (lf 3326223) (lf 3326223))) (node (node (lf 10330573011789929414664) (lf 864785690750451736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926222913568) (lf 126458467762266) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 792708306576998408) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227975) (lf 828759099465662500) (lf 3227975) (lf 3227975))) (node (node (lf 6644129827) (lf 7084324429206577840156) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 1026926275271098432) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757367775272) (lf 882782497342226444) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3482023) (lf 12348883024) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 118754235842640) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 7822284264148849655836) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760746303684) (lf 1008916274808094792) (lf 118760746303684) (lf 118760746303684)) (node (lf 1648378493358686254) (lf 882782498147827724) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1269899) (lf 11543863340) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 125351037157416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530389) (lf 1103503963892465676) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 972858890352525332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 1035944471588290644) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 12214681654) (lf 12886417590) (lf 12886417590)) (node (lf 999920078253867162) (lf 828744803935240200) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 792723697592205344) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 954868679756480536) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 909801896888844296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 792724800862027814) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 116557292929048) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1008892084881113116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5033730061) (lf 9150566961834990714964) (lf 5033730061) (lf 5033730061)) (node (lf 974947) (lf 675621314945531924) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 1138774) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 105564659515436) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 134703328296992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577847519) (lf 6272631657866327261206) (lf 16577847519) (lf 16577847519))) (node (node (lf 85771907383428) (lf 1117015861950873696) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824107) (lf 123158187999296) (lf 12550824107) (lf 12550824107)) (node (lf 14832853205) (lf 882780298318970888) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 118759604551712) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651873420) (lf 1008922871206674456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026930679425286276) (lf 8486403096093294919738) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 792726999885283370) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 819740903416971292) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 12885426216) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 1035951066443415638) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 882786895388737556) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 100064886964278) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 837764095804915756) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 16443179112) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 7969876227838769135638) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 85769020735512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581239) (lf 125358553464916) (lf 1581239) (lf 1581239)) (node (lf 15101321375) (lf 828753600028393480) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 122052770775072) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777241) (lf 136347495776280) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 8412616123096857378880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 6125012663782550487052) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 107764488208452) (lf 3228009) (lf 3228009)))) (node (node (node (lf 79791760605864921497911300) (lf 102263909990440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292772) (lf 981890277923356712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 1117018059967381604) (lf 5839151123) (lf 5839151123)) (node (lf 2040055) (lf 891813891221798932) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 954868683179196480) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 8412724198492798189612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007624) (lf 6124985639985762959368) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 792718200034033690) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 1116987273641295896) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559225) (lf 126458870415456) (lf 12953559225) (lf 12953559225)) (node (lf 15101313244) (lf 909828288926007304) (lf 15101313244) (lf 15101313244)) (node (lf 3457353) (lf 909828290805055524) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 102265050841116) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 8412670170690432434248) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 972854491231813644) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473779) (lf 891820483728162884) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 9150449837458353291292) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 891789699013197836) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946263557) (lf 1116987274916986924) (lf 1946263557) (lf 1946263557)) (node (lf 8707709974640019669132) (lf 1035947767908483112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307415701) (lf 1103472078591655956) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007675) (lf 7453178242589612261398) (lf 1007675) (lf 1007675))) (node (node (lf 7748434236364146507923) (lf 123154631229526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 116560715481146) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 675614716265152520) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 90166933094432) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 105560230330392) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778593349) (lf 8412697182392592056374) (lf 6778593349) (lf 6778593349)) (node (lf 1099008066820260036) (lf 999873890375827464) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490135) (lf 101166210482214) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 123154362794008) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 8486511165991677591580) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529741) (lf 9150593983432754987092) (lf 7315529741) (lf 7315529741)) (node (lf 1007667) (lf 828747003763834900) (lf 1007667) (lf 1007667))) (node (node (lf 385055) (lf 15033524320) (lf 385055) (lf 385055)) (node (lf 1433767) (lf 119858310889516) (lf 1433767) (lf 1433767)) (node (lf 48934106603593) (lf 1103500666968145956) (lf 48934106603593) (lf 48934106603593)) (node (lf 16510730462) (lf 828753600967917590) (lf 16510730462) (lf 16510730462))) (node (node (lf 954848892909928580) (lf 1117018061242564708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 136352327729216) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 972852292208558088) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 972885277557686304) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 123151745466392) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1008908577555529786) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 7969660049559096819724) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3514795) (lf 891806191687614506) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 14630469672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1117019159478976598) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 972858889278324756) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 1035927978913873974) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 108859906392134) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 8191246163922941165590) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 5771690008) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550856863) (lf 14630469718) (lf 12550856863) (lf 12550856863)) (node (lf 1843297) (lf 747672310303211528) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 87046200935750735069642768) (lf 864776894657396764) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 954868679890862144) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 7305604284502109274124) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 108863999836230) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79174032212100) (lf 109960491499560) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 954873077803057192) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103490769484300296) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 101165002719252) (lf 2023607) (lf 2023607))) (node (node (lf 96766755176584) (lf 109960223178824) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416639143) (lf 9150611975841031946284) (lf 12416639143) (lf 12416639143)) (node (lf 52232909840411) (lf 7305577260705321746440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 909811792090497050) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 13422362648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 15301689444) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 101166076461092) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 10469687324) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 981894675970048072) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742821) (lf 7305649320498383061004) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 972885277557784644) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 972886377069412422) (lf 548869)) (node (lf 10773096719422698307588) (lf 10469851164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527527676485877828) (lf 1117002666804428872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 892973) (lf 765688909446594572) (lf 892973) (lf 892973))) (node (node (lf 109960827576452) (lf 123154631229480) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915728511141) (lf 1008922871206674472) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 134699569905676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583272) (lf 891794095449096212) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570207763) (lf 1117002667811340360) (lf 5570207763) (lf 5570207763)) (node (lf 12282388631) (lf 109963377180726) (lf 12282388631) (lf 12282388631)) (node (lf 122610379350171) (lf 666607518621007880) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 909828290133966874) (lf 3244315) (lf 3244315))) (node (node (lf 120407194820755) (lf 15301640216) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 9150422830154240180278) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 882780300735184904) (lf 15369789603) (lf 15369789603)) (node (lf 3293521) (lf 891802891542118436) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204363) (lf 9060024344) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 8486403079600620503068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860593516682) (lf 1026937269984608340) (lf 119860593516682) (lf 119860593516682)) (node (lf 1949932) (lf 5682272796012252938260) (lf 1949932) (lf 1949932))) (node (node (lf 95118293049477) (lf 12886007872) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 134702523662358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 882787994900365334) (lf 2007277) (lf 2007277))) (node (node (lf 46730922074117) (lf 136348770959446) (lf 46730922074117) (lf 46730922074117)) (node (lf 1414197357163462682) (lf 126456320278586) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 6510321749) (lf 693629111553441800) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 999890383049900064) (lf 3260711) (lf 3260711))) (node (node (lf 10478164980977407000588) (lf 1008916274136809496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182403) (lf 8486529194683838267446) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 7305793449980110340134) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 9060565016) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1116978477548781596) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1117009263874359380) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 7969687075554907602964) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 1138794) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 136350985551916) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348761) (lf 134703329247300) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 85764591550488) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953559197) (lf 125357748158536) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001951) (lf 828752500516749320) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 999907975236206624) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 1035947767908483096) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1026922976736215098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 675616912067182604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7305793455477668479024) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 1035913685531148316) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 16643981352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465225) (lf 9150621008329054142554) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 981886982677020730) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8043735273822407524396) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 7231754255613330292744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 972859988790345750) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 7113867288) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499295) (lf 16643981398) (lf 1499295) (lf 1499295)) (node (lf 53332287299617) (lf 7305676339897124077576) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 828755800930730020) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 85769020833820) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1008911876761583680) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 765688905285763084) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 972888582535184458) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 999907975907491910) (lf 286739)) (node (lf 94569074278532) (lf 9150404801462079504412) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 981894677043822664) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 972878683977744396) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 9329000488) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1117009263874179112) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 1103489670241091596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708437720) (lf 909808495569223700) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013707411) (lf 981901276328181844) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 123157516910646) (lf 16577388695) (lf 16577388695)) (node (lf 122610245066907) (lf 6124994647185017716744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7969903251635556663322) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539944263818) (lf 864793387331960856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 8412616117599299239990) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 828755801064947750) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 100064618266648) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8265096193911231774748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436432397) (lf 8265123246295321624660) (lf 5436432397) (lf 5436432397)) (node (lf 1933488) (lf 7305586274501646270484) (lf 1933488) (lf 1933488))) (node (node (lf 774704907479523466) (lf 14228185172) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 136347495776296) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 134701180551200) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 999881586956828694) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046451145187332) (lf 1035951068658057312) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685107355) (lf 116561118134336) (lf 12685107355) (lf 12685107355)) (node (lf 6241820701) (lf 738665108095631368) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 96764002959392) (lf 3522857) (lf 3522857))) (node (node (lf 846763051944411276) (lf 1117002666804314136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182341) (lf 8043681238323460374586) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 6272559594774731063308) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244383) (lf 972868785957175334) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 774704906874748956) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929608) (lf 1116987273641295912) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5302214727) (lf 119853881704534) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 765693303332274196) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 864791193073483830) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 7379535393577343860780) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 16443179088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 86871553228934) (lf 954848888546885656) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953542831) (lf 14227783764) (lf 12953542831) (lf 12953542831)) (node (lf 123710025195727) (lf 738665112659066888) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 118753162035232) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 123152416636952) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 900825484362317888) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 675616915288408076) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408231) (lf 891809490222497840) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40134926082057) (lf 1138728) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 1035930175722176552) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1035951066711900256) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 828755799856988180) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 102263910383674) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 1026915279752052780) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671304) (lf 5534689829625983565832) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178773) (lf 738675003700281370) (lf 3178773) (lf 3178773))) (node (node (lf 10330573015638421454856) (lf 954857684640038936) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 21475369008) (lf 14630600794) (lf 21475369008) (lf 21475369008)) (node (lf 123710025212121) (lf 8191147077034557440008) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260743) (lf 7305703376888051138596) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 7379472334386467536924) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 954873077937373256) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757233557544) (lf 891789696731185164) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3359091) (lf 118759604682840) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 122052770775120) (lf 1106053)) (node (lf 1026915284114751620) (lf 8265006121918684200988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514207752328) (lf 9150593976835685220424) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503516619794991923246) (lf 882782499758440460) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1400971) (lf 837764098019508268) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 126450683002920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117112149942421) (lf 1103464382010146836) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905573990584) (lf 999880488116797460) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161207443) (lf 116557561544788) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 136351656640566) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 7231799291609604079624) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 101166075904032) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 105558888153112) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 981884780365398070) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 7969903241739952013320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359063) (lf 882806693175001126) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 116557561364504) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8265123215508996046876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787973) (lf 8412724220483030745172) (lf 6241787973) (lf 6241787973)) (node (lf 974931) (lf 6051225691885624573972) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 14630838362) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 134703462531104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023663) (lf 7305649325995941199894) (lf 2023663) (lf 2023663))) (node (node (lf 954848892909928580) (lf 1117015862219309152) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824091) (lf 125357211287616) (lf 12550824091) (lf 12550824091)) (node (lf 14832853149) (lf 891787497707929608) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 12348882976) (lf 3326251) (lf 3326251))) (node (node (lf 990895282651824268) (lf 116555346771992) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412670170696942895236) (lf 9150485882748046737466) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427854647335) (lf 7305577262904345001996) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408225) (lf 909828291207708714) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 13422362664) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 891794094777696276) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 981884783653765174) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 7822284272944942678060) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 134706147819630) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 882787997316579350) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 1116978477548142616) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581231) (lf 126458065109076) (lf 1581231) (lf 1581231)) (node (lf 14967070927) (lf 7231871349203642138632) (lf 14967070927) (lf 14967070927)) (node (lf 3473723) (lf 6494001601647080685604) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035937878814244998) (lf 8486403099391829803072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 6272586616372495335436) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 972885284000301124) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760605869319544422404) (lf 105562176487464) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532859376786292748) (lf 1008911876090232872) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 1103472077786349576) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 909828289731313684) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 105562176667712) (lf 9731940489) (lf 9731940489)) (node (lf 12416639155) (lf 8486511174787770613804) (lf 12416639155) (lf 12416639155)) (node (lf 1117015867454554312) (lf 6493920521460625080328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 101165404782618) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 12214255640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526449) (lf 15033253984) (lf 12953526449) (lf 12953526449)) (node (lf 15101313240) (lf 101164197216264) (lf 15101313240) (lf 15101313240)) (node (lf 3490121) (lf 101166076264484) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 105563585773596) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 8486457146985404858440) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 999876089398689804) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506547) (lf 7969885260326791331908) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 1105931) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 7822320292945868685340) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521091) (lf 1035937872572366920) (lf 6107521091) (lf 6107521091)) (node (lf 1958095) (lf 909804097522712588) (lf 1958095) (lf 1958095))) (node (node (lf 3020136461) (lf 12214919222) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488437388) (lf 119853881704488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330671253) (lf 134702523645972) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007725) (lf 738672804677025814) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 126452897726550) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 12482953274) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 7969669054559328321544) (lf 6510321755) (lf 6510321755)) (node (lf 3309861) (lf 792724797103849504) (lf 3309861) (lf 3309861))) (node (node (lf 51129505521685) (lf 1116998268757737496) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042054213) (lf 981884781439172662) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 74773770665992) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178841) (lf 972878685722574886) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 123154631229464) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1008892085552283676) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802479684) (lf 8486529211176512684116) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 811091) (lf 7231817312605183361044) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 101166210785318) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 7453232285785140805654) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747780) (lf 126453166194790) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953559227) (lf 116561655005256) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 999873890375434248) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178801) (lf 107759119400992) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 125351037157400) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 981886980462428218) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539297) (lf 972870984980430890) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 981870490002604060) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 15033172008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 8412724223781565628506) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 81370840039444) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 1035927979182309430) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8265042159511796252716) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 5460866824533992112136) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 891795196571336726) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233367) (lf 119852807553048) (lf 48930482233367) (lf 48930482233367)) (node (lf 1532087) (lf 15033172054) (lf 1532087) (lf 1532087)) (node (lf 53332690018385) (lf 8191102041038283653128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 747687703466000420) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919820304) (lf 900805692213231644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 8043735284817523802176) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 7453178237092054122508) (lf 57731273269289) (lf 57731273269289)) (node (lf 3441003) (lf 999907981276201030) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900799099506311300) (lf 116557292929064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 109956934729768) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 134699302060040) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7453367392674450538516) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 981894679258415176) (lf 1204243) (lf 1204243)) (node (lf 12416639127) (lf 1035922479409578028) (lf 12416639127) (lf 12416639127)) (node (lf 104576584825608357357961290) (lf 7453151213295266594824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 84667764310042) (lf 3490073) (lf 3490073))) (node (node (lf 120407194837147) (lf 14227767320) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 1071957877390688292) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1008916274136924232) (lf 57730333810761) (lf 57730333810761)) (node (lf 893035) (lf 738667311682322444) (lf 893035) (lf 893035)) (node (lf 3424633) (lf 107759119499332) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p31843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2393c0670e4d45660468103032e05da877c0ed21dd06c61a28296835f06c435881aea2af455c0cc81971b71455e6f8819b1cb1455611c82c8a2a7013c09a43db80d60f6a3bcc75d0ef11c0e4048702a2a304040ab8142a29f00bc1dc514d821a00ca109c1ef042540be04b902e8dd30194025808081871ba406150cd808e0194866514b809641a28a4c04720d101f6011801d00f9021e0268086a28f0384013814ea28b09a416451438ed21b42870d0e1018542de15490b6a28314c4818513f812e0abc07046e380ba030c37188090da201d400290baa27b0b5c07050e78186439c0a2513b81f244e2215c099085540fe81f846aa27301a415880e08dd7030c37591378f621fa430a51358daa1cd2898c44700ba0e0c898513380ba44c61f583c68dcf030c37386d500e91bb637680c289ef127427b512f80ba05740a2512d8ac640f2895c6e3018542ee85d82228fe320443f88642a1d7017411d803b00e1432e36a87428e53158c235400f80ba43ac3d887290442003c00290caa1d7017436c86fb21d543868708226a25309a416d46e5802a030c37286c2a1a7025c86951278216449603381cf029d448e0f8829a8ee71d743b9512183e2083a81ec0c308d640f4371511f856a189a378c03900ba03ac0cb80730de204aa88ec0f905b5446e87981daa1b707bc86d414d80ce07340a6511780ba039488b51198d020c7a88bc0a100e6445636a86e0a227147c23985430a0142be03490ae84b7023c12d5111858e0dca3a9c8110ea5419e032804920cd443e16a820ea21b03e414482daa1cb024c07c828921c9442e3ff8760a213262c5ac8125140d441e158822ea20b1a1c881c6a50ffa2044407472d8fda1cb20a8c06702160542344c65b08e2136429086888d9b1b343c950af856242ba3dcc7b90ad5440614481b68f4720443d150ff8c1e18a23ffc8010ffd43f637580c28f1b20443c650fb8baa2f1a87cc5d520591bc6378880b0da51b2607b86c8a17b019c0e690bc8e63202439847258ff21c9287bc1cd21eb0bfc0a950f38e2e1b563fc86d482a7019c0a950ef80c208fc877475180be030c87381488e83206c3a844278132109a056c09301591cce3998741059143be01c80708dbf202c36f50b5a16a0b22818c6430d4a40c43f750c18b2a190c86087c0a1cb014405447238e46202c39950e1a1ca1c92390c06121dd1b26049804701511b0639087290d821b24368877121c143c637380c2a1c3438403a476d8ff21db2877c1eb044543b61c184b3079543ae038800302851d064058740a1d3012403e50e3a1c6030a37bc7f90ded439e37b90e58ff21b9a871c6e920aa050a3a2c6c90e89438600383c68deb202437a50df879a172286ec05f007603ac0ae90b380e2030c85986d0a1b70af486cc06905fa08ba384c7e70e1102ae04980aaa18f431c39050d78382050a86ac8090e411c164058704a1a707c4133476990121da2372c80b0dc9434638981dc831f02540c750cf81920b6a866c0f700f91c9e085814c8df31be43f38726a197050c03890c98dea431e40486d0a18b1c54861c80b0de1430640d87ee8433025c10c50bf8d921ca23eec8110fb942f617f814ca1771ca406186c90dd5086615c82628423084400e8218a173104c0414193812a064a85bc1eb0441064e0898192a16b030c39f90b390121b8a858c069057a42be0f7822e8107019404150ad893a04ea855c06b070a0f5a854c01f0062083a406c80d0d491d3e04a81928d9f1b3c3a741f983f207ec32c468f8cc213a4347468989121e4c34486cd8d9a2012853c6650d65429633485db0d09428e0ba81a28d971ffc365876106dd428633783c30969427e2b5909d8f761b343b18370a13707d4019509983b20dc23a3c81b0e8d425e2b490958f1a20443db509383ae0dc2848c65b0d11423e0a082f28fe71fcc321478f90021e3a37fc6cd0dfd42361bb862c8eb31ea43de8758a1171e2c3d0c81b0f414226330868ea10f12d4842c78b0f2f206c3cb5083a1021962168c2d905a20382840c02d005e163283fc673098e41f60a084b6a0f70d1c3595079856e098283bc64d0c8e139c34750758d0a15a43dcc7ff10021ee2839c6630b3a1ab425050718cbe12f42378486a0df006c01783b2a0db015c1dd506b867a025c0f882b904c10a060f8828104bd41a6032906781f601f2832c09908b60e342155063a0c6366c1f48d8ca0c741646cf83ed1b154186164872110121cfa82fc3410679417606480cd0ab5416e1a286b2a0b30ffc1f38d9087a701ac1e950578ede41563f386f8a0a7034c06c8032a0a319742cc904f8d4a1f14400881283eb07cc0fa8658a09b01ac22d83d2a09701ac347867707b5412623280e0a08f044424046958cee1a52822c06500f901fe032841300fd1a5e2758696a087198433a8692a083019407d8080a07f1da481ec8090f0140ee352836f101e20443af50398cda137c344503786921aca81ac5230d3610842ff903389fe1a943d0903190362032817c2bb04c540b632d86870b2a40ae3fe87c390221f0a814c69b0a461084282501d8b8a4072813c65b0cd61334344502582360632811c65b0cda1a22810c47908f600ca80fc69d05be0c9280ec1f7056e08da80dc51f0d36150c23984fe880f130c2348406849b087412646858cb61a12203c3c3080d) (ReplayFast.packedGroup 6 0x1e4c40952338a6a11dc25152318f1a1f0c2c9863f090d48be23b84a4a45b1e3c243522b8fee1f842fc43898ca6167c2ce805907120eca39cc7db0e7148a629b9224a44f1edc2b45225830a1452839c3a920e5488e3c78488a443161c2c28032a43f11dc289513d859e44f290ec3410d6548062909200a4371884070510ba2160dc290cc4bf2415485e3f087f6a42b440c34252138efa1e9a908c2d50c55483e0f88260a41b19743fb520ba2064242904c1d70349481e3d292058ffe4242901c57f0bf148062388504a3ff01843b8876d217e43c40058222a3fb006c10751fb870a10341e951f980a602aa8fbc38307e247d61e39143a28601d2407c05f0966203c82b8148a3e7198c10a51f1807a03b412583fd00e947be29d81b6a3db00f41f283c723d7450c0394043808604aa6f8d1eb1a7203946f851eb81d6039c67551e9803602aa8f3c1c70226062a812c50f2049466e050919b03b9479632c81f50066161410b51e38316063c08d8512a3c3014c05651df8c4a1aca8eec1cd029d476e3578626a3b30a3435951d78a7a1aca8ead0cd035d474e275831ea3a30e441c78658a18f431c11151cfa1c20eca8e6c13b239714f40da51c98fce1e9427f51c78c3e1af28e2c44b0f79470e03381cd01c147061bc86b2a37f100403991bd8db646ee3c4846a9fcb11a47f251b9839e05528dbc04f0159434637a90d0a36b0734159837705fe0da28d9c51f0fe946c615a82daa35f0aac87851ad89f205f28d5c017015546a602780aaa34b03e402891a4a34f0d24305829c86a30d4407051a5851202b28d1c1d12091468602c83b2a33f169c1ea519d829e00bc1e9519b8dbe1c528ccc22300260f1a8cbc46107b5465615285ad0c2141261609048a32711841ec5191a18604b28c7c1cd2095463687981dca3170e148c4c46107a5461e2b381dc8527415400a429185260a4435951858e8220328c1c38507a546061c283b2a2ff00c41da517d8cc21aca8bdc6af0c5d418615285ad20c2088a8bcc7bd21a11216242812ca2db45b41b45177870a0f6a8bac023041d45ce1919030a2e3169c1ed516f88c60e141ea516d85821af28b5c2ed062945a62d7916786fa0f1a8b2c04701554546160829988c6038214ac2990d5e0a52899d04f0b2d44be3ce8642a2571e8427f5117839a054a86bc6f521ad43b602780b0a1d31a943b28370a1c30e2c1c48658a1bb070c3de473380e2432486b471d8d66014414980ac84bb0a8c13581e90e660972103c2070e3a1cd285dc0492089416640987bb0ad1412e085814e9037057486b481987ba13d240bc0612175205603090e08d83018c3604811837a4372394c44b0e51203e22890ec8de3040c378480b8116445a404c661209520060de91508ff306f489747f3889244ca3f6c055041d1fae20090588d2f198434b407580ba01d2038c05d00e101de02e807680e70174039407980ba01e22fcc6990bf117de34c85f68beb1a642fa45038d36140a27fc69b09fd165e32e859682ef02340bb422180c2088212ec08f04b905e6046817882fb02340be43c780c60f1a050c08b01410f1603183c48797018c1e543c980c60f220bdc08d02f50896030822484530184114422380c2088a113c061044d052602f8148828b017c0a2414780be051a0a1c05f0285122e32f848a891f197c247448d8cbe1232244c65f0911108e04884228d0f196c34343258d3a0c92282c69b0a09140634d850086571a7419543298d3a0ca2193c69d064d1a2e32d868a890f197c24345998cba16622c9c65d0b25165632e85948fd3019c87447e790021fca3e8c8010fa11e6e400879a8e9720043a547c590021f123f1c811101d1cee408873a8e1b204438646c58ff21b123eac7f90fa91c763fc871c8de71fe437947bd901244aa35fc8090d7d1d9e40487e28ecb1d9c3b2475b8ece1d6a39ec7670e791cbe3b3872e8e231d9c38847018ece1c023ddc7bd0f751ea63de87a88f3b1ef43ce47938f7a1e4a3bfc7bd0efd1dde3de87768e1f1ef438747e18fda1f823e9c7ed0fa51df63f6877c8eeb1fb43ba47c78fda1f1a363c81b0d8d1f6e40d87da8f9b206c3e6475d8eba1faa3ecc75d0fb11ece3ae87b28f131d743c447b18f621fa23ebc7b10fad1c7e3d8871e8e331f9c38c46c390161b0a352c8190d49204e40b86a4901f203c35247f7902a1a923fac8130d49190e3fb86428fdf1fd432146c78fde190a00ac6c700291b1636280148d871b0c00a46bf8d7e005288dc0eb00ba446a85bc061216d435e084805f21ad45660dd9158a20f01a488351138d36444a8b1c6770d1d41e604b90788d2b198434a4281812e0a02058c0930161167e331859ea03b01a480e422f80d208ba212c099084910a604c8428846f01a411b423380d208ca118c069046108d6034823484cf025c133425f812e097a130c09704c1098e04b826284cb025c13244a38cca128a1eac06b07a905560338154810b019404240a9812602a2057c093015d053e033814e8b3b198c2ce45a58cc616922d0c6630b41168e33185a2894f199425344a18cca1282252c6650949020603280808d23198434846938cc21a4a812c0952049063604a818c831702540c54191812a06421ebc06b07ad0f6603583d8a2c319dc844504d871a41328afc04b2081457638b81daa2b705a40ee511ba236)) (q (ReplayFast.packedGroup 6 0x23ba43ac089107e23c443a8e4f112e024c95f8857013e38442ee85e311da23ac46bc60911a7186431348698a4e147c47192b311cd218e32d84db0a56482a42ac78b106f1e5c25b48218a5e04949604089907e0224465475b812602548e546e58bfe4ada20fc41f1b9e10b46e4441f885e10d4769429385521ef213cc6770d2109c61c186e484af19d43484129a4ce15aa091c46907363f52044ce4f230a225413c883704e2215446d875b01123c2446b408991a614bc95288210cb61a740498089012e02540ba86a5101a1c443d09201013e107c6eb8dc5034e069412b812902460a4c400475ba566235c0ba8093012a027c6ec42719c9e225413c883710c621a413892b3117109c632d8093012e0254292817505be1a747828dd904e21a943ad832690d34acc42f8e4f0132025c48b886890c7225413c8e4f106e218c42989231256244c29882590c020b7c65581751c76243a495c2590c020b7c04980270032025c2978cab1c0a066c09b8e6e924709e445e889504f2393c41b886310a6024c04a809f1bb238ec4954863912a218c16f865b0a3a4a6a431c89504f2393c41b88630a6624ac78348639c9e218c04f8093012e02547028dd904b224c248bc25908423eda321c64311ab1e4c24348a18a5a482a41bd2bf117909e644a82791142235441b48e18842406a46ad2b30cb61a7446a885f104a147c81c87fd0fc6180443448d5a566196c34e88b90a3e23543f187fd207220b246ac53d068e17ec85348379142196c04c809511aa1474293851f106e243c81c85170a321fec486854108da1e5c83f48d58aba1a7447084d111a9238695e8601122d235632d869d20461ff495487e2911f0e842434279912a196c34e852b04f2223c95288d3101a4acc3d088d702ea444c46a488f912a19b4295865b0d3a4aa43f187fd2122131449182df0a564a6a13cc52b112a196c34e8e4f09a209e4447866d21221ff43f186010c0a24ea447c4d10a56196c95287e30ffa424433588d484f31344295865b0d3a223c95580970cb61a7495288e10d4a096439e8fb90bba237c30485830b3e080c04f8278a557408c3fe92ab0fc5223e29584d10cb61a7444787e30ffa408c439488f8c02223a71ece531c7a06646d94f098a6638ea783c099012602546ec8f07085e3c22967c0930032025c014821505394b36049809705360a5430692aca597139425052af868a024c04b82d5255d4afe1a38093012a4afa472d023098a2392964c60111dd4b1e22986eaa58b392c0cc8daa9263147434e865b11c224ac33685350a6624c4303920aa58715fc2ca4e4f907e0c6a71dc099012a154428b4de7812e38ec6f381990336393a6f3ce3b0126025c6d781971bcd24ae4958868a57f14ec0da52bd8cb620dc4698913220640e241fc83f068e473274cc4210be922b621084fe907f0344014822f230a20fc42988a100320314822882d2566229443788b902ea22b40a088b4915b025474c8d09043a01bc461916311594ace04c80950a6a4aca41fd2b9107e228295cc853105a0494458483f9162214c4528027003204d48c2883f105a025445c88b502ea0504713508f8ce6423a41fc0d1005208bc04c8095257e145c28c854108da15440138019026a4af441f92b912394afe0138019026a14cc95f88bca58311bc2608488a57f0344014822f257b031400c904510de20b40ea92bb9c9a33cc1218e5ea57314bc33981410982049425b908509113da62108f68a56f15fc12c92b5884217e28e6c093004e006404a91cd035d4ace23b8518a5630064014820ea30b033c01381549bab024c04a8ef11c7206746ea4cab8d3a025c04a832b195646128f9d1f305394abe305829a8eaf1f843ab4ef38fee1f1c2c94e3b8126025c04a8dd71de6067471d51f7889e47da956c0190052085290bd2170bed24ae0ba892aa5572254954c601118d4a6e34e929aa54f19b417990910d9f1b3c40352a58c022382498c91709a224c26f0c19d032e3782911d2230fe94a8e91a84869beb066c6fa52a1856e07dc118529f87fa09242c88a80a53b0ac49484a7d95120e7453e44b58c6a18fc25a529b8c020964406874106494a660fe81ff0cb14a5e32c81ff06794a5680d84c50a861e8c3db856aa527023c15190fca52307bc118528f8212439a946c09108a21ef2945c24b1f454a262b085671b394a1e07c827f01594a160e4833903154a0e23183d8a5030abc13e81f104bd49fe8158686a4fb15fc2cb527ba4ca038404a833ca4f310bc93bc42d1b6949d632d9273a206408a8f5d1eb078949c66de81611b4949be18a8692a28711241f59143079109762f9825c8e6f1d7439b526d80aa04ea935c2b306d149a615982daa22b09b487791150141499e3dd8812890b01142425265812e0ae40705263820204246d350e780be439a89ad13504b54986136925f83d6096a92ec0590065496e0f4826f04b549662c4867f0cb1495e22b85ab078d495606f80cd046200740405253838e044c0aa523f88b648fa928c1c906720ae41b4524f86720992926c57d0b29492e23784bb091143062be90c0a49314e435952478a721282922c6790d2104fe086818a827304fc00d8138a487194c2ce524188ee128291fc38d07a948f63e287dea477182431752398c121aca91bc66107770d2430586b287630ec400f83baa46b) (ReplayFast.packedGroup 6 0x20c46e4806b00d20194010801711a2055c46784e90cf204ec6838cf519fa16bc97286f890770de4418828b00d601a497f86751e4a20ea420c06b00ce019469183e91a3120ee035887710822204445892d078620ec479484180de23cc0ec882f108224ba479c06b00ca35041f48d36908301ac032884090ef01ac032887711ee23ec03788418bbe0f0c6c8483185162104418483b88063d22418cdc906f212e4330806b00ca20f4418883309d2105c41c8835072e11bc29384870f161e343d087b70ad6075c41d882291c30d0c479483b80d6019420b80d7018e009400b83b90c1218bc16d83490d6614dc41d88e1108d0de61bc882a99ef18242ce491f868a0b541bd484188d220f21bccdc90042005c46c884109d204ec4368379123e01a40338cf71c56058c7504cf782ba0564488491f80d2019401080170276019c67a8d0f122b055c698437991b2372442084e904ae21b43468661123e2454120886d047a008400b813b00ca0de41bb8cf686f30de406c80d500ca005c01181571c7634fc6b68d450ab6083c10a85370c1a416a69fc0d901aa019400b80231a7e34bc2ad820f0a6e4bb21bcc021002e04ec06c80d500ce01940118cef1a42344c6868e3b0ab60de41078537220124560338065122a348a48fc021002e04ec0338243122a38d40b18eb0922b008400b813b122a01a40328e6d02b2358248ad2eb0042005c09d806500462454970821525e2056411d8e64922b4b6c97548dd91ba2454497891f0a4e11bc0a0908491b319e4189869090833724145806700ca22ac12b884107d60fa469192eb00ce21041f5806507d2348c1ef8d870d1a009400b88d925c20edc24e92f19a0e4ba60ab8d4091b3019442083e900d20fac6b0846911b12106035806900ca21046ac8d9125d208f41208d4925e235aa974c06500d6019c9748d18908301ac033840300de210476f52ff80d6019497e900f0806363a97ec3eb07d2368a97dc60d0d654be633c9088a5ef43ac368821f0f794bd62378486a3db0df48f64f9380d601a40328d591eb609147c952db913e087445f4f5fa1960b22792c6bb0ba10a2e33a828b2111240679289011236137447e4901898e132c4804f25907a20cc261883891b3236410e892e9dd301940ec8d3e9d8335e40af8d149d4b055c68a4e2d9d4a05740b18e2c9d4b394c0ac8ea48df323ec0ec892e845308a437c81489ae334740ab8d009adf008400b813a9adb019c0328d211b4635bc12092ea925b22140ec8876920b08e46b848f38a6e06140d948cf91b2076446748d1920220cc0ec88f290e305740b18e30905f246c0ec88f68517095c035806710e20a2c189882f10f623449758edb11f30fc477448d180ce01949758d1c908716bc67a484186264baa417c25710e20a2c1898675105e01a4032801700463d7c10a820f25c221046cf8d5d04820b546b6484180d2019c03788d1120a0874760815d1e4920be33a8069002e008c419882f1ebe210410a92f325c23eb410e8842851719d433092db1e4a23e4496883d03ae208c41980d7018e01ac0348025002e3d7c42092f31f5a402c11f83e51fa23ffc16d828705161acc29e83b2a5e701ac03483f104863ea2420c06b00d201946c58d9f1aba16bc2f2884325c22102496c06b00d201940ec890100de362c6cf892d1ab923e6479883100de01ac03480651b16367c6ae85af0bca23ec97088f8925b16bc2f2892f25c224b296dc06b00ca209c442887b10ee076469d8f4307e23d42438c257097213a44384f279e4e34fc1218f54a57738ec41550978a6e1aca488c06900ca4aea438c06b00ca105c1cb8871062621b4792909711eb20d448881d911e9425e45d852725b620e42379097090d4b6e0ec88a69e4b01a40328d3b1e4a090c7a84871872e4b6c440888510fe21c497586730a4e11bc842c4b7210a121a96dcf5f25b6182431792f1802e008c88783149ebf01a403292f125e6352e7af82431a954bce0348065047a09246ae52f180d201946cf8fad04763e2a977c84310660f0c41c52ed8516416a975c82725d322040a08870a5cf08fc11d8f6ca5cb01ac03486190ba14b8e11d8d9ea5c301ac03492df8b06173a96ec06b00ca35cc11d8f72a5b7005c0118214a5b319d41bb8690a3e71aac8f952d7a08a007411752d58dae1dbc1f583c5000e01ca969c2a5102d4b4636082228403194c32b8200a593046408781b2a583071c0a752bd86fa0f841e252b7855a088a863c047218d42e602690b8a557118c1ea52a9870e10aa952c103033605e2287c50f0e9d4a6e0fc822e82fb13f40be51cb80be071487e51b7872a19628c2c01d0269453e2889064a28f015c1da83b9093a1062863c0f70101429e885868aa07319647eac45f072a1092783c7f70fc217d2782c7e10f4d39be4c38a03024a2d5271dc851024a22ba702c067228d375e0348231005203826e7c7fd0f86164a6e4c6752111371619f86b29957186449dc67b0d7924c63348684921f180c487492b8092020a491c57f0b25245e29d8574921f0e742f0859291df1abc35681b511db46dc0d948eb8b061672474c77f0f9123961d283ad0065238e00d914e919b014c05848979f1e3e6c2f98fa490eb08747d14869a55e022241fd0c700e90226044883f11e2196c4668897259221d447488e510d21ff43f188db8d32))) (q (q (ReplayFast.packedGroup 6 0x1acc43b883b1afe10b46c4432f80ca01ac0338d19037a035c06a805b1cca077438b87150dee1c1440082ed06ea0da4190832f22b234b2732c06b00ca067467480d5018e01ac0328021002e06540cb8e6501510a4600b80230522083a41ac83507ba01ac0328025002e0ecc1cd8d7e926b194c252448b89160bba45fc685117e1022480c4ab0986132411389348917019403580671a320f744808d8d09ea089c6c58d3702ae158c41e42ef85de122c744c06b00ca3a447448d7e9d2324946c383df1b3d3a266c583f51b2124be1fa8d8a924b0fa449244f782ba4634038448b89ee0ff41fb848b00d6402a48dcff508063fe227bc06b05de122c0348fa700ce3b3c79c815d09ee090c41348398c1223aa27bc2ef091601ac7fc448b87e20f9424582ef00ce3b5c259891b1e7d0bbe27b848b07ba019c0128017125e0ecc24e82ef07e238d4259883902ba397a177c06507ba009400b83b3093a0bba689c0d7018e47048ec82da925f01ac0328d13125e13da734c259203d246e0ae88388a971bf43d9854a8ba319ac84844f79236122c03585d11cd2127c27b4e698042005c29d8539026d246e2458e69093e01ac032854100ce362c6c68d190abe12ac2b8891a9cd33b4c757488b81da08fc15287bd21ce1b4400180708ba301ac2e8888b1d121004743488b87de0fac74845d180d601942e88cfc893f01ac0328ed320c6127c1f38d9e89ef349c2a0806b00ce019469b8d8d25123464255891a893f01ac03290631b41122e1ee888b09ee39a475983eb07ca0fbc245849f1ff9122e24584f70af13c960f588169df7008400b834902693ba6154925a9da70fbc1f883eb20293ace27b8e691d5f01ac693472185521c82750c2870fd939b6161823f1f2539a627b848b11160f7403580651cda36346c583f31cd235fa736c06507ba39b46cd83df1cd23612736c06507ba0f9c1f08d831cd3127c2bc4e659a5a38ee1a0818a9bbb19fc18b4d958e4a088a6b7c23925a535b60de81e09ac3009400b86650cc60eda24fc025002e127c1d944f7911613dc6b08d6d1ade0f7c0108017215a01946c34d6f911613dc6b08d6d00ca367a676cd95086a33b26b6c06507d20f8c4978d829ac313dc445806b00ca362c6b083f5125e35fa25ac4b50b71358627b806500d6364227bc06b00ce13dc1fb83e51db63d0c0ae882a89ef222c27b882a9a7f3ccc1f58f30925f12746b748dd804a005c1d94855a31a43aa27bc021002e42b4035806709ee0fac46e8ece89ef3b4c0ae8f3a8917122c27b8d3f10aa24ba69fc3c31235122e245806b00ca34fc6b08d8c9a7f34fc0358d611fee0fdc8034d3f89ee089c49a8d3f1115358627b82271ac224d269fcd3f1ac3132448d4d3f87ba009400b83b3093a01ac0328d8d1a4f349c20084032019349e80384052015222e03580651116344e67e8e8708063a2a445cd1307d6222a690c23f1109344e03282ef85de3402686c5112551338e342892d8d8e1fea2e8cd0307ce340227bc0650aba20642e88d010aba174440c806b00ca13dc6c5492587c6360a485c57f0bfa1652482c5830b3d23f64828d6089ef174427b48bf8eee201227bc819044e019427b88bf1b3513de032881907ba089c27b8d8307c6367a47ac57d0b2517462e8881907ba01ac47e88f5080a0ff4803822700d613dc7fa48f587ba089c45f88f491fb0f7411383e507e20fbc47e84f5200123f61f783f10ba220641ee822709ee40522e8c8190ba2222e1f88e928ba3089c03580691cd23a2c12185d110aa222a2e8c5db112117362e8864d0b9923ee0de8da491ef031c8d5488191023bec0cd8dee910306740cb8ddc90332204201840110320f7447ac22700d613d480648dd82ba3ce2468c6632471233e03580671d52056472b428d851a0b6a440c227110222fe26d84c312492206035881900ca122c6c6487f844e13b240cc227103121de01280170c120ed240cc06507d20fac1f388191b41215633d92e490770364012842490630704947482f8d8233cc66f819919e11b063608ce50336349a360c19d032e338a245c3dd044e13d21bcc06b00ca35cc1f48d7a85df01ac032828b9a0e0fa467e42279b9220ec11384e91155089e113883105160bbc0ac815d1b9212e403580650042005c2778417072e1b041bc813b122221fa1bcc46f09161e343db83788d83008400b813b122222121bcc5270ad50a2e1778831044e05640ae883b1b9212e4035806511fa246c274841712160e5c293856b212a123a113c2ef10760de44188dc909720a2c0358065044e1b04468816309d2105c47a8397105e19cc237885509151b06077806b00d2019c7578eb11d523a8412184490b5e1b0437c887704451be6009800523e9089e14582ef01de20ec1bc88311b9201ac03480670df23abc7588ea91d42090c22485af0d82089c43bc2ad0d763aca37cc06900ce008400b88d102c613a409d8e351c56090c49642ef907603541bc80c71062372406c80d700d2019c0328021002e0bbc6918d211a1e342c2ad88d109d204ec4968cef048208f471d8d131a1a14dc16d8287221a06da177c83b06f220c46e484b900d601a403286f905da050447e88f7123620bc27484171dd235046988d37072e19d42d782ef1e4a237237cc6f90cea01946a0806b1a6e01a469885af25ca22fa37cc83b06f2) (ReplayFast.packedGroup 6 0x7bc1174de38cd61a126eed2072035373e27391609adf13942bc4d618bb20814302924c9a4f0ac411a4d21805a006c10a46f983de08ca112c6f90449344e37c92d0996f015409e4c7d9fd23fcc2f98fb892370e8493e437986f237d478049018a72128a47cc52d136614944a748f787d6096a479c67f0b061722467c8cf20c5237619e827d20d51fae4678d9f0fd63682467ced31a4d143e08d850e9133019407b9048910b10042b3846a90ff03dc8b2487788ee1452430c1cb027d213e29290a29097196487088418b1600ca41ec33f067920ee0fb9078904727644f582051405207630582da877714ec1dd48198982131c2668c3c9003021404180cd0ec7007c1e947318c06164a245c6690afa373c34342918b6a4ada054c2910152019c03288411a3902a6054829100ce0fac47c42918152122c1f283eb07e20a447ff448b85223a22199c3dd09e50bbe2908471090d0a4614882ef00ca122c19981591a75122e177815706650e66290847107310cce05483dd004a005c1da92ef0cf64b82148c3dd1ac20ccc14880a905de009400b873102ae206441e848b07660ed427392ef10ee18bc97091c11bb91cd60f38d6e8e6302a41f588f28d971b2c345471da4ce15b2361c51103190a0619682808a8b083c2d1449f85da49421ccc78d090d0de60ce81971bc50cce24f80a8865f1eec3b14291852201941bc8d76852302a41f883eb1fd90a3e0e284b302890a360e2814284b7246c1fb83fd201506b61438c7c81530cbc177806b00d206b47988f2301523cb412d828d051e0a2478c823b018e005c055806b196e344c29d888508d23d0a146c0c7002e02b212dc06b00ce3aa408080691e46047c467803907ba016c01280171bde022c072825b051a1b84050826918fa3c6487581e70da61b0c8618399025a3ce424183b2851b01ac6f780e500d23c8c08f88cf00720a3212dc06b1bde047c4678039032a220401080d503160c8406b80c700d60ddc9428f2b225201a40358f2303d60aa4072825b0e6a0a3636a807104863d22054c2ef00d606b40348f23023e0cbc46780d5004243bc15286d10e620a340ca80a91bde2204942818b1e560c8493040a985de0cbc0d6806b051a065408f88cf00d23c8c87786d90e8a0a9411f80ed018e005c8a280a8851b01ac0338ea90202047c46780691e4643bc36990c300720f74096848311ba0e6c79c41ad865e01ac033828d035a0a440de8edb08063b7a148c32f05de058c075803907ba01ac034806706663ea476d8fcd020243bc11f82a50da213dc37a855d0ff22404803881d05210cce19782ef02c603ac0358069080620640ee87170daa0ccc8778faa866701ac7e741ad851a06b419780eb05de00e4035811f018e01a403383330a8a20644008cc91f323b1c41d81bd09ee14ec8f7871d25b920062a28819065e100c14682ef02c603ac02d8823037a0ddc0ee87170dee45ac40048198aba2062411c06b00ce3b7a2a2c28d065e0bbc033806b1db604040b180eb00720f74012801720160ff49798ff500e20ecc369848323210cce146832f05de058c4114291837a04040b180eb0072016c36886d30dae1bd43de90c30e321fe409681dd090615742a2887e851b0cbc177816301d60354063806b00d2008400b8195033a065c1488fa91c363c34054818b04d20c8414690e504fe3e1c7dd90eb03ce0aa489a428d804203540c5832100d601a47d48fcd051a43bc3688731250a497c7dd429185de06541978403033a01ac47b8e1c851b01ac01082a505524a147d941ad865e0bbc03580c7002e0a441468195032e06b42018333015622020d6c06b1c3606b4786428d851a157419782ef02c603ac01c806b00ce208c4278edb109606f427b484f865e0bbc0b1828d10460a442ae80eb007201ac03384030666212c03886d70e3207740de81bb1d35212e1a3834901ae031c71d433380d606b470e42918d620a342ba832f05de058c08f80d50042026c0ce8823068606bc2a8874e851b0cbc17781630072047c41d8333051a026c0ce8899035e39b440c806900d63ea4425884f047e31f41438fcc851b20ec19982ef023e01ac14681af1102386c40c8860851b0ccc35886ab0d5e0cbc1778291109e20644428e6523820a32427c16301d600e406b80d500d601a40338fa91db63c347c381bd032e08ec88d884b0e660dac1a182ed06d10cce197806b00d206b41998e1b1c0620644278d211c11213e034806b1c061ac435586af01ae031c8e0888505b608ec1438dfc90770cbc177816300d63f7440c883c86670bbc0ce81ad11321abc19781630072035403580211cda2064748818b06820ccc427883b1f753a46034806b1f52035c063802306860d241a3825f1f763a4416d8fcc9d2306740b180eb00724452736c1bd01d6035c063919b10c213dc13483471c770b6c63e8e6491330bbc03580671d8e3b6c6e58819113106b606a80c70042005c0d68e3b0151226635780d700d6019c011819d10c20d0c1a4825f11323b1441dc26d04de1ac4355806b18fa20ec7b7428d81ae031c1464e659cda01ac7c9823b1edd31f600b91749077035c06391c105b520662b18818906b48cc1d9448b804a005c29c83b2865f019403582ef00ce346419781571a6d0cbe24588350a720bbc032806b1ae6122c2ae8d371b1603cc1978c7d07ba)) (q (ReplayFast.packedGroup 6 0x2612091c12306a6191498592ef25a227ea990c6750d794b46091835326164bbc1af8cab083a2ae45ac8b5516ae2c2430085310d32197498f92d116b54c7e338865d0baa4412985c50b145d4bbe09192ef0cbe191420e8a07140614b498546458a6e0d0c74486451d894bbe09192eea63b19d498dc4eb21114bbe655841d25de1dee2978ac522522df45c083a1013e15f4220877b0f8a1e3c39885d5170a372425c92f516c94bbe1af8cab25ca0c8420e809d0bfe14bc32f8cab25de4c6634c8b7b16fe16043fb86750fc21af430785f4a5a319d496886bc813b17fc34c852f0cbe4c5c40987e30efe1ff404e809f162211048118397073612e420a8b46a5ff19a497f531795824b74561531380a202c2987c60f261b0b0c3165307874217fc32f88130fea3eec3bf87c5088209bc48d4e898a6e0d0c74451b7872646da517c2070849142e018801f0a15081e06f80cd145d07a604f8440813b197c7dd83a10afe1a6432f88130fea3c1c3bf87c50556110448d8731013e02740f4925b0bc6081a977c65f261546ae1a181850a2a19243595135858618ba894c6030c0e2bea83cc64f0a2930ee13082af20f128be16d916a926310942a2c45f0c4d142e1ca83870a89048e09191352626142629685310a5228ba091c341013244d4284812322fa142c19e865505ce24c44678425004a44f4317493181920374212801f070e02ac14e859d0429048e091913506a64c4c61d8b5b0cb61a6459789fb16a617fc431c1d721d1048e89a835f06a64c4c09191291709048e1a08509226a4c4c431835306be32ac4988663243a0c5c285833d0ca20b9c17491c7084a00941c393051402048c4fc49318bfe282450192dd1409218e284834106a60d7c6559135261e218c4988663243a08d4285833d0ca20b9c17491c7084a00941c39305062e2ce45828a55165a08741cd8f96926317fc59e8b35166e2ce426883a10baa46ac498486386820d7c655841d260e198c90e850b067a194417382e9238e109401293050d32197c4318b79169a075c26785ff25dd218e34c865f10c62dd45a286690bfe135490548638d32075c268911b16262c1c2ff866910c54c1e1a086990cbe4c3498385ff09a2075c3f1911b0ffa2c4458993158baa24c2989c5330ae94c4625f8b5ea61f032c06f82cf084a0a6c00f80aaa60f1a6432f8b730bfa4c1a986c6990cbe2dfc7d5930790261fdc1d0877f0f8e11049838ed2a6173c1c984c60f0c4d123e3c9848ea60f080c04d829ca2532ddc5038b3b22522c52284c5090c5e09f42cf8fd50c4d4c1604c88e50b3a16941ca820d00654c0e1c3905308494c069028424a5ff175434350ad85aa18ba284c2530682107428490aca5bb0e8424550ad995642b496e92f38cbe4bcc8518b81074240e6301848a8a13198433a917d0d7a0cd42849038a5e72df45bd91d98bfe4762978d235091d4bbe234871ca5db0b8492c52eb96fa178c53252e5871a4b8622d8424a5bb2dfc8518b84a5b710540268418a26b14dc0c29134a5ab17f43f152d382e6140a968c60f1e0d4b2e34c857f0bfa4b0682785949e0f1a642bf85fd1e0d2aa62f385db15514ade04c90210942128c1c3813100654a9e332921ca51f150c094528982824a9a8c8d2671406464459b495583ae25528a6c0990942128c1c3914ca4fb043409a52678cb619745bf49078152241a3acc759065549863358fa6865f0cbc1b952278f46489a92fc02f003e04ea925c7e12405036601280d8a473094c7dd52038bfa480a916c173240148ae18f8cba81b30364215522588e630aa903c7930f9148161ca83870b3907fe0ff81f10b3d47d625f84d5180947ce2c186770b9147662c09100919f19d48e347eb919e1faa845c4712402422c24346458c8a471a8d5d2310ff9466e8228416a3233eec5b58b7316fe2d840eb92948d1304943445175803e0852322c6450d6545ae22f862aa2cb0b4c14f515b878616e28acc7e70fbe17e28a2c39f20e1450e06b8032a26b1454324921c987730ec5198be3188e30ac849866b098a48143b0512983ae134488dd10b2045445632d865f16b5440634c922a915702a445550ef8ffa1a1242cc0a910b142b65aa8b59214719747dd509583ae068a842c1d9129541e615d8628a0c707dc15b8266a0c3043409e5049898a26c2812c46f245a1f7a7ddc6990bfa15fc9154fb3a2061a2a7d5cb7f0bfa2e120d2c1d703493ea634e86991651133e26784d116993e9e262920a9f271344269898c89ef03ac27b4f6f81ce466a442c0ef1109122e2ea848a9e671a9c8f94f2d81de4b5243ac5dd10e93cae075915a9e1b03bc8a1480f838a203a780c24120c1246e2fe891a9133024c44c492587e224920bec1c302f91ca607987288de3058c378480b806e202a76dc53925953a6e29b8e9a9c1314d47044ed783961b0a769c5fd24f93b3e08992c09d67149c925450f8396143a140c2b90501236e34e88da9cdb072c8124285850a39b475980ac9d8f109c2128477070e1292762c427084a00c41c9922504c93ace00e801f04c2037c2124eaf8d5a1af432783390a293a6e0c285169d231abc3568e89830a145432b833c9cdb032c066826100621092732c46123f50696352871103491b3636690269c7713942b84e09830a21da701c6912112172c2e482bd05fa11848fd85a11beb) (q (ReplayFast.packedGroup 6 0x131426d89a2a6e30d0c9b780330303060492d49bd937a13342708bfe937b269c26489bca6df0b9c1748032938710844e14c698d361a64634536d8a8640d25cfc69b0d322e7a9b5c80d0f4240a29b4c38708494d9e33182e70b0e1962913c543244e406a9abc5ff0c0e2c029aac53d269f0d0c4684af38c0e2bca99fc60922f94ce6327849321114cce0b99028a0d7167483585a4a657173c2e5909588c60f4a7d3c66d1f4d212e0fa820e8f371a6c99f470d8fc61d7c1b9448b80660b9c4254441870e10a206cc79b0f49027604e914d0882109c22f935501b21104214820722522ddc20e8b7d0cba2dbc28f869b101a1e8480d8b648883027429a8575013a14d4332932b06a6027429a84770a2a05cc70480d9170a2cec5038b7708822df43018cab17024bfc24587fd072e1c34252811f21294c7e305921ca12b14ac84a530b898a136c60252b78a72139c2b8506788e613fa06cd06726720362833c0d9013a199429a932a8a17419c31641a5856218a206cc09d229a03640d2809d083a109c21480dd1956471c3288b7116f22e0c5b385ff0b02150c239901b0f4e1f842fc82530a16499c81a450b805e1994304850b20be487429e818ca52b148c2948c60a2d719fc2c586589f573eac630852514813eae28f852b147103660d2809d084e471c328866706a64534214801f005e00c421380d90d3245ac2fe8fab0a7a4adc25c9191241148e62ea87b8a32314a42918b689f57117c06e865b083a48540c68fab23b6496a8b5c665083a45ac29e83430d6618244c38b7324722dac59b8b6103b24a528b5c387072a00bc22f80dd083a48540c6930b0c16417c8b5825304fa168c8c8530b8cb61a642ff820726ae2cda976c5e314c54a9e305859c8ba7496c32885d3057a4d3a92dc33d0572098291ccb6b0a3e2dca90ad215140214945b452158a3e14ac4ff52098cb6482a8a6c5390ae93eae91c905e9d13094c88047b98cb648521f6c3ff07f20fb47fa41a78f7242420d2c353013a14d40d381a488831824985860926cd069e304930b0c124a9a0d2c09d1c124da423b85350a2a069c34c92671f562b1c5048b3d02e615d42988b79013e06920d3c1a7013a14d470484408e6f081452f44418aea4d7a0d3d369013a38242ff81a714060274704841d0e6e281432d8f070c1e15fc22047378d324c7c1af89f28883027470488510cb611dc29a85150d32199420e8441084a00c400f92ed229a12e4744444181be4cca0d3d369013a11dc29a8515064217fc32d81730d3210742ba87f510261ffc3e2870f0efe11040d39209212a4dac08f8f072146128c2528ec7055612e41cb8445262a3b4c30a873724b5069e0d38ab488832afc0d3c09f0882069c1cb811f09494dae04f8ac0a6d3182c9b3c09d0a6a4a9a9b2c5310a52290251dc52914754d8e2948531142d4d8629889e2947714c451d535f8a5214c4500535d8a62280a9adc53508ee016402a84a4840f1824285409d840e02745ac48cf858e40ea091c6090c4d027604e8427119e0d4c0914ae588e62b92908c60b24214d5e986903aa60b189c40e862ca4ff17f493f89229bbb11cc6164123840e02745ad81231bba4d6c5aa4ddd840e0d7c5848cab16ae02745a885fd0d32148c98f4123840e2d6c04e8b5101b210745a98cab16ae19a49ab8b550c12048c2148031005e4c145a78b3f099237729abd2ff0ffa1e8c2a2d01b169d081e04e82070c121512103c09d2672081a98bc6050fc54b762909316840f32ac103809d26ae44a45be8b8525ba2e029abd357084d4d6e331860902460d0490e8427085214ec06e91c722d600bc1ca83870ca2063446e85a2a6b3248c46ac8d50f914bce2378c50824718240914207a5e6081a99cc8cf084d4bce30492f2840f32ac04e8427238e233c3288353040d4c5e1d0908a840f10a4018842701be14b434c865f083a17fc9ab8261262e204c3d482070d5e0cf40b9920126722daa9abc45f26ab182c3135353a09e248a9a8c7b10ee14d3e11785d2911f1ff43c6888ea69b2e049a5c5dd14c94d26301934787424a8a9a2c7c50ec14d0e3008812a68305cc129833ca67f11c4951533d874248c299dc20520594cd62858428a5e702742a24ec585ba0cf22a2c545084d048e28582070855027609185fb0d4e1ab43058609013a0d7c9958e9116b227ec655869916aa2d5c5848b5b0a624c7a757c60f0c591dee2598dbe813b048c304860b083a32ac748809d0ef6281a04ec123013a4bca748c6ad1d223b1422f8eaea5e71ab4353932b1956182430585fb083a4c5c34c92f3266a2dfa979c699266a280c748852d04a64bca98bd317158d4cae33a88cf0d7a10947ea83930a2a0cdc32c531984a6480a04ec12325ca107429786991956182430585fb26564c1c297835f0cbe0c8404e9318a65714bc655865f0c12182c2fd933b158e19d435e860f26554cee3058609195617ec98b448f891e1f2299cc52d0d324c1a99bc58b220d4cd62969306a667033416d862ca6630f0c2ed84c92122200c3e985b8a65f12e46e450f98afa19a487c532d840a176410e8f64a6573c1c98c5135a26a0dca88fd11f0c5d4ca60ec871ca0d7195483553278eca4442992c679264713bc84452ef897e13545ff52a38cbe4a8a744c7f522021ffc12990231d1227ca968c7950e0205aa322c1d703a6) (ReplayFast.packedGroup 6 0x4f5c173c88f18a6195c29e88490972128c09984a1108e174c173898526e213841d18b449093314c17093cb0ba60b749444847a7962de42e9cc5305d20b9c32b93cb0ba6223c29e8ca90972128c250813312864c2c26f83a3108e21249b74943928a250c4ea803309ba0e8c6114ca98ba6314c562860527962e141708b1505d2195c32e8ca926fe2dbc28f927299532e1458a922906a615645b281550a5249cc4c58319028232a2704c2d106f5174e2e98e0918a60b8499d852924314cee55e8abb098a4f3290cc5d31c12314c17093cb26764e049aa45d398a60b84704937d26ee14a462983430cae061491485370a3238242fe869905c20b9c32a865d25ca1aec2e99239276538261a9888f0bfa1a6432e93cb24322cf45b88e090a8214a49c093b713193e9e34c852326d521062c4884098a7314c9bb8fa6a58719b457d4c5398a62ddc7d38c53157e2d7c33593d09f4f314c7d3502b8bfa08148154afb8afe17f457d4c5398a64f2c9c04c53a586314c32e93d9158a181428f869b27594f661af92c326aa314a9e6cabb1562150c23990230ff61e5c83f896aa6ab19749e6935516154f362fe851f0d3619749395387921e2d0a41bc8370ff54b0e1af92c2a6774e1c9ea52c3911e314c9e58c37157a4e1c29493d498a7314c90cd3cb0cba2e149aa8b6698a7223c9e58b71186f06141a1866508ee382435c9296972f19ac3368b96960311cc9e64afb8bc64cea247c3a1091e246a577c6050bfa2c02447d3d9111e2bbc2a28c3715ea31b430086990cb64b0c6294aefa7b2223c2a28b550a4e4f7457d86990cb62bbc8949218a7bb4f642a2888f16aa1344293835f16fa4f6e32d86990c0249cc58853d9911e15149ebd3cb16fd4f56302865d26fe49cc58653d38baa178c55253d18bfa297c39b902b8bc640aa447c88f16a63e9c32e8b7716be1a642fe92c38a5a48627d3d3cb16f1223e2a291291f4e223c96153cfa4e62c52447c35f09a2149c9e78b1516ca408c237888ea79f1a641af865d24e64bbc58552c39f4e4f2c2938b671f262e142378699268d3e9e9e58b5b15d60d7c2948fa695d718142fe8aea9f4f19747d3502b8d0a40ac96153cd8ce605042a180d8a427481c48d40d981b2140221fd213087d44ae89587c0a60f1a6498353cb86a64f1a0c0c343005a060254dc52315354f2623085cca78f0d7c9e2c31504ad1dde3bb87c8a7872564528814114b54c1e2109306a78315fc2fb5297a52e496a9a9c69926a54efe39e87ca98c71a6c34c8c62a683147c99345bb843a16ea947c51f251d036606c84b6a63311742ad4f059e0a17d214cc06b05313eee2eb924c8a071974210869b101a3eec9a08502a11710841d082ef21161e440b987e126320cf29b6d0e107694d665b58b5d25df0e84977535588e64db2894c5ff22514d0e317914b082d4cd68e883daa597197496545038f421f6c281532987424d62916c1b3036a4806027813aa0d7167402c820e8a8b0d0c2a28537267e480265cc699268515161a992011b9212e49cb937f0c124d5457983430a8a2ddc5b493bf16a515169008dc909724e5c9bf860926aa2bcc1a1854516b22dbc59d879b245a10b4994898a8a8b4804304933526fe4d54579906b16a22cbc210854512fe076465c506ba72e4dfc304865f20d62ccc3f1875f1306076489a506b9b924dfc238865f09724e5c30483430f3620341cb87a1266641aa9dfc421245b197c3cd880d072e1e84916906a849b0b1c1264e038b06380a9dec60f0a824c82994c65f09a64ca2993c1d9264e1a929ddc45d084d1dae861876aa7731e8428053b783b204a29dac425003e04ec0d9502988e6150c83f4503884240a4281863f275f15042fa860f26414d3e016803109013e9e5ac8b09169e1a647d35201a40214dc9a753a988ba1092838c39b20e148069aa8af3222a4e5c9008b7126aa2d449bf921916b948069aa920116b62de488a8471170a4dec81a5201a6aa44549d4937f26aa2bcc9d7854506864e5c2109200a76749cc589520189a2182490087a50f4e1e3c3f082ef072e33dc2bd93090be94806304920102e641ac1cb879a8a8b4e5c21088130f5215129d8c60f0d794ebe9cb937f26aa2bcc5ac84d1275b49cc1af8b14a7570e5c67b53a9a6aa2bcc5a9939726fe48645af53a78c3e189a9d2c5830b413b162c091d90d8e094c76252198cd648629d1c60912094b4e2a092d2a74307641b94af38a5a2bca9cfd10320462c229cec54119554e6e30485a4802b1c2400a53998c0e17fc57553978bfe181c562539588e240a29c7c01d00620eca617c78d0fc61a6c31d8699271e121a579c5290a4630ba1ccc39915e54e4e31b92a2a72314a45f94af38bfe2bca57cc5ff0c0e2be29c7c39b181d30ce34d869918654e36336866917294e26163836ea5df11bc9514833815220ca845c521211530f680a8f530ac64062267cc3d099e4dcc4dc8819185930f661e92ef271130f66128c3d09922fca9c5c0950052496a9c4cc17097a315a9b8c8bd11764dc29c3cb71098a2d729c2c4272707117422f9320a5132d7c5bc8b0f251226129c0d37716f22d9c263898ca6ff1a6c34c8b6ea6fb19b43358b0aa6f7150c5b3537989ea1282261c4c312fa131c5a044c389ba130c4c05377a6ea26142668b5ea6eb137c26289809f67196c7d9537389be))))) (q (q (q (ReplayFast.packedGroup 6 0x80c1298296a7f3050476153f78c1a24d649a85a2a7eb0e5c20b53f38c124fc61d488eaa783171481051eb82ae47aa3fbc5fd0fed4ece2fe93c0924717f4491489983a222620c1c53703054c2e30693b2a48314d492052f780c24bda963c091258d438e02f90e290ab03ac42a4e038cee380a8f5c1bd26153cb61fb803d00e51fe60ae8f2d07d641543fc8011000647aa98bc04b21354bc632e931685a7197c97842cd85a60b3407053ef8a461fd29eac53327a94fb62c483d2a7d7012404053e98ae614e429d8138a0e314b483853e785a23824357862aa7cb015c1d953e3832e3d3e2168f4ea7c315542ba53dfa2161a1a9eec61f24354f6e30f80e0a7b3154c8e353d786b20d5c07053d58aa215d28b2c0a522c94f4604a809303694f3e04a80990a314f3604a8093035d4f0e07b80ac874f16141d3859c97bf148c2968bde8f3714843cd514381a2450a9dcc7050da54ede1a391ee87331ff41cc9398a72314b49c853b58a52211a9d9c5870416167a9d6c1ff04cd4e7e2c39358a7170a7414f82cf04cd3a9612c8274920f241c25f84d5179d38b67be8e1104de3ee2699ce2d1a663a9467c5387a18a04b29c0c34318554de6135836ea6eb025404b833c9a3f026468f53738096020a61bc0c501a20b6a0c1c183186d081e1038424a6ab037c9aa537184b20c929b6c04d01054dae177848708de2d72867c0db219d4d66304859ea6ab033416d533b83e20992835c65503e641aa999c1c90e9d47f601691fc9c6701642ce4d1f870e00ca681cd1f1cba340c0ae8e32a61704040a2530785aa0a7a68fcd3d1a3e058c7564d3d82ae056469e52f38636247a977c2b904cd47d68fa8ac6a3bb477418852e78a7a4de2969c6090cc64a5e1a18c2b05cd4a2615e8230906312cc4184d3f9a7e34ca93dc31f1fdd498629b847f03064984939d3a90a31498629b8c530a2a10940c190528ba7174c9798c34a45319fc7b38658a44b00e40394cb99972351c9738f58937b4dcc4de52198622482e08b8658a3eb2cac12c8b84a3cb403c97e9016a1170fa42018d729ecf0b8c8454cb99ece32e2845c2e5006541f669184b31b21408615f8230911701844454fd38c6e121a7e0c4690ad93dfe0c185189ecf091411c8d549d8b410c33c83149d2335ec7e2823f1f45377629e9021006604c42514d698bb6295a65ccf9125ce35a2654c2eb21c131c602b813a8223043c0888658985f30bc7c882431ad1314e29b8512988f2a9c10e8c70986f11fc28a4c2f8482092c6aa48a18cb612fc4504c2b8a761aca1a8c0a505350d3e1a7835097bb11f4212454588c21062281c5450a06135c2608c069363135427089b0979b47d45fc84c91855241e5e684c917b9212625e84d71301151661689b909962fea281c9af097a27120c0c353120e060417086570a8a140c17384e52252212461782e6981f106496d90448633148c60741818a0644a42a28c3703021a041b1835f02aa311c18c8fef0bc61a0418c93c31d95311e17384e51093311c9be937f0cba314c9bf884916dd314e9be86850ffa1f0c32e857f2416148c9c34c478bc22b9e2f18a5695970c7c18845458a8a241e17388ef8a7615e22a2c545066e0b9c28186650a760d0c35989170d7623bc0da80f90c5915161b185450686140c33282e709ca139c29d835f120e0d8456581b3122e06dc19c85530d721aec863927b014603e4573936d09492b9e21384e70632139423c849307a608445c28c4515ce3f6c6ba8fc11fa63edc1f2826b15c531167b38f7f0be63dd2565c34305ce1394273835f120e15140c0938b0cca0c640998495093a245c2a986b90d76109c8f29297170a0ce463e8acb15cf10845b84acb9eea16447e947f78afe17d2281cae70fee0b842818c4716de1a6c5658b5895cf2b9c3fb82e105ba140c62386990afe197429683a1188a2af455884710cda190a622d30727a930ce0a08eca95cf1fdc170850315ce311c5a84ae78a4617f434c865d273d2126291920a8fef140c2a2835f0fee21245b7869b15971484562865d0c0a4f3a424c35f0a8a0d0c8458abd161a19b457d8a5c8fef2d642a2835f0a061fdc4248ae68fef15145a885230a061514575834316a230cc3fb484986862b2c21090230ffa1e8c3ee920304a60cf442493328fef19749398cb90fea1fdc3d487ff0fc2108498a9203172a094c65592d30679140e6228502989f0c543484c4785d2195c173853b0686061491485190a9e4ed2622c2e905ce14ec1a18337245930be2a89228973f13ac2bc4ae58cf24c6a4ead3b91019250e33b931a8a07250c28149c98a4614b461a49438a8a223e291852d16a1140e89485450a0619d444785d30a8a19d4634867b0cce19741a189d5211631142108fa7101a05cc762488f8cea250a281c88f0a06174c34d9129139227569a38c469393223c281834321162d6a281c503139211c491249c98d3644a49a38b588a0744a41a18502911f44a42a2888f128731a461a92ef18a1223e17389170a8242244a18545225218ec447494385ce13ac1af91290a8a19744a186330d3230cc5cf8c2f189e27243cc907c92871514894888fa6b22d42424c47115c9174e2388ddc8a8b0b9c29d85511d363a448d542e785ce15145b9854505ce2df41af85d2908f196c93045d38ba60b9c2a28ac126ea14a49ed45d38a8a) (ReplayFast.packedGroup 6 0x4e1e0778f2ca6a717f49a953018cda4f7a952d3cf0ab548c612c832a8b7719c42dd5219a126349c31451bba7064c028bfc0a5053d44ae34e903aa10f19941a491d68a1b0af494d43938726143421550758622073490c814ea0b748c48774f95803a45fa7b2c2bd05fa4a6a77cc60d0b3d380e701932091fb3be447e8d4e9df33be411f823b1ee13be67b282451f293bde1dc84e507692b0e5618b2704b22e02174c343067a0ba409d4ecb8d5a1abc0da4ec18cca14d43594e738cd6150c83a4e718a6614ec0c64e5d808e4f0a723c52108e215fc1d08731084244aa720c0570941389e97a846f210d22b623988ac90cb197c4bf48379c4e20dc4324e3f8a7a1292718c6ab0d5206ca713c19d10c937b607280749bd70aec13342f18ce208741784ddb9bb63df47e282391f45376e6ed8247047a3e426edcf6d04823d626ecc39d0e6134ae32f852f0fc5343627390889a1334240cd81971bd934266ed819d1df127864f08db69137226c6d64cf19b7a391c0cc8e5c947b38fc0cc8e5493c3395c0cc8e40913738e40cc8e4c90cb37ac0cb8dd8906f066c77b4715840a2dfa382cb11040a2ac236fc865113609bc6f34467849601e21dfc03b00e50d3e760816902ba3b2a1a6c23504620c0c0fc40d981b212740f1428b822204d20f1c5390af1077e084817882ef0d1c0da412fa532097a06cc17701ce39cc06c84830aba0dac51e812f229a078c767940d051606ec0ef87150e0a089c27c8edf05fe35dc2178d7485170bfc69541e386d6157468e81e30376342412a842f1a35095622e8d0c83c7039c0ef87150e0a10bc68d845d255213e428892a51a1104be241855d06d6039c0bb803f01b2058c0f187170de604ba0bbce7301b214e42bc84e509ce20dc14585750af2399404d93b7006e0954073836b0aba077c38a86df0142252c037817708ce3a1c1df89e084ab06ec0de834f1d9e389c718417784d201742ba85791cca026c9db80e701160dac2ae81df0e2a1c4c38287bd0542252c9c38ecf281a44941a7834d005a03fc0bb825f02f2095473884f91dbd0a2e29c8e7301b215e427284e7106e15d46808e65051520de2ba85791cca12e42a0809b276e039c1b5855d129a288451588371a0233f42248cf119de06f40ef91bb0e3533c60738ecf224a33c407f81bb03be1c54382817909f210bc67f8edf88ba4aa241bc15d0cd64f545118473106d3a5e0ae8e349b8b38d474b84b31d152e2620283ef1dbd153e01b8072859b19b43358b8881b339cc29c86650af21394273849d01b2153c166860b013e2b8a166c6650a7239cc2bc84e509ce127406c854f0aea39940ce8199032a026c1a781cb1b8a18341664dc59ce614e42bc85751cca127427380d912ea06640ce834f1d9e4e1c67e8d0107d2341a2a7c19d0af215d47328199032a371482d8b4d069e072c767818f0a2225d49c3854e92eb027c4ba538782ba21c4713c3eb1c5d153e680842f19fd036629c8579093a139425c85751cca06740cc81951ce603642a78e2706aa5032166c2cd1adb062c0d0c01b270d03662a0819d034206640ca80e706d615749ea854f19e20d3c01b89a300e6269433586d708e6036438c8d6c8a9f15549ea8353031d0d3e7208e4507d633c2166c1cb012a18341a783b5004a00bc166434f8396025400b801b059b06342a782cd01fa0d3aa06c1cf02a5389e713815d19e139ce29c804d0af213940414a3d820228f2738ce73085e39c29c3c02f076932a6018802f195128f60de8157033a00fc9c381e09433012c10a92a7041d254e51e895303b228628c3c0f3230d0ade0fb82b7045d502e024813aa813054c0a680c900360202a03c45b071a0f6a9fad1ff078e4ee60068013102d4af61c393a88363182c0d851358a66154428a5093857e08d27afc54f0ae13d160768f5f00e938ee30c85c89a2b08ac10748b78a7238ea451c6530a2a14641ca93a8913f1e543b291348f5b15240bc87050f591656358857484a715fc3e387e104a6165243bc5b50b5a3f82373c05d0dcd21460fc8232903f025c049829510d5151e01c8103032e03ac0bc93b900e50e0622a92bc864f112425692bc864b113c1c183c4844f040c0dd817883db044c76b412783820512090c53510ed005600a88b281ab0d5418d405b8a6e45f200ac015113e0bb445d80671056131c0a08ecb1b920c6a00ac89f0ce60bb445d80d701aa016c25c8d15044e151c2a1882b0282207c45588b7212613a4457865f0a4e11bc428836911464fd434e82df0e921fc43a9878d1d664bd4093812502420e04193832502f207b400a485191760d4c45388e11e8a214268acd1510555016305905a9a2b227c17681411a294fd61a988a305be0bca885c0ed00e93456034806700ca0c6c4368d151d7a090c7664eada216409a44fcead06aa227a756d40510563ab445d88a703b20dc47a2c8ab098e01ac032875f0ec21e343ff9027119213a4457852727ea4bd2756c8bb098e227c1aa88a703b201ac0338ead09663d12a02c82b1176131c11388c9113e17441aa8807114e1d9484c50938042005c274813a90a3424c42854038a521f8a23ac10108ea12daa00c17522254ffe98f82e6906f20dc2e853fd87ca3ffa83dc53d20f54fee1d48cf6834f149c26881a6a5d3056497442f185be0bc214bc5fd0f861f749268253a766)) (q (ReplayFast.packedGroup 6 0x198418f8c78927f00c400f8f32927b0c7c658493987ba2252494c3dd12520fd41fb889518fd24a61ee86630cca0ec41ee8cdb0806225463d491d8cca04e4489c31f1962058c64f490d921a3df47d1823b1af524364868243047a351a486cf590492355247fcc2f1d2123f60e58507031d23ce1f88862916b41ac10848b1916a22c2473c8c311bf3c4c1218d2e9187092411e8d30916b22d40ec81d513b922d653b81d313c522c64b0895b03ae251a454c11903151c3647e88b10e1a22a447e88b10e1a3512458c8fd048e092411e8d52915309046a1456b8a522d12197c1d9065e15aa452c3eb07be361a450c0fb010d226e1fa9006912b03ec04248939b3a0fc480448898bfe3e9a441c65b2075214e33588a08dbf1b7c25f84d112391b7e48684c512251226329864f1c750de623784bf09110a6e049809506f206bc36f829b0d02026404b88b91086473444a8343068e2294463825908420c7c7db43798536220c42992b3116220b436f92b30d02024c04a84d906f23c242784883804e006409a887d9172214c463842110f90de61bc8cf090bf14c4291885e90fb0264049809522ae21f477e819d1bbd21f604c8093012a455c721485d8752490c76d48578d361a7447348298a4614a449448098126025c8d346dfa566009c00c813a85370a6c4654617884217fc78284fe8537185c069802b05360f6a19fc40307fa3a0214dc0d30056185c1e9861701a6024c01580270032025c01480951052236413c833f1012458c727833d23f604ec32a8377035e0a6c36f48298cee1a3c9e5887d0126009c00c8095027606bc41485310a5a2172414c8a911060064013813b012602540d792b91052024c04a81af0d3a32646428c9b0332215a441c093012a0064013813b035e4ae40498095035e026445e8853118e075c6f385f11cb120a604980950032009c09d81af257222d445e88b11d66197c91a46dfa57233dc10b88290dbd21f630b80d30056232c1e9894307b521e632e8f0690cf194432a85c890c700dc2f78ded0fb31f6436d484d8a56218a19fc345067e022212dc3f104b5185e30b8093004e006404a88cb10fa19e4437824311061a448e6813505fa213495c889b1c9a20940ae82ff1c552136437824310fa19e443380c501a2220c43c92cd0d22473400c8027026a20748448029012e024c14e821505fa222444092df114a025495984e9109a216c0ba83f111fd222604a8ef11baa38e40b1882490f321bc43e8867018a034416d824904960064014820f10f20bf47b6488390de21f433c88670d22220c1258093004e006404a8349026a222414388a9105a214c0e98e511bd2066c77a4889911222a2446d2c51c6d222600c8027026a09240498095105a214c0e988879bca3bbc0cd8e4a91070bf443c487d84ae219c18a487981a2031400c802905b6083c386486791b221e2386c243049609247ab429b8126006404b8029052a0a6c10a4271889e09c2360c52b0d3a075c38646178c2e219c43e88cb0c1219e439190890d82024c0138019005202540d788430fda04ec24e85a491030b849ba46c19186006401381350052034411886c110a5210e1a491cc8d83024c04a86c11086216a43ec61710ce1864479486790ce21e61a9886890cf4f14465485b9102278214dc093012e183414d484d909a219c2ef885a85370d0414d486b81a2033c04483688dbf024c04a81af0132398c73f85910dbe36e2414c09324f220a2422cdab0b2236d2414c0931b7610d474046178c2e1c8e06280192089185e30b88290e46230c44985ab0b5e034401482570462358c17f86bb1a1e21f46af461790521c8c0688029046e026404b886b0c2e356c43c8d630b5624fa30bc0cf0132009c04b85af1272237c4418155110e21140a08d111a363494154844f070617cc30b935124ad220e2d7892090d7220c2d789210b5e237c06780990126009c0aa8845028233844358d1a910f17944464883804e033c0688029046e220c0aa8d0e91070344014823710fa1aec6af487d812a34a40e080991ab60e0c227802b003212cc27e854d0f5e1db41e283dd07c60ed46ab48799aa217cc6b1487383320772435c42f1a3920f63b683c6905320a412b89450132025c6b28d750c3217cc6be48298c32034401490d90b991c8e41487230c32025c6b380991b12364c2f989448e4719dc34880951a5a024c67480d1018a006404b80290e46236410a8d49107a0a5440e829d1a6e0d240cc8852907b024c67480971ace09bc61b886b048e35aa391c6770b4e034404b8029012a08bc2e786550e4620f4727472381a200a41178d590032506c04b8d67047a21cc391872090e7025c6b3809319d203440678ee906420da2414d41f112622242ec85d7019e009c43e9421110621e40aa88731a3205044144879910e236443c882903b234da444c0d1003200a4a0e8888912724f42ec8892a84300ac00c84191dee105aa0fc88d01a20064014941d8462356411e941b842a3522175c031005e0baaa0cc60b22f9505e29e9415868e23425f0c6990bfe14c43f14a1597c214ac50a4a118a5214c450853bf81f202aa2cbc6ad0c4d09ee302827b277e165aa09c3a116b55046330866528222d3a865d0cb059550467c98b5ea81f297c5b98205157d50363328b52a7bf440c97f53c389b22d3a9dbc57d1de5) (ReplayFast.packedGroup 6 0x8961f882430b5e08926a3c2b71b5d351622e8dbe9a8708bc016814c9a5f327c1248dab1b660c048574d2d87ba0ff41ea83851b6908a614d85af0b5a36dc8a88dc2801300240058228996b06f466245eb811e17146db80631b82038c06680c9019603142f58cdf199236ec6d48db108920a8c1358247196a42d22f5c5c51b6e3704071803b07e2092403a85eb0da1204613582c88bd736ec2f58449089a36dc2e28dc28bd736a46dd80e3019200ec2d3808f190617ac6db8f0d10220aac6e185bf0b8634446d284b31a531aec6df4d1186160554442c1152415204602e88110f7a36940dd8da70616494a2f5cda91b76033401d8dc10806327c2d382030db21b6c3eb87891b82092420185eb110a21148fd8dbc99c336ec69480fb19be36ec6d48d111b5a032c6708db71a5a08c2670cda901f6337c0ae81bd011e01746dd80e307d61fe425983bf1b7e1b443de82ab19c134b601880cd07b534a622384491b72501c6db4d11811e0aa411d881119e3112c2268dbf19c31aec6e14cdb82ba328a66cc4b31945335e16180fd0026369487a8db299ab112c8964cd3889a36ea667c33920c5004e07d8db112c2004c6e049619b5236ec07d84111b7a057c2b389610c5e1ab42bc4ccb85363702664c06501f603820f6c1ed0a2247bc1a18192998f438492e4cc59b660c046d24cb5837a06ec6d28ecf1b4d32c61ef8db5009a0f740414cad878e329e2d78dc0977f07140e18bbf1b49328e0aa8da4949711346e141fb83f607dc6d78203019a03ec6d8829504d6328c2078dc10b4221141238a4a994700c41e94ca187a60334040477ba3461dea64fc0ef00e9326e07a846a993309ac8aa4c95860236ca1c9c45d0725324e17e8db299230cd414088dc991f023c7924c8b9b5e32269288da6990f09046e04c7f81e206fc41f4c7b8a22109a63cc0f11b51141e2838daf0e421cac3ae86110be6453c6dc450788c207440328c830572499419c850f1b5206f46d2819323ce494c283830f13ba04ba62ec1bf1b5130be0dd8da8907f16b4120883b011e02340058daf1b4e3c0419c82b904d2098a41dc2a500c2205c39a90b503ca07ac6d582691b5e0a049278265066a496a13fc5ad04fe1f96000800b107d1b8e04884470dc51f568268db884273704003c007002709041238db31b5a436c6d540078b560fa41538449000e0f1c89b8770800f0a9c2d58449000e1f9430a400786fa36d40098007054e03d461782c904d216ac1f486d50e4a1f5403a82230bd6337c6d6858f009a084c6d5826b107636ba617c5ab054e112439f87670c292efe9298da695cf06e40a94a979b8208f48a58daa93bb0d2405281b6928f4f74315493f927e36141f58ffc927f0f7c1f28d9a92531a644944837906e38f20b3c16102ce05a4714493992d627ac0928ab892531a6c34e8bbe923b49e474046e18dc23a3421a8dba8dc310ec2c8c42d1b71047608e82d5128e0b542c886a90cc20c7c6688579127116462c890cd217224fc645843b199d1646330831e86ff11242b383e708d50cce00f83d4823b198416a831f123a1aa42bc8665023a1b8490082d50cc232c454b837f123a157435482d70aea449465381bd0666058c07586630cca0efc36b871903ba06542c88e6e923b24e466886610cca13c22c8d1f9198e164466a46e185aa277449486e105aa09a440581950cc2199418f8ae68dc330bc077892906fe00ec33082d504d20c7c4ee891d01421b8436a80750492335248ec661032a2472573c13915ce2a5a617c66105aa0c7c6674ae7833a32c249fc661127d2776330831f191524fe18f8cc69227013c09e43b795ce2d1a1bfc2cf05aa0dfc07580e5195e4434643437f92520dfc08e866505aa09a44898649127e32d464783b7101606540ce8cb7194124fe13e893f0cc6199402c83b8927b015c09e437f86fe244e16a82890c931984915437f85aa0dfc01e811d0c92324c64483f704fa0edc49f80730db61e243948c95275210b46484649823a0b5413489290cc248ac33283b7101606540ce8cb70876328a1dbc66502c649b454b437f8cc224f213fc2ad04861b8a08ec66105aa0c7c4ee811d01d632c208ec021004e0dfc89e8445023a042c653810d195a070404689dd01fe1aa432586ab0cca0b3c16a8cb102ba04e40da827f20be33141b4861f05da335c15590e286ff277408e810b194e0dfc0ae8cb086ff04740858ca7021a32b43318d211976277401686a90c9207446698515196203ac4898cc7076e0dfc36881e70dea330440d82ed220d244e331866511c50dfe4ee811d0216198c6908cbb021a32b465880eb194e023401d805d01fe0edc36886f50d7e0a3c1bf8cc920ca332a1dbc929077d047601080270c96192416b82cf122604741db81c901c10ede4ee82d50cc20c7c3318d21197600bc00d8665185e0edc663929f19a9244e489866105aa0c7c54b8113195a32c471881971295244e4ee82d50cc2244a617c9dd00da00bc00d86630cca182c61783b9082d30be2318626952f198418f8c9e94ef03bc8df4939927250424eec01b05ae0b544ee49398cc2199449c84bb098a2d6a49cc661127250324f1c46307b5278662e85e3152d27768228946927312fc5bc4929927224a41ee86630cca0ec466c49398cc20b5418f893907fa33524adc459102124e616a8939128f))) (q (q (ReplayFast.packedGroup 6 0x1cfc38490bf02fa0c841338daf216e0bb41b4836b05a20b2c6d845b7804e108c13085b39b5a12be6518dc0884709846d68113022a03344ad86c50846321c6d88db3236a0ddc82f82da8847256c3628daf0226369c08b84231b6e118422d84631b7e146c6dc8dc309fa17cc54f44239b7609846d6895b0d8a36bc0f5844500c2044c6d3808d016e03fc6408c850e56370c232845f1b7e36e40e184fd01820e0c06190f10dda205c384876d0ef216cc2db817d02f20c942118323095e17c48a0472b83d611140898da7016e006c14885b50e56323c3b981c30fe636fc1c1845d1b711b163628db305fe2b9a362c6c508ba00b404e82668fe7111406683c70fe638e2362c1131b4e023405b844504c236b403080c30e121b146e190f10eda033407f801b005a36e4133832102fa36fc2308db71b7616d41c19131078e38e666f83dd01011b1607f802d08ca117c6df86c51b7132b62158db8994701f412082431b62332466f4c95889636ea4adc1271b75203e2d68dc084c3325413045c78b82171c32c46c582fa0c84133432d80fa054a130c02d045d02de05b82a1005a08bc64980b68293052482b832481830fac6588cde8177203c6d240b785420084013802d00fa36b415282a91b6236bc05b913d04c102de6d682a91b5e0a840168267055a370c22f8db908c636dc1c184651b7e00846dd82a91b5e0a946d880c1017602dc07f802f0036009c190936f06720cb46d3817d0e0e1db446e8dab03ce1b1401d8cdf196232b2375c1bf19a90abe2d682ad0486088c395875d12b507c6016807d1946113409385a70062017c71b81f11b5a07dc6d7808f055643f43d886110be64b846dc41f19c6e049c0f2802900fa0ab4375808f012236bc6dc82af03e2116c6d58cc919be08ec6d4822302ba435436890ea8dd70ab402f844d024e1baa71bc1bd1b5138c603984031b8138a603e814e9bbf08fc885437d9b6e0df42d58dc086fb36dc1be844907ba37561e3876d0f061ca26bac09900fa117420b8d63856633226abccc9082d33860938ce106fe36da670c3dd19c21ca46df4ce187ba159c64d844d1b86370414d806b00fa335c8d14ccb88c601f415a8ccb19911f5615280f103ce088c85f8ce11b7e112c8e580910fa933868268e650435206e160806500fa03ec66593da8ff303ac3b1c16900e51cd6047826b21691ba68c4838d070a358a0e6c07d05420a9c6648db0837322546d8407d8372337c03e83dd0ff236dc06e80c90ec506e603e8dbb0ff236dc06e840107ee35d46de40db8822413203ecdbb00fa1fe46db844719c101f66dd81270372036c6d48ddf19be07340e481d11b4a498c6df807d0dd236f4255814510361bf2374cddf19be1fe46ea8db680fb355c6dd81270ff236dc03e8dad037203240af8dbd08221ba444a8dab0e6a36c26f2c15f1b79377e6d48dbb024e01f46d68dc1048607446df8ddf00f235f636d881b8f121ca210fc2431b81049e0798da881b7169c3fc8db701b6337c093840f1b6a1fe46db94070dc1049e3fc8db701ba0f6206dc5a70ff236dc6dd80dd01b6049c1ea923f070a086e93c8db881b701f46d6821f0436377c6f280da824f169c40d8dbd1afa049c6e0481b8ff236dc03e8dad037210346e08db5048600f4373809110351fe63fc81cd1b491fe63fc84b303a236fa6f4c3dd082637048b48db48ff336ec6d480f3089201f46d68061037203243fc8cdf0392369c0468de91c5243c43b683c907ba0212714cde91b7636a40e88dbf0ac61124079807d1b5a0a946d88e2907ba40fc1e44e299b7636a422480f30ff2225466f4de980fa329c6d64de781d636a26f2d0c900f1377e0e68d9d9b5205746d24d75a3f636d2093c07d1b5a090c0e88dbf080a01e436886f5039a07246d28da70956498c0934d57811a377a13fc243055a09fa6a1d29904cd2116133842b064246b240dd4071b7117ae356862e81b707340e48da91036369203ec07d01b6350c6d9407d80fa324c6ce41479ad6337a03ecda91b4a337c42280eb02ba01f46e1814703de36ac01d80710da21bd40dc81c90bd6498c0a2407d99be057407588450372334c03e8d750002000c01d90e31b560a9c1558db11aae36ba6bacd75108a03ac03e87331bbf07246d34dd581ba032420887638ec602026cec0c901b64b5a422cc930192036c117801d03de41146c98cde828f036c1188dc1278236dc11782ed0b4e06e40648d9d108a337c1f881d11b7e115464a8da509661dec82b8146908b370482290b900964e9442289629b3b36f40e681d11b4a36fc255895c9b2736ac1248dc09afb36f40b48da89aeb37046d98cd301b635d46d68d6b1b4a350e1808d429aeb090c15681b91b5203ac13f84031b7535ae0ae8da88ef712cc1e4407d85da032406d822f056e07bc6d78dab011e0aac3bd807d19bd358e6da8db9085a36ea40dc81b1b4d3566176822e9aaf42bc1ae9280845301ac14d80e124ca0a8415e82b31b5e36b46d881eb0452088c395875d232a17cc670d2e51b71256e15684450c291dee0e88da912b636fa2f5c1f71b5e07bc6d58029004633842e285eb0ef636da670c1f71b5e07bc6d580310052008c4f18db7096636fc8d18ce101f9354e0fb8daf03de36ac018802900460aac6e18d51234636fc2598db70b8a278a6a8c2ab1b860a8c6d885eb19c1) (ReplayFast.packedGroup 6 0x36c205ccdc1053607346d480b9017e06ec2838da68173370405c8db118f2334c41f40b99b820a6c03e8d6280c30a9422483e90b5e326c3c1876d0e4a4662005c00b1b5206f415280611b8231e414d806507fe33546df86e912c202e422691a31b8502e615280612079002e1528dc1012202e40058db9071a116c06d8dbd07fe326c3c1872522e2088a06dc09101b636e2180c45f056a33220f6cda900fa06fc0dd8dbf1b4e11740f685110ab50b2e6d480090ac644946df42c188920f7c8b342139b5211242328dbf1962158c64d40c19b6e36b41528127088a084c6e184651b7e030462e8ca727e909866e184651b7e018c093844503de07dc6d58daf05461cd41108bbe84bb36c463c846308b6370c6dc823103de07dc6d58daf048e0972110c1c51989086e1c2838d0435087e0ae8cc48383324c693417d847e0a9463c800900fa1b543928079044249c417681548287379c66f40b7801238a2059c2b10285002601780b31b6e07046d38009088a115422782611b7d00264ad817d1b4a38dc160817d1b4a087c6d680b31b6e00246df805f016e1bb43ae8ca70d7618546e1426184c236e2160c0091b7e07046d3802f012236e4148c45d04c314442154009805a00246d682bd1ab200246d6817d1b4a07140598db7096607046d380b701fe256c3a8808f199e36ba004c261016636dc1488dc30b6a05f46d281c5096602dc07f895b00121d42130c2611b620a442a082ed1b660ddc990831c852309846d882b505220b046d442918382369c017802d011e02446d782911b710b061308db112b605f46d281c5016636dc25980b701fe439c0ae881b19bd09860be8da5038a02cc6db84b300be02dc07f801b18f20b0466f8da904c2370c16590e70dda057c3b98dbd1bd2020a165c02d011e36bc1658dea84c331e40be8da5038a02cc6db84b3016e16d464382608597070419c8da6858331e40be8da5038a02cc6db84b3016e08fc65382608523117c1338189085509868ff93b90795070614882611b8605f46d2808d016636dc05b802700fa0ad44ad81c11992337c6d48dbb02ba11244188d28838309846e1817d1b4a070404680b31b6e017c05b844508be11943768db91b7e36ec3b982ca852309846e1817d1b4a070404680b31b6e017c05b8db118f20a4437687730582117c2328db91b7e36ec165c383096603041e242c1816636dc0be8da504c2370c6d886bb1b7e12cc63c81c1016e023402f82910dda1ecc017854d09f213f4656429184c2370c0598db708aa34a2130c95b02fa369410f8dad016636dc22b81c1016e023402f90fd0f6216d430a421f805a0af40a1cc93045d02ce0be8da51c6e0a446d6826119be087c05980b70286169c0a3826119be0b04176807d1b660b2c6d8837706d236ec0938c8f1b5e49446d3808d102e079c6488daa859702dc63c81470286169c1308cdf047e323c6d780b305da20ec165808d06d63222165cc7910760b2c0058d950e850b0615982b91b6236bc63c823f191d0a4605982ed005a0af4117426184c205f46d28da9037a051c0a18021004e01f41e780131b763704070812705820acc15e8dc31b6220fc6d64261805e006c6504229819a0f4a0a3ccf11b75050e01783db01660bb40be8da5016e03fc017802d01be1114230845b08c608dc6df8db91b76370c6d681c50122049c0a190e707ae36941ee832104c2337a0a1cdbb024e05f46d2805f088a11846df81c5016e116c6dc80910f7a1b44059802f028212ac1eb8dbd081a10446da8f2d19bd02ce0be8da5016e03fc01780b3088a118422d8dbf1b7236ec0e28091024e1d442558dbd02860f5c2069276828702cc2308dbf02fa369422281c51b76049c05b845b1b72024402f90fd0f62118c6e185a70c2902ce01783d302fa0f740a190550dae108c66f80b31b5a051c6d8829124e210341148db4852331e42338dc0828f00b418082b1052102ce2118cdf0286415436b86fb217e0f7405b8221028e36c405983008847050c37e8789082236a46dd8dbd19c236c41808ccb1495051e1ee80b7043e051c03a4221847e377c0a3c0050441050e0be8da51c6e05f46d280ff02860c840a3432d8b8a18b2190c4111bca36a2180c2b302fa369405b80ff0042009c03e80e11992038c6dd8cdf1b5205740de814321c6415400086d71c610a466698dc30b8a08c2114d1f11b8105f60be822904ff0b046e1422982fa08a41598db0845308a46d68db306020cb2114cc870451098613f8dc08453334c0308c7904c205f40898da7011a02dc87e90bf01be032c15c8daf03d60a441148db684c3044c6178da6845301f41148dc082fb36a40be8dc319a6044c6d381bb0642114c6dc85b7004e008403e842301c2038c1308dad00c2023405b80ff005e00b40618709191e21146d74321864236dc22986c59b72169ca0345f189f210aa190c17d1b8616dc013802100fa108c07080e304c236b40898da7016e16d422b832088a705f46e185b7004e008403e842301c2038c1308dad0226369c05b84530be236dc2da83208be305f46e18027004201f421180e101c609846d680610226369c05b802f07b6169c61792c6864330bc046881505da445a0bec5b7004e008403e842301c2038c1308dad00c2044c6d3808d016e03fc017802d0d7636fc0e184251b72114494680c321fa)) (q (ReplayFast.packedGroup 6 0x23c647929321e2169c3d886d5028636d41c28149247e4aac6dc8dc30be6184a0a4c00b19be00340038dad047e36ec36a81431b6a03046db83dd081a05f20a1c03d07ee327a093cdbb192a36fc0608db700d611342238dc31b7202648d140c19b7600340038dad054a002c66f823f18f20fac2248ca71a25001e00382bf261a0032003cdbb00d20034161800b19be01f46e0829b0496100c07080c104ba36dc0038dc304c2119422f82371b7e36e41768221198a12cc0a4832500061dcc36d80ba8183370400682c301820cb46db40c18b4e002c66f8403001a001c6e1846508be36fc6dc91310eda1e0c3948da8801b36c40068dc081770fac64f40138476079c01d8c9f04121c7c36c400d801a169c0a1800d053601f42d685af1b8636dc15a8298801b002c66f800d00d236b412180671b4a002c66f8d6b104d003614d800b19be002403e8c83001a090c1248dad1b5636cc89c90af03de0c0c22282f91bce331c6da80131b6e47b410f8da8802736d422d86e0801b00346e1829b00fa004c6d680bb05660382009c013001a370c14d807d227206e46db88671b76002c66f83f1053600246418127018236ac85781ef0cfe331c6da82c1007a1dcc36d8c9e83731114004846107a20f3c6dd8dbf037200d4829822b03e106e60058cdf1b76100c0938c9f0db21b6c3eb87890bda11ac340855d0abe13d46de40138026050e0e08dac81b707e411840c18016337c1f8803b088a002403e91f700ea36e4368845d0ed236fc1e4877b198a3362009c00d1b86002c66f807d055a02ec89f8daf02861c8486a86d1018236dc22b80128183002c66f8d2d0016337c03c8075007a02dc6da9271070a10341ea40bb855a002c66f844512b6004c6db846108b636ec6df8db908061b8c15781c303d6369c6d783392502079c6d5401387e2344a006c29b0016337c03e82b51b760384093846308be36dc6dc91310ee242fc006801323ee00ec6d5929d1b5a1c8405ccdaf00c34a041408339066a2372009c00b19be090c1248dad253a36aa006c29b1b76002c66f845f1b72118c6db91310ee61b6c3b890bf08ca36fc2228403024e00346d685c3002634bc6ce80728027002c66f80091906000c01e803b1b6a36ac85781ef198e0bb418480ba801b002c66f800900fa090c112807905da336c6d4400b80fa01946e0829b0172370c009800d001636c415a861b01c1002e6dd800d0026169c0058db70172370c6e0829b00ca01f422483e901820afc070845f042636e43c183831079003600980b91b8601846d685c30b7e01f4641800d1a223692006c0611b5a370407d8db11b76002c6db83e90892038c00985a700c636a40328009037a036c64d87830f021db41e382c1079200341c18db50f7a36e40268d531a3d036e05c8dc31b7636a42b18d2880c3002c6db8dc11b760fa422480fb1b62038c06680cb0026169c14d8da919460a940dc80608027002c6db8dc1053636a40098dad0b5e036c06580cd01c603ec6518db11b760184152844907d206e616588fb27e9036e0058db71b82004c6d685af0172370c14d8da900ca01f40608db1056a0c046dd80e11b7211241f48465070637546df40c19b5a002c6e0829b00ca01f412080db01c203046dd40db817209fa025c04d2089004e05c8dc31b520afc84992a120424a4465a8daf003a36ac822808f001636dc0318dc101c603ec6d88dbb054609ac12384492169002e00580b91b8636ec10d89e28017370405c8dc3199636c46dd829b00ca00242d385c51b5a0a94120800b0e861c9411181e503ce36ac02581b88017004c6d780b91b86332c6d88dc10b8a36b412082a50b4e036c6dd8c791b5201f405b82c91b4a09a466b81cd1b561f546de8567001507360259120802702e46e18ccb1b6237042e28dad04820a942d380db18f21c843928743193202dc6d58da50096004c04140db8172370c2318dc10536019403e921a8173370414d8065001202e42d685ab1b5a36dc6dd80db1b56012c0f781b9843600ca06dcdc1017216ac6db85ad1b5a169c06d80cb03f608c206dcdc10172169c2d58db71b76113409385ad1b5a4a846d782ab053636a403e80db07ba103c2088db51b7a159c23586e10f0e116c3a291391b62091c40840db8102495419940b9817236ea05fc2a721e102e605c8db71b82001c6d88895017e36f405c8db71b82001c6d88da9082636d41be8dbf1aea164205fc0bf118202e46db8dc107d2049c22b8063053636a41bf87830f121db41e383c9070612a42568db91b7e36940f6845d039a1bb205fc0b91b6e37040038db101f60fa409384570c1e0a6c6d4807d0b9a44e405f80db1b6a104c6de837f0f061db41e383c9070612a46a28db881b702e46db860f0b9a02fc6e0829b00fa001c6d880fb227236a41be8dbf08ba164205fcdc1000e06e205cc0b9019a116c6dd8db9017e183c05c8dbb261e036c6d484611b7e158c22d83212612182c3048af718d631bc102857f0dc209ea06dcda908c236fc6dd856301b62a94190c5970ae9036e22d8db91b76033405fc3cf010e49e205ccdc10536019400480b9017e36c412082471b5a36ac02581ef00660e141c88a18817f02e46e0829b00fa03ec89c8a971b5902e66e0829b00fa02e46d6930f1b6203ec89c40b9817236fc22c8dc1053636a403e8c7f1ac6) (q (ReplayFast.packedGroup 6 0x13dc5a5839b16ca41c41e187910eea299403785df0811164632e85d70afa180c8278dd88a9b1ab41b685710c122df427b8b4b06da32ac5c0857d121e1f1c40184b92149151e903859289ef0db42a38b65131613945ac84f7170a245c503852f024a1b341bc454789ee2e14283c36d0ae214e429d853316b2281c5b78cab170219a4344898a89ef0db42758576896b0cb45ac449f8cca4922222c06f14c90db61b6862709ee15e425c8465093e2e142a085510c322dbc5b284b5170211cc3358b592696148422287fd0ff61e343d1879725ea0de483384b7131610b40ab8f5089ef127c5c285410a3a14e429d85330ade2d645038b6f08e22d9425f861917024d2c22287fd0f1a1e8c97a837920ce4f8c28044b58a72127c5c2836d118a231c317857909722d9433585510aaa4dfc5b7913d0a4612be9cb9208893f0db44698b651b92139c5ac846f09d62d2c25c8541170242843cc878d20e111662be85d70b710db62a98555118a231c1b682d108a71aec316436d8aa22dbc2918b6526fe18245be865d0bf60db45c287e30ffa409c4c5436d8cea422422986ad173e2d2c59d855116de2d9423985230aa615543048b7d0d5e150446288c709ce2d644c591450f161e543d087650a0205cc31682c305660db407081d301f206d450344538aa22dbc2918b6526fe18245be86ad0bf6186435a8579170212e43379239170a139c98d8b5907622d2c8c983a10bae0f0c7fc44459bc62d92093c127200d10fe33e91dc8847197432f8bf487b30f6426489b087b30f6426684d917dd0f664d084bf13450f5624e906c87a308740a082f48797015c24e906f02750e5618882bd01b50e467908ebd02ba35521bec65f24450ce633683338cb64412196c4bb016d0c9610882150c16448a181c1bd03b90c060b185468597195417282e311ca33da164c1cd0b1a42048c242c18cf6154c31186bc857719bc3cb87cd096906460c581910396144a157cd83085e3602156c41f1da10aae8e883d2854b06f427b4299968e0e8459f428194fa0a041cd8a8085030e8453e427f940a2d5c092898884fb3f4c84841ff8c1207fa13dc165230e43142424271836a013c0d94261812209c212ec7f50c72164a05ac3450169092e086818c844b47441eb422388be4aa2110c4d10f71087e1ca84288437086c10f88df0442158c6a542219ec6090c6a6421f9186092411e8d5f0ac6357210dc21b1e3a3e342b18f8a8437086c10f823b1e52158c7d8421f9a82158c6d1421ba5c63eb2109cb6b14ba2af46b08b6c8413182c85641fb87421cc20fbc639205907c63358b5c83db0d240d9416b8d1605ac37f880483cf182c31741cd805e007c09a41c1824a28020becb51024a27fa0a4c8190292136426f8c24801300247058dff04d6381a0a4c81918ae20642698c2c8287050c4e889b9097627120a3c1cb2631050e0a193111369050e2689048824f24fc1fb8d8c81e3148c2ff8421087e22b2060c65319ed02fe30685a2817312fc05bc46f074214b424340b58c163b02059d14b0c5d01f61a1866523ad003e09c8d32801b01942098ddc801703c405f400980123ed41378f70801309cc1368f6a800f03cc8e2400580a6347a001c00905da02d46d680b71b4a000c0038005215e36ac6a88d46800b002c0024009816a36b405b8da50016337c6d4815d0006001c071800900fa00346d882a3001e36bc6db8dc103ee0fc423380b90da2435c6d3400d816a36b400180b71b4a001c0068daf1aa236ac0f780b2801b02d46d6800d016e36940058cdf1b52057400380e3001201f40fb80b91b4e1ccc01a803b1b5609f410740b986724a14927874f0a6e277205ac0b71b4a002c66f8da902ba001c07180b51b5643ac36d878900060ab46e18dbb1b82100c3948d28816b000c1528db1055202e2006c007019a032c062800d0b65003e00182a31b5e0a9c6e182a51b5a324c80e400581fa001a001c147000a36b4001800d9926002c66f90b11b25000e05b8da50016337c6b580b71b4a38dc0028dad001a02dc6d2800701c6002c66f805d2166000c01d90e31b560bb4093400d811e02346d78ccf1b4d001605b8da50016337c6b58149000e038c0608db1001e0dac8658149000e038c0058cdf00e200340008004801f052405b8da5001e38dc002c0c11b62052405b8da5000e038c066800b19be01743de90f12166222c3688725000a01e411183dd0786169c1ec8db6801f02dc6d2800701c6002c66f808f011a02d46d78da7093e003a060c149016e369400380e30016337c6d481bd001e36cc17683770182023c0468c8a818302dc6d280071b5206f46dd80e3019a002c66f805d0f7a42cc368803d00f203040a18db48293001c06680cb018a12ba0a1c3eb1b7a47ec6db412783de001c065822e818310040b48078800f001c006c0b71c6e3692003cdbb024e03046db800d000e36b4152800b19be08fc63c81431b6a00f41fb86e70fca02443624143828636bc04b8127018236dc035800d000e36b4152800b19be08fc63c805d00fa0e140a490f1012236e422d80e10576370c0be85a70fca06e61ee904c82fb001c6d6880f118105260608db702920f4c0a48127018236dc0058cdf001a001c6d6823f18f2116c6dc809107ae169c41d41439b76049c0608db7001a001c6d682a50016337c11f8c7900ba) (ReplayFast.packedGroup 6 0x221e443888c91bf237c0cd81991cb5237e00181971be523763538626910f221c0ce81971ba5231e0628080918b1cf43a248c39eaa159c80b4229870a103c114489b87c6226a30ad001201a0f7c80a444d889a0a9c30a414988424b720a1c1490285230632c841f88fe11f401942ad883e0ab46e6843b1dc122fe226846a915b32dc49e85a2915314a49b048a5a0fa368a03ac0750e6600e4001488b88be109243bc08d21b90cde0e48337115121ce04e872a90cf219c4f485d513c9219e2ec85e3148921860df81c51d6115862b08f510abe30f22b0c56118792116298852d143d20fe7f988771f4520f60d781b70a6e4cca41dc03901d6058c0384831811e0a8c87844c7937a305c26389ae904f03ac0728dee8f7718343dd930b11c913764de89c5180e137462b481b8a1e218447e84a29033194432a85ca8f6b2bbc57e860118e915a6143862e85770aec3da8568902f175c2be8dd8902b19749a947e58fca2d242f38a628c7f1784301863e902319a42ee8686901f1d7c84c47f38b0216ea3f2c5dd1ad11f560af8cee8f771eec2ce47bf805e007c09e47bba44208342d2417d82fa260a3dbc98d141204945ad47a59cbe1e8e9748eb08f3b197c597477b9152420c0c547798cbe29623bbca150a5e149c50b477396e6280c0eb8b368d8b1b145f38a3f03a6273a3b8ca1303b228923aecfd50a25192e328864b0cae350a3a8c11502991d3e32a8651060a172a0c8c1910a311d362a1846901e11b9e0dd86e689ef180c27b430183760c021bfc0f306fd1d2e1f488a48e8b180475244678a4622b2076c0ed08cd1d0e2998f5e8e3f00b438f473f868e45920c0c58f030108fe11f928a844b191c1124735812644ea2a7c0e50a9d06c616a81b08e6700dc6f6438189520e02113c197044d140e30585028e5714d490f4193838e064a392c065262d190e32f86428e4317f4994471f80364982247c52d091d1c760ad8d3c8a070d1498343d987b2140a171c2e322d51bf62f08aa88df70e141c784a4828f14440a346e980aa426a373c0e710e51b8e02983870769049e093893f07de0f9c1f08d82824f049c37183fb07e6362a371cff5080235fa093c1271fed0896326865504491b36099813110811b1e15e8234834f15f42ea84bf034d1b1636281d503b2286a362c95513391a2629483a109a2416a31fc65b0fea1ee43e28635121d188e2ea8c1e896b2a342f18c40808b093c5c28045096a182497544b5808a093c5c288d3269901161278b8516ca0db45bb84c5096a01148538b3a896b011459d836d0d122dda219c46d0ca64eac24344078eee101a127c43306da2ddc4c58b650c462d6432f8529008a093c59d443386da2ddc0228b3b0866262c0ec8b650c462d6429484b50bf610e436344338c462d641b68b770a5212d40228b3b0866281c0eb856d0f6e1e344c58b65024a3aca219c62316b218fc36285fb06da2ddc29484b5008a2cec4c58b6503b210cc363c89f25e91b163118b590cbe0db45bb8529096a011459d871d0d1307644c5463f8cc20db49bf8fa90c7b14dc9ff443386da2ddc29484b50cc210cc31e922716dd18f629b85fb206e4e5a311c4b5008a2cec1b68b770c46281c0eb85290cea1a3c5a5909d1f81188e4c584b50be62d2c1b68b770a52011459d81d91f821efc3b28a6522222b14309c60b210d17ce2748dc88b8b179433983c30afa08742de416b828205aa2e1c74f245916de118929d0b0e167a022c04516fa048c46388c5008a2df430f93d70b6b0b6491d4045808a12d62db8b64808b2d940228b85096a180c30944b586a63ea2022c353008a016e30c92d90c5901165c080450cde2d92022c04511b22c52022cb6516520b7c5c0857d1f5219740228a0706da2ddc02d8345283216d436387e70f161e94a008b6f0a6a12d22dac46f0b85016e59482df05da2e042be8fa90cc219742c78ac50cea2994108821d040a17646b087c10f9a1b1c236846f10a22d647b084e90b7a0f0c5a540458b6a0db45bb8347008a15045b285b70a862dbc65583550a6e2e0458a88d10ce22df402d860b158a0b9c7d485f3170a4c84532909304224cb202dc57d0cba19c429b805b1d8246ac5c28b591f522ca423782df06d724b498a404596ca06541b5836d16ee17145c283531f52184c2fd9397210e01145ac461386da2ddc2da88468be7175430287b88b8b0824532836d05ce2ca41aa8b1505be262c1aa8b150cea0db45bb908f0e921d343e1879d20fe18fc2378b59282e1a3c5be8b4b0bca37622e1cb5908e602d45b745478aae471a1b8c67723e64b7c48282bf1be9093e1b68b7703b243a41b8863d1f521d841af874b211e2c520d3c54725e904ae2ee821d049d0116237866b09a2149c84881a70ffa1fec402878d0f2e1eec1bc92f5096e11d42b48045037a055c09580f30de6457220dc41b22ee10622dcc1730a3116de1b68b77098e262a2dac36d0a522dda2d9cd61268a44422c9c2df211d045e273814f0216045c48045078a4a05d44ea44f78a5a4cf2222c66325f50e6e2668c3286db0db41cd8dc917090e6e283836d86da32ac5c084f716960e6c5ac84e716ca2e142a68445072e0e745be859d0cd615ec32693b1266111161cd8b5909ce2e144c58b6506da32ac5c084f71696176c1e1866b0972111445f439b931612e41b68cab1702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c9c8852f084621b43418b47018e180c352876514ae27bc42240c7968e4e44211886d0c16180c3fa87c50f1e295c4da8299018d1a0e29786610346052431e86830a5d27be9c4886d109a27ba49fc5ff084216047444015802a24fa460c0151181107e00a841e8dd3005437447bb802a1eea366c0150d990b2e00a82ca908300544204005802a00124a3c015128d284e00a9228940f005491049dd802a4f5a4eac01527cd26be00a93dc931700546ee4907802a3d9a472c0151c11221600a936e8917005424547cf802a23923c5c01524c91cc600a913c8e1f00548d142d1802a0b42070c01501c100ce00a80328a5f068c267842327222d1c30183a10e61069e30588d28347069c0a481a3168e180c1d0835f0c4614bc33a886d24de12e416941a78292068c0d389f88b771f3c2dd41a78cc22d1c9978470834705240d18bd517b61c3c509852f0c060e845e789af034e1e2c5eb87a10cf6186465588330a822f442338bd88e1f2f6c4d88bdf0c060e845e78907034e11c45eb86a711a511c61dd8180834725f40d1853b09e615e20d1cb470c0614b4211886d10261fd438787930ffe262c4428a2b024a074c24681a308da11c40b991351821262e29684d9074209f2311c12512f915c60e9837282932cfc0a4898b0a6614745a385710846285431181490ae22d1c4c5851d0a662774422498b884605242b889d5168e281c4c58845142a2774311cc0514fe300c1d08622942b13bc8b049dd8c062772422cbff08de30542fe8844940f19d42a386610aa232ac4f281c9031611fc3bd49e58aa244d45ee851693ab275459f49dd897611bc436934693ab05242118b4713622d14301852710da1fd43c7832d168122ae25d92a2908b0e84436932f254515c60a488ab17ea180c4ee88450ae227524eec60313624e444eacbf317f621b44238bee8ae314cc2b849b591a626d24e7c607276926e643692089157108c4558b470a5a133c14c86030e6321b43fa92a30f1e18dc9048730936b304c1968c0291572d1c301852d0292154465588aa9363154448b49af81722f3a4c5c52f0a4e2892488d1e30a2d15c62a884f30ae12356951863724111cc660b832d180d1a2629683a10d1218d431b88d50e61239e27b90ee8a0f4e7428347a78f4e242a3d1c5810f4523166b08205058e1e9e46287ca8293052459f47a385be19c43f391c90fbe4eba0a4c1490d072d1c2d48b428c4717649a945a98742180c47344ff85be19b43f343238bc617545414149884621b40a48c0b17e23044301852d0fea1e3c05c8bfc82931e8c21185231222180c0a48bf917f610842bf910104b22b744c5860b11a62fda0a4c423029232ac2a084710742180c291886d0646108434184ff0f4e234c3f0860b0dca2b8a191cc23179a1e6a0a4c42308e221b44d78623184616a461040b78afe108423883a10a46052405b86430f220c8c92545a98afe10843018523220221e444483230b5240c2311c60310da1a0c31149af88e20e84301852310da26bc210857f1c8e248c47e85410f821f1c30786bd0f421f6c33393950bf20c8c3f749af90da4edc60f48fd884223f24c5c86d27bd244629187a3084621b45fa8c1d08e2306c2ff8421111240d42a08cab183219a42c0917323b11e8e5d98bb7175e2eac1d086030f461e6a47ac4210a460e842388dc909720bbc3c8878b0fc21e843fb93bd09fd1a0e2bf842108e20e8429692a326a62224851868322e5239e997879a917719a419944fda0063fec27e8f0a91572d3459f8b4905322d1c0d38b40914f0d0c84b424d8bba0932442cbfb07423072436c6990089216629a84e7105520ce2a886bc89bb07ec90380b6898f131c26e482b8aa215ca3d1cbad097e2eaa2b6c4f524650df684e856c869f1a6c81942af910a053a0d6c2af19cd05ae29c84f280d313340b5406588de0df200ac01510d9009630188b280470d1c1bd4015802a22aa010c5ff1d31005e78b8f7b0ac63dda00ac0150042082400b8023004a083c010806900ca0ddc48640d7877602b2063c5d911e901ae26092f4804b019403584171056009400b923b1ded02a629a922e8043008c00b8021015201a403280c701ae0b6c107870c826f3434273864f12010086010801480cf239c78e8d4104763ca2010c06703ce04743058c2b00ce182c24f834f0152008400b813725762442033c34f03ce02a4419806900ce019477d81ad1222239c3d1434f90660d3c45381d303b222ec4c586b1069221645cf831e9317229c41981d91176074c0f3811d0c160d3c615885923a620aa419c015106626c4275882a912311241e2487b8c1a421a054c0a910f600544c589af09d622424d8c31f069d26be6e4898b1121268e9bc901e931744641a74961808a23262ff833291671a6c9f746898c061a22415c06b00ca10621a7c34f105522be0df81dc869f019c0328021002e0d3c241813b1a650d3e45788c91156229c4b0806700ca0d3c75688b292c3139400a48c984ae232247bc49d18e11d2e2378ce2867714e46b7412f8cb20cec097464b8e96367c9fe900a85730ae4325474b91ee1d2c6c8495b85be2c3a0d9c11b0365129e29e84a692ab193432784e920e50de6297812506f124fe3328111092e1ba2496c58703de167a487c46103a21cd247ec923247a1fda47dc1d11275223663682591785) (ReplayFast.packedGroup 6 0x32ac116867f0d02074430c88d30e9e156c2e586ad11463b3c565452b86ca0382283d147082d0d762e085bf08324b6c834862c86b70d6c1ae80e0898f1a9c317422d8c3208b225aca730bc62f92116c2cd0c4e182c3169355219e0b0c2fd91db0cfe1a0414d831f096a08b439a8cc9098e172420b858911c6451c0a791ef1a6620cc1af892911f2220c26c44c7859a189c35688dd0c1618b486784b5045a15e425c829b26aa332439a85fb23b619fc1e685c10e9e131a26cca550bc62cda263d0cf055e1a0418f82c30cb220cc1af9047125247bc69988f91106265c4cd8995133a26644c780b78cd602da25ac6270c160844340831f0c5a4d5486782c30d5a17ec8ed867f0536173440c85cb06220acc97286530b163b3c8e18cc90af2496c28c80f9121a12e47658a551252196c25a903b0ba214b454243d9899213844ae42cd8c321d3c316867f09b208b4313881d01f60f6433284c70d020c7c15582cd0616179c2f0908b1a7e258c764815d1aed14062e685cb08c24fb226cc5cd1032172c32382ab01be131e066930487b31a041ec84f3098d029e00d80a7107912d6894865b0ffa1ffc26c84b509ff2f844598a2c89b314b43f144c787621a0418f8fd70502178c2f38b46898739042514491a2521f8a20ec6e909490eae4a78be1136d0db61b6897f099a2d3a1b6c4bf09b226021b5c61b079e1732195c53310550ca6332847705c638fc1d583a30e3e00ca129c699178d093e085831082c317f4129411780760a92063c2cd022e236408b8353018e0b3408b824f0652295c0b0821110d219d42a3831905a2016c29a84770cca21443bd870d0a3224ac763432982c20b349c28b4704220daa0b0c2cd018e045c05a824f270a1994a0282d50cea0ca428181b110fe0d5c1338d43005a3e54248814d02c10ca606382cd022e093c3058345093e234c05a8b4716361974301832b270a1994a02851d0df234840a68329160e2d045a1897d0986286a127c11706a6031c33282cd0cea184c108836d08ee0c640a98ab7083a13fc52b8205160e093c58d8b41098e25f227fc0c70cca0b3433a861306da11dc20e8211156e0c640a98bb315022e3c4d48c1b180226d4263c14104b23ad220ed29904c90db60638613059a08441b68b4682c3058452b436da70a184c1b5d117156e295c5838b41168625f402282050282108475c4117822e0d7c26343298652288a08bc0c7059a19d426384ff022e19942a3836b168e0db420e8b2c86db19d430c874f04ae0bf41b6441d8a0e295c20e85010bb22d22280cab7040a0b1c3d38c1f0a0226b2283cbb114d62b3c4c88bb50a0307642d944ff859a131c1b58b47022e141c59686030cba140427f45078c3232ac0e8825705fa4f242ad45018c06295c20e85010a3e2d0a280c65d10da2adc993897c89ff21b45d88a6b159e2ebc9a08990898f4f14166441d95be304c4628c1486db0aac2e6436b818e056c166432b90da304c6048b8d17fe3054291842108e61e8a08bc0c7059a184c5a3811713f22cb45a2865d10da180c42643198ab20724090411790b22d0c30989f9022e2c6a0adc6751a19045e0ba88590a6214e42738613165a2d044be857308e6074c2a085551036140408b9385008a1eac21087111e1e3a740ad884e859b2d3418c835305990ca65138a0b145228844a689df0842050410e8ebe859b2d1c301831906aa0ca41668b470cb60c64063886d06d60db458d8b450a5620343a08b0705be2adc5a184770a6a01142bf825922020cac20e85b886db031c05a8b4286d70c641948b47018e0dac5838ab7008a4b0c52b436b816a184c511432986320d542918b47059a2c6c1b583290cda21b42639208865313e432d886d15920ca44068b910fb61b921b5c319168e031c33294050a3a2c1c336836b10da0c8c199436b8c324842166cb4706322c6c1668355018e0dac58382df06da1d5c5a1436b8cca14e4a028ab6859b0c641aa8b1b168e13fc58382cd13f20dac2398b4086d7196c436850705be196c436884506d62d223abc25908ee154489a872b02e61074195875724050dae2be836a8a9b09648ac44ff818e199418c8539280a2d1c4d8875906aa2c6c32d886d16822adc5a1854d160e11cc372857f09fe1f7a3acc66520f51416210847302ea1d6428246838c260b9a18cc31912f914be2ee8c1889f715444394319863214c45a38319165a180c32e886d03a643a218cc3190ad62892194cb8d0a3e2e2a18cca2513f214bc0638665143e2d34063866507762adc58d89170aa20c6412c83290ffa409c2918bfc86531d4c3ee9203065213ec5a1452f8d061a8c4d8852e94cb13d479a4a4b83b2446a512ca25148b180c5a34a25a4ce21b43f187fd169a409c5a04a1f88e212e44774a1b82ea2c0250cc5391055285e7088fed08763f624dac205168d143e28789b482c325f450b8a1902c2057c69c8d35085a34ea50cca1902ba36146cd842d1b2d286679e8f4f1e95285e50b8a191a2e34742168d1a943305a475182451d3d285e7738ed5085a3b8a0d6c1ad19da10b421d8cea93df0d5443589dc936b1cac99944a7872e129a422cb4d12fa13345a04683983a26a42668c008a5f21b460e8c01181619ac29192088847147c739414985d60aaa063c0c706a6052214cc66b0665031e0638b3e834703e405740c7965a)) (q (ReplayFast.packedGroup 6 0xc862d98609274e0c84057c3690b6602bc3d580b71036179c3318609252e23ec41e40af8b6614244b28369015e48ec07c8866815f25941b48509015e219e40d87e5816e0da42f390910ffa16cc30493a70d02081c18b898f0bba219c90487e5199a10d4646498f895e1a6464689e7013e293223fc47f0ab2061c28d4965853616cc30493a70b6a277247dc5dd095e235634e869914e120f64c7886724111f3e34e869921f6263a3b0c29b0c5e447c8678cc8864302dc340831b05361d84357837b0c4a0b442aa83208ec30a6c31782d913b9186e9ec835911c9179e3348964883b182414d853d27f60ea420e8653107a281a2e8c7cf19ed16ce1b485c08a1b14c451844d98b66179a1e7cba309a22e521b4c393016e13641b4853d079e35bc17343cf879e23ea1b4c4d9016e143428e88d70cf6186465581d113322354419862d17be0b0c159836f0af20da43b084b903021ffc2e8861a933314344cbc5290a5a2d4a353c5290a5a2e4a286c4d9016e1a0414d89970a76235c33d88d30c3232ac46a8555058220cc2fd86a70d5e18b418e82b30af20da416d8cc90972060407c821118c647bc92f90470a1a243493a8a68932f265c26c82e7016e23ee30c88fb06d20acc3164997816e0e4c1e7c29b0cf6234c30c83590d4e18b416883cf06d6122428649958a5228fa4c9c3cf0ab5136646b84d8910714b429889fa8bc714b42988a0c89b3136444185e326b9220e29889d889b344a426c88830bc62b02441ca4909b3264c4ca804509b21a641638882932b26544c8866d1371264e4c989950bc6261c2668b60932b25642668a5a932726444c992750d3a1a641a98a70932719b42f192090d3a1a641a98bc6932302dc52885e31621153616f854c931f1a7434c8bc892cb19ac3368b9890cf181c2ff8afe8fcb1e3432d87e310ce1a64621439387261f923aec5330eb9258e101939a8ebb19343ae492f8d024bca1c9c8d7072524962c49232876f181c2ff8ae087270e4c1db425b84b624944978d7e92bb422c6bb83f11fb90e4e46b839292a324b410748d5853619ec9ec861906b20b44316417fa66605fc2a8916c90cf121c46a463b8272000a243c63b090d172e299819084fb21042e540b784fa02dc4a8886692a714a459a49518752182446b862727360e9c4f193428927198c2cd8492929b1a7434c8ad48ebb194c2a8875d1065243e1a48444915319ac3348b6290a3278c8cb86bc80ab19ac5a7405180a201540db43a58b064b7c1c2932a84fb02dc30486270c3e0d9414d88d70cfa198c42888a9072e166c48782cb074a19641b3835f0c5e0c1466491fd0836120425c93d50f563ea49cb827c921f21444548059016e1824313861f271e083c1b3830491db1824471c6bb0c4d22a605b86090c4e187c1b2829b11ae19f43318cf70caa4cd443383671aae18ba428c365053602dc46b86090d024d642c381a510ce4e9c1aa836706be03843178627060a03ec16186bb1f524e5c4288575063e1474486888314a9214605b8609274e235c340885090cf02dc46b87e484fb196c40987e324121e4c3fe866904fa2d5a3a7c8b10bba1d3a429c6070bfe2b6a1cac64d0caa194c331918f07292146278841a8e2311942ba441d80360ebc38883a70cc60a6c2ce86530c9a1072427c2fb239d20f60988e3e90571d5c60747ab8a5214b43d5446388c6303a0d2c2312042069240dc81b0f4613143d5481b89a212fc62a85dd15251eae61c85dd150d1e8e61485dd15091d662ff80448eaf278c313474f92a6074c0eb89cc8e6b33dc8d0859e8927124c32c4711853616942cf83af140d191e32a86468dfb35e473d81631e691b969b9936d0b491b0609c8e7b1e6a09fc2ee88b08c8f41ac2cf434d85620d3230dcc270a42312a2e3d081022116ce2ea8b388647007c4f142d387420b4a116c603280502de1af822d064616cc05b85c70bba2f14639869d0bfe0cec62c8853187d171e1918a6d15561a742ff833b0b7e214c54440b7845a16cc19186810baa178c55689650b8e219c48b88ef0aa20cec25c80b68b8f196c5f087fd204e16e22d9c22d0b8e16cc32385dd178a186c6394647845a29b4555861b8d3a17fc9da85be8b8f08b42ea85e314de2ab434e85fd0b8d02de49485d50bc616e45378aad153a02dc54545e797d6177453c42538d3a094a2f0c5c70b7e16cc51d88468b8f4f4c9da85b88b6716cc55145c18b822dec2ee8a608b83175497645bf952a177462c42c9824211742c4428b85920a2a2dcc6810baa27822d9c5dd18d514be9e98b7282ef0d1c29b817f02ed0c8e37e83230dfa14bc540458b815235b4090417791da05da2c4c4770a6a06440868518896b0b6431743cd8a5a14c42918a2c8727179c2f08a6086bb1a0427a422d86aa08b2194ca3b0bc622a2116c61904590c1614d82cd8e62079a116c681063e0b34116867f0cb60a6c655862d05860744159833b060a17342e4830b06ba12e4469835f0bf6182c40e935501f6156c20b849d065234cc4c283930ba212d44c986c112a10e4e403876506de1362182c6650cfe0f341e7855b08ee14d43a784250b8e14647678310845b0b3433f8681045a0c1430d83cf06d61724278835c860b1624182822d0d0213c40a1858919560b341ae867f063e33447f586590c3212243168393121e3f9c2178e0e8b13) (ReplayFast.packedGroup 6 0x19b4340831d001e1a143fe88030ff61d4c39687d30e8e02749c08221002647f411d926d0b121824317914b029a34ca11dc2030cc618249c0866d0d020c74007823b06d216fc46b83d11cd20934593423ba6761a0418e8a5512f62c6455a85bf04b24dcc596806f1ac9004e3408069001e0c7404e86630c124e041108013274619b434287fb0e8e200c3e9872d0ffa1d4c11d839b07a20b1c734858916362c9c037812a87a30f444b98ad30b262bc21e8c581043a0bc42de8acf07862b421cdc09d00d2198c3049381001e088433686850ffa1d4c1b4ca491cd2294a11dc00f0cda1a143fd87470ffa1d4c52a897b16320da459c82df07a1004e9d186090c4e18bc90c91b1205e004c07c8e2c8443198c1dd409d801e19b434287fd0ea601a430486630d020c741109297096e027411d8589093e18243319297001e19b434287fd0ea61a0418e85bf06d213d41cd45bfa676003c9f98fb90df221d4561409d8d020c7404e849e86bb04cc0988a06813b01a42ea8681274612dc304831d06ba3de411d809d24323e7a1aec0690baa0d7224fc00f093d12de00786990bfe254c7d9449f8d0216e211dc9591496297a110c06910f6003c340831d0b7105869d1826900264c2c11940b98a7a234204ec23b047235e444a8fc28027163c1ee8fef27363df47d190b91af6004c7f640698cda003c32d86850ffa01a440c806901722d54007866d0d0a1fec3cb874716c2261c3e7846f028212dc2a0809d1d362dac814891716e502e6034800f0cda1a143fd87470ffe196c5b087cf0b7e44a43d682e680d3003c05c816100d2003c2fe869911063eca034c66d0d0a1ff43e18923072e242c2fe86990cca088429c849f263e208c7d985250c8a01a41b9c959040a25aa034c66d0d0a201c3b281d300d20dca322cabb2056296a034c66d0d0a201437f814100d205bc08f82450152297224fc66d0d0a1ff43fd87470cb60de65f0876084431a0418e82c91e6d0586007866d0d0a1fec3a387fd0ea60de424f822102c2060441e41618d0a200c1a4860b0776047487f8160844319b400786850ffa127c2fe86990d0213c41cd8985044225fa24fc7e5169d0e6e340831d07361914929815123a90de6007866d0d0a1ff43fd87470ea60de424f81810f5620f62c48593156640ac529449f8692182c24f4379801e02e433686850ffa1f0c48588070eca1fec3a387530c2606043d5940f0b12164c0ec8ab32222294a05ccb37001e19b434287fd01722cc43c6883d13ee25ec1bc8b2e907b003c33686850ffa1f0c41e866510ce14e498f866d0d0a2cc43fd874712f6164c58c486781724d8c00785fd108f1a647d940b9801e19b434287fd0f8602e441ecb37121620ae52a8205156902e6336882b166e182c1a4800f0d0a1ff43c6849f166202e4597482b966e003c33686990bfa254c19947778cda1ddc3dc481b9752096456b481997c2280a405d35f0fc51f9600784f68dfb1914a04839a8c8b0e6c0a886fc8593191416447cf930e164c59247ad89f622cc5b547ab83020da23d1c3c31f791d864fe894b0b2627d2344c35313dd1316268868881eb03d445f41f78c6607da211c4c508451c7e017871e85730cd415c4751860e1d423a7c699242d097632e825c8a4f0174859426180c60982110c52704410036026800c8b6f070c3d642b1856216da0fbc69f03ed001e0df80068c2f148c30b47218a5a1c822c4c96b1cd225e2164d085140104fe2c4842501ba04fc1644743801e24a45798fb28d83195c19b91348d67438402b83b88b1703742c545e78a4a0ce22f0c4b90af2050a2dcc4f11fdd14be298899483671ab432c8111036514361a181b689b314a452f4177819205da23fc14d02a211ec48043ab89ca49043a18925074610921c9c52d0a1902be298852d1465003e1d5800f0c16421c23f83ab001e182c1c993a7015e0e9c1d485d507b64d0a057c3930756003c305847f274e0c1426c80af0bc113662aa88b6815f11fc007860b075613643328341243a127c760851d0b7202bc29745e189b21f3c2f040af815e211a2eac3a9273517060cc880a8b7f199430593810d0516ce32b86512536206226cc6030bfe2aac2ee8c728757003c30593a707560e4c007829b09b21eec017866308fe182c34083bb060a0324278882a88ff069c007441d8cda19a45d343ab801e0eac06480cd06090eae007860b274e003c30583930536234c20e84d90cc61eec00d802f07b6109423f85b30b7e15548228577082e12e41cb85c10d6614741b180b70bce196c84887fd0ff61e343a3936b07561e8c52c85dd1772164c5ca45c18aaa16522dfc00f0c16234c05b868110360c5c27886c08b670a6c4ee44d9801e182c46985c0883b182c14d8731128d0da60228b1f157639a458543298baa26fa007c00f06d20e4c19d832905ce10743e791290a5e4ed42dc432987260da4007833b0cca16cc194836909b244a405b8681063a1d3c65985e08653003c1c9833b07260da400787610a5e0ca426285b98b7216fa3b0c6650b6718249fd83a9274e1954326939b266a4d0a194c36906a61f3c194912924ea2642057c69b0d32318c2ea8c64801f16cc30480af0c4e003c190c6bb122d003e05b8393015e16cc304862f0642433c9d383690ec2106c0a98681063a12e488f93d505b603e400788f90fc9))) (q (q (ReplayFast.packedGroup 6 0x32e452b8a4914c6276452d809f078638321bdd36d125608841bd483d839a04fa417cb4909b62dd20cfc7ff11661ff434c8be1033e1f8a414c6b1053d121e24387e2904b14c40f4481f84b6105c06347fb819e025c06280d101a6375c82287fa9033025c3fd4809940e23023fdc29b01261fea402c33b12551fee004870d103d1fc630c85c88a570d9c29547e593d2027c52747cf85be48c2126c60b04991ee62948a9a8b9319ec49d85c903a2264a3a4c7e30e920bc21e7cfb3079e0cca3aec6350cd210743258205159905b623b875d02d916ee23784bb0e410a5e2ec857f052e16ea2e8c21d27f11536300854c8b97281c2e8458b9a6620dc41245458a8a106a0d0c58b0342172a3d6c65d22651eae6848a3d00051e964388d708f2f1ad43954777800633940ac8dc68eeb216c1f8882e8ec31a7434c8bca872707240c7431d82ae345a057c0af0cd20e4a057c65b0f721a14057852d0ffa1ffc18e40bb807602ea39dc367135d1a9e0ec86a68d8318d432543cf8cd219b41e746a783a627c21bec1d906f90cf6360873b03b22902125c33d0d4e092a39dc99f0d822872156c52d269106b62d681ad02b20ab2353c1c9067915c63538956880b10142b88d068e5b4a0c3134705a2be18ba37fc7930659162e22092bd0b163b1a30ac01f00620264460842687db224c20192fd1b1d0f8630a83ed07c23ffc1f38ff88c2b1bfc30a46fd95d61bf237fc89b1ffa0fa47fb43e187e60f8480546fd8c0e2ba236fc89d04b223c2367c5150a361ab449846c183aa074c5f446a793a2075c4cf464b8cba4b02322c69b0d3a2f02320c6df123224dc25d89268bcf35ec79b815d1d9916fe6a182948b4745bc3f544f79ea20fac7a444058f4a058c74b43ff8b4613dc20283f907fe360a2d6c6e1123a39fa2d1c4f70b460fec1f98d9e8b47361c2008ffe89ef13dc2d183f507ee36822d1cd9b07fa40522c4c4272776471a2b8d2e91a4514ce30485870b4513fe27f8d548a1f143c2d685af1fc5143e7cc85ab1f4913fe7cc83eb1f3913ee34286cf0b2513de8008ffd080636120f0c0eb03c1096e12d864a81b3036479b44f392ba35ec7f683eb1fc1137e8c992832641132610287a6896f14cc4f24311a5120c4224fc5370889102e23d850e8813148c4c1416f8a6205ba0c5c3670cfa14cc1af85511066244422f842513ca00bc0c543d188ee02741c38518873749644208a1284bb1a1c3fe87ff0f86097219cc69d06710de625f88e686d3025c049829c863b17fc27f42f38c164b3a13bc52906650936404873122fe0382110c6b10d5e24d2103d2b31051067e2948a3682df148c4ff416d8cf61b0432c41618d32196c96a409d88ee49cc0904013808a004c04e89768027004c04e84cd1615030634c8332813b02741b68012813b030404e816d0cda004c25c800f0cb61a1c3ff8207075249044c193971165030604e816d0026003c89489870cda1a1c3ff84b90cb649fc1cb88b32482260a04ec01309c21a04422801302da133426f809d033e003c0b0816f09720ea4060924682df19b434c84b9001e2bb44de8bbd0c020ea41738333248228d42928c48813b004c2708681108a003c00984b902de133433686870ffa05b434c865b225222dc2a0809d0fc6148c2a88c4a813b19b432d927f013a0e5c3209241206a2d720cfc013099a2cc20b6c16d033e19b4007865b0d0e0de43fe420792fa13244c0419f8026067c26693c2833f05bc00984e1099a05b425c8681033e2114306885c833f003c336869916c217f493f8397248227f42f38b5c82df4ddc009416d8026184c1b641618cda1a1c3fd874705be0bcc0af9300813b1a1c3fe86990cb615fc93f87f1072e0272009c045002625dc0078161002605b40b7819f0d16201c3b28ab1058e15c44f9419f801e1a2c3fe865b17c2276a0b7c16d002617fc34c800f1f6605bc2968b0882df003c0b786630c124a5c582868b10061dd43fe873b14a22ac458182c704b21d1413b820311ae17545858b13160e0f0c03784090876102a0b7c68b0ffa1f0c528870512162c420b6c01302da003c34587fd0cb62f844f9416d8bfe004c0b6800f044221ec353884682db004c007861316221a2c3fe84f7161105860098b048257075456c409d88da3b6a034d0c7125606da009c01300d2003c33686850ffa196c04e8161040e05b41bc800f0cda1a143fe816f10061cb432d8be113d627e4163806f0256235c502416f8ea61a64524836913b21804695833914b2149427d8a5c82db081c52a8ab5165a18044bd806f13ee19b434288050dfe1a64598814102da05bc0cf8fb2840f058433686850ffa1a0418e865b040e09341bccbe11295093633686850ffa196c5f0868109e61bf44fe42078c12198c33686850ff61d1c3fe865b0a7248741bc41618d020c740b082c914c90586340831d0d0213d459886fd12f5027600980690c121a0418e800f013a21743178fed223e04e473e92b902c24d5416d820701f208ee7f4842f1c2105867f686090c5e058414382890f762344708802f0a6610bc2148fe8813b004c0078681063a3cdc1648013001e01a411d8681063a3cdc4588699049a02749f993970eed093634c85d50bfe1dda11dc681063a3cdc4588fef02c208ec164809c84774fcc278409d8d020c7437c88751671004e03486090cc6) (ReplayFast.packedGroup 6 0x41120b3cd0302ce16e438e81651a1516e60b387d519e5162e8e8885081b33ce41f88d34810b433406c8084893f396c69d81591d550f5e3b881d503a62f4a127c49f07ad07360e68135120e093a2b0d19325061af2172c2e521051236327848c88ab3e6422a8fa08a73034c01583db0536025c4a0892712121e8c36f89448a671eac42d83df11be3bfc46f8de11c8914c62a186168a5f19fc41c93a3074a016468a43ed87da4792282c4770cca4d6c42544fb844a42ac2ce44d9966e07644c344cd84624d3c06d44bf8cbe2d52116c65d0459129e52e82051579127e0e686fa87470abc840814e873f0e7c1d1448d8ca6195c83a4459a426062a203c39d080e205a156c46f0559107625e841c88470ec412d43a3878619bc97a8e270f2215043e983a30d791076237866f0c850f3e32e90c08747183c22c42e185c20e6a1ccd2cb00890dee3748379806245d2011c68106da0b54011816c86db163c1aec21101110a7e908821082db003c0b685310c060154101839882db003c4f9866d0c060a7c02a820303ee05b419cd35f066505b63328055040643e41cc8a0502da05ba14fc9fb06f227f202ac055016a4d7405a8055053e02dc3ac8b610cd60ccc34e835f1649062e1d0848c80ab01541af829e80ab0a7c05b80451f52015419c935f031605ba19cc603016e196c40a83331f660e5c31b866b0972490458f8b5d06f6222202ac6031106205419983a100a90a7e044801284bb196c12e86350c663bca13bc69d0c95098e2968531129d027629a809c83432554347417d81e61baa053c349014d05de2a0856082e706540be400d8746003205fc0190ff502261aa800f0342022430592af0e7e0d644d792108113108c05a800f0342022430c80bf02ee0b9c4949129232205ca05fc089016a003c0d0842305ce188413191290c32187c129841d02ee109c05f417785ce21a430f83470d0205dc1e74089884602d400781a105ce0224494912923220a7a05fc277281e2bd462f8c6d111a3da2044c0b5001e0684211853706b20b9c04483470d0202fc2ab83ce82e7003c19c835c817f003c24f8173017d0d7626c836c817f3ea40229129017e0d7224fd0790d79108e1aa800f03421a0495f8359068e245c2a983cf863623920d0c355125e06821b6c8bb14c506861aa81a086730ce4319866d0eb906860d0835314a629443368a5b12b2133427d41a1a6fa06841e7804483c712e40f1836c879f196c3438afb0ffa2f844f5433986660e6434e8205156506861aa81a106a602d451d8ac116222c94303833883430d540d043cd88e6185a0d0c68106a602240d082c10c320d6418d89d4834302d41a98ac126ba280c0228b11164a096416f83cd16c214140d08b6a879b02d41a98b2516220b7c0228b7b0b0210741298b5516c2196c25f874a875712e425341a18a7211dc1d5883d03420e52011c31b00450e660fb86c106650bae17591b68643025404c8516827f0d1c84b40b98692127a05ad3a3027e0f3405a834906420ea48e680b886430c84340814306420f3c0078681063e16e205ac3cd0baa4e6c05a867d079a0eb41cb8321027e0f3c0079359273e194c32a8423073212e42978c37247514be30493a706ca0d9c070923b0a1303ec20d43998c12198c94b83988847198c38f8537279e20221e6c321137a1a041e7831f0642003c21143998d160e643a14321827e1824190862684430564754413f879a04fc11085d51379067e3358669124104fe3ac83cd079e003c34085d50442067c27a84770a6a48cc09f92410986062409a4221816a0f3c1e685d50c12198c34083670316492411083af06be0e4c1a5831f26da14240138093026a053c2c545098cfa4f641e8c3670e6248ea0cfc65b0d16067c340852f0d8a3ecc18f8cb284430c7c11041898a6a06241e844878cb6121c3fe86850c664e4a243c78d090d0f3605a8533079a14222d0c69d0d322eea299c00f0eb221b429943cd83160f32299c8a9066513561db8332827f24949199241070e04fa231c1111159108e27a8fee879f0d5405a4395907a02a2110c5a1072a08821aecb0315622c3c585869d139d02fe336868706661ff43a98529157e1f3c59140b98a7a02fc1ae93f6816b02d400983470172004c104800f274602d400983470846265c9cb80450d320f3a211c6090cc630aa15bc699119102d600980b50846140a05ac0b5056e220c9d1938d001e2ae43038532884716d48fc939a856f108c00984630972135415b8b0688c7108c02285ff016a178c00781b08847003c00980b51106108c33686850ffa1e3440187d3008a4e8c304939b0c4e0e5c30792f516c61fcc52d44238972135425f8b41056f18242da86270412118c344429fa6fa0cca05ac5d5016906c6423804481b303ec14f40b5905e004c34080b50a0606c416a90c7056e0c6c65c40b581b220bc009800f14be295c23480b514ba108c52d482f81b221049cb93a3001e20bc334935f0a65210632d80d9272e003c34587fd26be21b43f1453390da0cca06cc5d50a72004c06c83450889036606c88952746036429986811a4e0c6c486453381b214e4009800f0cc618240d18a4913b2027c8e08e1081b34e8c06c437b96ba05d44fe40d98026003c340831b06f6233406c8e1086f714e4009868106360dec46885330442168411990ed044a)) (q (ReplayFast.packedGroup 6 0x3e7422385f08233001c29880cd000a4aa4087811909f2399c1808f02817b001c0368f211cca3e6405e80f91f22017408a8ebd037a3e7422480e3092e04bc36a883105723e3a097c06d006d04560038115224903fe00380cb018a09a4139826d1eb23e3c0f98059110a097a05dc0070caa194432b80cb198209a413680ba81db10b47cd40bb825e3e3a01bcd550a62153c12e8e0101f223fa003c0bb1f3e03fc6aa80371c023c840b48f9d0ace03e47c880070a623e8c07686db0f1203d40bcc6bb1f4900de79080ff1aaa00dc05d8f9f000e14c47ce85670ff205a436b87190dce3c0c02f8f97085e076a084c4f71ccd03fe7ce80f71c02030c07f82291f3103fe07b8e011e4202ec7cf80071f3a05ec7cb842f1f360e1c76f829109f23c0c0cc81bb047e05e407f8109224a3af211fc70b0f120dfa0bdc0f700be380205dcf9d089a380405d80c388763e5a05dc17b1e4203ec7c8844d1c023e7405d8f99000e038c066804d082610bc7cd838705220ecc781849d0376399c061823f1f4905ee22680071e4202f67008d551f3a02f407e84a10e0e1c5c161843b1f2e05ec12ac6e7085e3c0c0edc2551f3505ee7ce80e3197e15742b2905d09f210bc21e8f9b0a223c0c0cc81bb03b644ac0bd444d800e14c407b80f91aaa3e44250844d01da3e8a226cf9d000e02ec07c8f910da21d9c7d186bb1f4a143c22644a19e4212ec6aa438d81f2114a05dc0070a623e747328f971f4602ec70080f701f2355447f8f9123e21b6421687d71f36501c2d3800f0bd902ee0038e651f2e017e21d8f9c800f3e747d080070ac63c82003cfa100be3e6400380bb1c0108fe21d823e817702ec7ce842f08763e6c11fcf97070e222a05ec06d0a62032405e40bb9f4a02ec7c880fb1aaa3c842988f9d01921ca43c180bd8daa128205dc08b00c63e74225853101c60a9c07a87810f7a21dc0e28494800f017c7cc8fa1000e3e847cd80911e4203e47c880631f3a14c405d817d1f1d02ee07c80f71f3a032c05e80bb0506483a05dcd55197202ec7ac40bd8db61e2405e40079f3a112c29880e3000e11aa05ec5311f3a112c071846a800f3c8407b8d5500c63e74225853101c61e0400380f91f22033466082a71f4a10947ea86b70c29017e7d0805f047e3e6c1c680bd1c0203e425f40bd9f42017c11f8f9b071a02f46aa80fb097f12fc7c840bd817a14c40718f210c3a399c0b1819d231a153a25fc2a7097d18767ce844b0a62038c8de806d0a62032430e854e847f3e7422585f10f061b5411f8f9101f210bc700461da0960e4211fc5311f3a1874700842d1f2e08fc1148d54847f08fc399461d858614c407b8d551e423e8c47f80ed10760e448c78e668be314c47ce842f1c0203e464d8f9080bf3e747d0844b00be380407b80f91f2217c46aa805d1e423e74225853101c61e04003c00110ee18741c8400180ba1e0c3c086d5000e000403945f18a62326c7ce405f9f3a3e8422580e3019a022c2f88ebd00be071437687b3087610bc7cb8f9b20ca13e42a484ab0c6b47ec7cf45f18be23c8230ececf1e0517c60458f9d1f4217c4003861d0c4710bc7cd461d80ba35548269407082215dc0a98fa30d2a02dc49945f18a623e7407180cd0da210ec2178f971f3647ec8268f9f081e355401b87628a633e7406683dd0a623e7c1f983e71f2e460c7cc45319f3a03342988fa307ea47ec7cb45a3833a43448f545319f3a3e641f48fa289ef06540cc8f03021a1b0a25fc88b1f49125e6aa8f210192125a25dc39102c6449c73344a18a9e125e1c881632096399a24acf031d9e3af220fcf211aaa0e440b187271ccd0a8e20f8f7f00650806100841e82fb0a8c0be448d81d645e223cc3b7220511ce4fc8623167d115e2d183fe87b31fac5a6423b84763fb20cdc03914ed030e0cd8103011a018c22b82a701861c242f881788757130425d898486f7197425f4309859243a2171c4730a610b8604791ae84d709ac17083f107d234ea170cf43080634da15fca670e2a2b1a06fd0a90b0619dc9958df501be0afc1e991f2853f0064463428d841a082c019427d82020a32135c4f71a8109760758078848b06dc0da810d281508ae4158b36801b003c011867f001900ee02c805327150036309858f2252003401d858f008a1a6411585290a46503c4d884a6845709741d58fb28077163c10880890d020c7c7be400d8d0200341a48347063e163c1088f7d1e6e20ac1b981d9281e20148c785e6801b04c409980230cca163c340822b092e0b8413e831f001a0b8c98192ef18fa0112006c6810b1e008c115849704fa0c7c332813302620b8424e853d0c3a0b8c8ef8d43042a00347be8fb91f8a3fbc6bd826b0546091401d83d91e890036099904501060314006427d826219941bd422b8046163c340827d045602243098210845714f425084790266199418f848d04564f444c5427d826204cc0118665092a1864171875b0d9a00cc86f858f092a008c30c8681053e0c7c09981310cca0e6c171892b0b1e08547be827d06124b9c1dd85e706e50a7e14f808885c32204170437b81124ab41bd40238046004a319cc671742087455046178eae105a1fed2ab0c4d036606c83e307fa34da2f1c2590e8a1ce49d9414982920f4a2dec5d90afa16f2149c08f052516e69a781f482a705340a9801b0192) (q (ReplayFast.packedGroup 6 0x3e7c03b8fa108ba14449548f970022399c01b80dd1d7a040424286ef0ed20c9c02f40dd80ee3e84288845d0132001c089819306b646e203bcf9d1f3e00dc2af80dd1e4206fc07981dd0e361e2403b872881bb035c70080bb032a21fa06bc0111cce030e0258f20817b0044733804b833a012a05dcf9f0022399c6aa8039006e03747ce408b870e20d4832407787ce06e47cc404b9f3a030c7ce8623009606e403b8f9f1f3a3c842b3810f1aaa103c826404b80ee3e740088e67007e10bc7cd838727523e747cc84491f3e00dc0038fa10abe29dc0258d5480ef3e740618077000e104c04340779f3a03a40088e67006e355421d8f9700ee153c36886db085e1c0c3c48f9b01163e64224846b0aba02ec7d081471dbe3c0c27c82271e4102ee3948f208117103482640779f3a022c6aa405fa0ca3e6202bc1010966152c147404f87021dac2424049885e0ecc0298e00807b00447338037039e072c75e8f211e06065c181401180be3e5c00880570aba00dc0038049021a3c0c02781211aaa00f403b86d70e3246a479086e71c01013e02f8f97009e3e7c1fc8fa28093017c7cb804f1f3e001c02483dd07f602f2024c01101ae3c0c05d8d55009204d205dcf2100be3e5c0278f9f0022015c2ae803701761b5c38c86e722a6380206bc0d7009e15dc02b40d780be013c00880571cda491c09c40bb807a1fe202fcf9d00be02ec06b804f024210649f240d780221efa05dc4831f32013c7cf83e70892015c2ae803702be2d04271869707521e7c7d1876901760f2202fcf9d00be3804217810a80bf001c00891a8809f017c7ce804f1f2e12740278f970022001c8fc93e5025e380202fc0570022139409c404f82120046660805700223804003804f01ad004602b81950aba017c7cb80111aaa3c847ce8115021f039401b854f021e1b5c7d08719115d045629d8579122e399427f40119e423e7402b805f1f2e051400381151f3e06542ae80370aee05447cc83e7089200443f48ebc802306f418184ad00221c4a0a8c40f231505160738f2080ef355401b80770a9e23fc48690e51c01015e7ce816500ae05447cf40118ed21bd41e280110289059601b8984821f00dc2a786d70e32095203ccd5500031ca40df80f3006e1e0c3c280010daa1c642a78079077e078470082c51eb243947c8400b800e002c3878fa481db355401b86d501d90426003843b2352380202bc05704ae13c2076c54f00f2380447f91a5121902f69f58d5480af00dc7ce810f1f3e02f402b89a701da3e6408483851f3a043c7cf80bd0abe46247d041099f3a02f40768f9902123e5a02bc00707e610047cb8d5500ae0202076c10f1f3e3e741f380bd02be2d0206ec44b0abe29da05ecfa3021e3e7c7ce803701da0ea40b2840f208602f40a889cb13a202dc006816c817b3e8c7cf80370836151405e80dd1f42412c2558ebc82cb3e8c0878f9f006e3e640af9043001e27120afc4a9095a3e848938ebc81db3e747cb9241082a419407641518ace3c82087c10f006e2602087c10f1f39048600390ba821f12747cb810f1f32001c21b843b085a10e4700804f23523c840ca81a91e0604848228d54824306ec0798037197e4e1c36886d70e061c640ee85631f42449c75e84b1069e077a087c49d1f2e10b4085d2e51f35042682680ec81ff270c4dd40e3801e2e0a05ec9c101770ca44e24037806e3c82045c4031f4500de00380371aaa022c75e81572176399a045c0371aaa022c733816501433e7c047d0b91f2e3e7421d90cd1c01022e01b8d55000e1fa2036cf9b008310b47ce4037806e01b40b18e670722042c21f814c806f01b41c8830700da058c73381510721001e06280c9000e1944790808b1c0203dc6aa8037032a01040b1841f1cce013c0e640418116380407b8d5501f23e440208fa11e423e74298808f1f1e02841418cb91afa0972047c05d011e05f2050c007019607f419a825e806f022c01b8e0081173e7421d8f9701163e74066842f25523e6a045c4f90116028478180bb1c02066479040bb8082001c27c80a102423c0c04581951e42065c733810f122502860458195066e001a045cf21006e38047ce80411f42112c00380e30ac606fc3a88ebd08763e5c04585490f5e1ecc37b871b23d60774733839102be04547cf408b80823e8406684b3095618d47cc4037800e1d447ce80411f423c842b180f701c63af41c883030e2e1b5401b404180823e5c7ce843b071a3802020c0071e4204647ce80e3017a355407d80f7009a3e44700808b00823e7c7328f9900c6112407f8109022a399c0d7803f0176028436e87bd054e05e208ac4131255042679080bd1aaa013407b8e0100823e7c07f84131cca001c32a86510a623e8c2e78a270d76143a07fc195033206747818e67093a4182020c0bd1aaa03dc7008f211f3a032402081090c45010605e8d5501ee38047ce80ff025e010207fcf9d022a3c8400381190ace02f46aa80f71c0203ec7c88f6f01fe04be21783871f3504660de87511d79010607b8e01000e194432b80c51982010401f8f591cce043c39241159e42001c32a8651019233040af82af1d7902f679080070ca23e74064806d092e045475e81bd017a3e7c2b38693006e1b5c36d87190f123cac0ca812f1f36042470080f9023223fc0f9805512d104260ce8108825f) (ReplayFast.packedGroup 6 0xd5418f40ed824e2d32074c8a517120fbc255900e81bf108473540dd8aee05ac2ba40db92ea255a06bd1fd26b1030e287883e800f001c53d40c1857e32ea05ec373130d02ee15f8f7c815b0c3406d40a18f6e18ea047ce350b5e38aa046c3f519f5022e72e8244810f0114007927e810b075c853407f843a0002027c97b009e25e203bc97f11ae261c4c0895912fa179423784bd0e42011202cd3210a8219d403b8e03130e01644bf8a15106616a44c140598cc2250c4c0898512fe0eac02c909e80f319d4424839e80ef25fc4cb85211066260a039c66b130101b6204852910662612031c00f0d0e1ff43ee80450afe17f4009896b00c617e412c835f12f1018e022800f24fe1a1c3fe896b0d3210c4978405f801e1a0418f805f27463df44c381a706e5017e46b81a704210166027897910ca25fc4168997059201641a18983212e23840c2853724be48b413881b5005a0ba414282a2809f2614432897f132e1a743f187fd009e372402f90e880b31a6c4c283ab00b1013e7c9804e80bf0764432897f059212e44cb869d10261a943c9873d1302016497a8983072e14dc1d08987121e25ac0228959058e258c3a2405990261ea43cd8543203610b482c404f931a013c81180b712ed013e7d9898c80971d6433c869d06f62b943489089132e0c4c25c804b009e01645a982ad16bd01664cb869d00b2017c5978b31246a0cb202fc69d03b2204c4bf86ff130101664cb869d008a43a45978b3111ea0cb459987910a6e1f1c91b882b1235013e34e8b73166e1364874404b8eb2236433c931b132e1a741bd804b061227dc4bd8b35166e049426982d280972cbc4cb83088093194c2cd84a4808f4dcc042404191d624141b88059230100f63268c4e8073003c06040118cee4e8c00880de806f003c14c4011a11218249d188390b060eb420689510b9d002e46986c6800f2abc34c8aa705ce21344f4400582ee230c61e40019e4200dc0038005037e3e7405e80f30ac6380401e8f9723f206540ee871700223e7405e8e01007a3e5c00391f900a602b41a4800b00023e6c1c28049076a14f42224011801602f47008f990022431c27f401180023e6c1c186d50eda3e7407980111cce00dc4488047244a3552005cf9d00023e6c020804b1f320f7405e8e01000a3e742b181bf0022399c003840d081e3e7c6aa800b0071012e1ee80bd1c0200147ce81bf00023e6c01b8007070600f47cb804b1f3e12a4448876f0e32002c8c3404b87ba02f470080051f3a158c07981bf006e001c20980ed0e2e002c0ee4047800a12a4050403980721fe48798f2a800b00047cd8005088e3e72020c42d1f2d002e0ca91f8800b00147cf80111cce00dc7ce85670016066c6aa400b800a3e7c7ce80071f4202f470080930e1e3e94005856700823e640008f9b07063e8c92b876d0f060dfa020c00701261c3c7d281d100023e6c230804101c20a841598f9101ea1e1c21687b11f2e18441c2840f233d002e7cf83dd07e60f9c7cb918b1f3100167d08005008e002c05e804b09fd01060008007113207443c58896801700dc0088e671f42013c6aa803901d601cc36886d5008200147cc80bd1c02014c02f8ebd037a0744005405f9f42010405e8e0100a6024c0238b41000a3e640008f9b089e0e0c01b80111cce013c6aa803901d601cc3688769078e19bc36a8063097202440038cc1197e330c0e7800b03760464781811324a61c3c1878fa521c216c401981e50d7e0414083912f08e9002e04980011f36113c0318091000e1ef4150800b01c23e442328fa505c24a1c7c7404f8082011c00380868097431c700404780820f740008f9b000a3e641c1844f0022399c01b800708263e746aa8fa301e600e4039829b0da21da41e3870f0a1d01067cb803d800201b2002c0011f3639940208f96800300447338f210002012c70040019e4200147cb80371f3a03cc000845b08ba3e647d0805f07be06fc2b181dd032a21fc03c400180023e7479080470022399c027803d1f324194826914f09f2104478183011aa900f60008047002200f46aa887f1cba01dc2b781ed0a224eea03bc03d1aaa397443f80010022051c0f68537084d00f67ce804f00023c840088e67007a15740a386f11e0500f601b8f9d000a3e5c9c386d70e32112403180011e4203cc04c80111cce001c01e80e1054201dc63d8f0280ef02340dd8197091900067908f9d01e600147cb80371f4206fc2b1805f03ba065443f8d5507ee000202fc037000a3e5c38b86d5270e35540478046809f00147cb83dd07be41347cc40058022399c00280c31c0100161c380111cce00dc0038053015606540278d550072017c1ee8f9d01de01cc36990c3000a0ee4241812d0202040c24a4005800e4784985800526d2014c00380ab08ba060c220405f80a6001c05591e1070e0ecc43d86e2809f014c003807f008f004406b8e010176011c027805f1f2e103c045405f80ee035c70080bb008e001c055404f81ae380405d8047000e02ac06e8fa11f3e3e6425484550022399c02f8f03020600dc0ca804f1f2e3e742af85b709f23e8c111850f0b9a270205dc0dd01763e8206ec0dd003e4ea206ed2bd1f2e035c7008007015601de0ca8f210022399c7cf805f1e06040c0dd827b1f39017e06b8e01000e01dc7d0805f032a47a476b405f9f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc81640578d1e25f2029c57d0c0614b40fd87c700a60d4c4bc40538d3a4832026c4670089010e143923a806b4f5401a40418d4602ba01ac05d11da182405080db006a018402092b70c12028401a80db00ba4e3c0d280750cc6110403080dd00ae010c1cb804d11da014c0488071011e0fc45418c1f181a090c06f408f9a0a12cc67740718b5e0f0c0478e4d19ea0574038409196820fc467f8cf50b5e03d203ac05d0142036c304803500c24e3c02081a500ba028406d8609006a018402684410122010402b804316820fc403a80ff138216bc6ad407580ba028406d8609006a0184026866301ba0244020805700862d041f8938f00ea16bc2d5891501c902460218091078601d602e80a101b6182401a806100824e3c9ac807504fd024602e80a101b6182401a8061271e4d6423980758a7648dc1074071812226ac4d289a1135a16042d585230bfe0f342fa84a92049015e02183bd0c1200d403080db08820e5c050804d00ba23b4331855d0082014c09b807100ea03742028057114a03ac04880e9202503ae1e183eb13a6271c078842101d312cc772405780ae2d0206ed06f029a491433c884e80af101407f89c120263d3477283c1037e015a03ad06f08823a3c73e868d239e0374202807481bb0bec0a6407181b60174050804d0c1200d4030804100a604dc8378043077a11044768573211214ec33c814d02ce01c474780759b8a03fa038c47304fe0f0c4c040438c1200d403080db08820284026805d11da010c020872d00a640147a48d911d1604dc0b1906f012203fc0389089201a19e40a680e880e3036c22080430142182402e803500c20134020872d200a3d240298e8b1b22058c07f8091026e0ecc7f08cdd072e198c34691cf05ba0bdc654938104fe442447c8581084210744d940418c12198c13c91610cee139c1d291cf05f20102021c609006a018405080db00ba198c14d804304f2458433b84e7074a0e24020906f05f20e6a021c8ed0aee028402e86090e5a014c02180db026e01c49c7829b006a4d64030868d00ea4cfc3178597221e083c62782d70e7501d6476859480e3013406d844100ba3f6c7988d7302c613cc048405381b6017447683cb27d1010e02680a10c120174396803501b6110409b8e8519fa395c73a838920de010c0a680708087198c33c82f70cb100d606d80a100ba193483b869120de42f403a80db014241dc331865500ba19348e780530b0a4f942c182250b36161c340804d11da18242ae8043006a000c06e80eb1a0a33bc25980f50b5e03ca07acc5b08423132079c1a519e903ae304858f07e2218c1248243034a398206eccfd1cae01c6717815d0122100c74340358aba1824476804d0142161c2c180db0b360174112864d0b0a41dc9f286630caa473c01a805300ea010c83786810b1e01c406e80eb1a6e03be0ab8d1881d7058c11040dd8aba163c30488ed00ba013405086810b0e160c06d859b20ee08942c293e520de198c32a864d239e00d40298075008601c406e816302b20fc43bb8e9f0492218a06ec0750aba163c30488ed00ba013405086810b0e160c06d859b20ee08942c293e520de198c32a864d239e00d4029804300e203742d785ab01ca055c0d28d3081cb34948108d0e81bb028483b858311da245c13f407181fe024403880dd0786274c21089c681bb33a469b8d191a9206740de8f6f04d209bc61d8d6680e3039403883f101ba03ac6fe819d054a090c0d28f5a81d7092408b81950eea07240c640dd9b963adc0ce824910761b5476e8717115d02464d28421135901c607280dd01d601c474f80911d5103ae78d8f470123092447940718122114425981c51e320924293807105421b4436c86f50fae09f42f482ed25ee08dc79140dd9bee03746f740e5904e03ac0728df701bb12cc6e34043880a03fc4528dc5008603ac0728df88087010c7aa8e251dda3e340ce81bd10aa06947d8404390c2037425981011c3a3d247c4819d03ba1c5c379804281bb37447588ebb033a21540d28ec280eb028402e864d0d22036c83b86630caa473c029803520de16149f28583044a166c2c384410d02013447686090b1e15746f890bd00ea3a3c8098f4d200a387c2028ee510c203ba03acdf101e603d403a819501ba0fc47a08e85033a386207ac243049206947ae407581ea0fc403a87d90bdd03d67a082a51db103ce6f88d391b3233fc6c48ceb1a3606fc0ab80ef8966168a06ec13908e6000c4318cfe81b7028402e86090b3a41dc10f88390e5a169402688ed0c5e245c12d91a5027211cc2d640ab948e108451c40a191da017406e40619c66167a026c05d11da1824382859f27361614026914d07650176476923b0aee01748a590b927350176476833b122e18242bb84eb01de48ec05581a307ba189c15a805d00c2028409c87b719f1028647683dd2476182431382b501de245c19d857709d602ac0d1805d014223b41ee923b0c12189c15a80ef122e0cec2bb84eb0156068c02e87e50486235c158800080c335ec79b8e1101b6058c09c8e7c80bb02d4007806122963fb46bd8fb91e6e38447f880f30e52017422581bf0f061e0436a82930a9e00042f3830b1be902ae16b80ab016a003c8d2823b0882285a055c1390f6e39e473e829b0f76006c01780ab085202842178e7681df23b42bb84eb0636) (ReplayFast.packedGroup 6 0x441048039802200e40d38b748073004445e803900c6297c2ec808716e5023e9d383d080c700e49e28b790bba297a01cc039278a004445e8063010f048c30f83d080c701142c080390cea2dcc031899716a607ec1d087c90f2642245af84b925e9018e01c86750b4e2cd400886130d1e0b245a280870a6a2d7c1e18062810f01145b4938508423d3201ccb790cb619a401c89970d0e1ff402280798d3201de2ff87e2809717fc95a40398022184c5008b790cb6297c40887fd17c20112008c04500722de403b8b7500f22c8c02580870cba00445b9404b8096235c5b9404b957e297c01c8b790cee1a441898b35058e163c26485e5168a458c025408780ee2dd452f803916f22c3c0438b5322c62d7c0088b45009e2dcca07821100de17940a08d4f02a63aea043c0791646256c587804500ee2dd455f803916f21a645af846f0ce600445b9857f0fce1d549b8407980ee2dd403c8b7310720e5c01c8b790c12160c03088bd2746458425c8677157e011430086990cc247f445a90a90916124c236899725462d4a03cc2e700ee2dd40228abf1402027c2c7803916f2458425c8a5f0e6e084403c8b4522c62d4c02781c1091d01e61ce85e51bfe23347c240778b4e011455f8a5f011e2d142ef80770c1201e45918259010e0e9c1fe8b5f07863ef40ff826480f3182452f8b450bbe0b9c048407794be023c5a285df008a2dcca07807700f1023e52f8045011e2dcca0780770bb201e696580791645023e01c8b790342021e4cb8b530cbe297c304803916f219d404382e7011e2d142ef8091968a2afc500809f0b4e2d7c27d83c31c3a1b24466825a811f2afc500809f00722de4347804f16a604e40e08003034648ea043c03916f2372425c81230c1e19d452f8609008a16042d38abf0c021a643308b2304b217dc3ef87e10f1e1f445af866f010e2d143478b5308de4bd43f7839705ba4e6c2c59342810f19bc2ef915a80ef2afc52f8d61118a1f0459a874705e20d545874039957e01143008699001e00e40438b750cd20ce201ccabf0c0e021c5ba8077007214740438b750cd22afc0078687100e1d94a0a8b352712297a01cc08716ea19a401c804480ef01dc5b9408791ae2dcc01180b711ae2dcc55f8a5f281e0d5459a835f058e2c8c3d3804480f30b9c9af4077a81e43e203ad219000101ce17f840480db3a4c1fb8e8280bf19e4347405d863e0c4202ccf491e7e0f946a0404d96e201345b3405389d2013c272805300b20174341864516f22d9c28f81d90fc62cf43cc902906aa2c5a02ec05300b213a427286830c8a12e45bc928f16cd01662748b7080a713a45b884e909ca013c029833d16f23eac25c869b26f604a2029c35309d213947d586450fc620343cc87a109d2013c272835516e201640298b7880b313a45b34053a052444c5078175170d013e036898700ba26346e4805300b2261402f89770a5225ec301865d008a013c34c857f09d220344be822d06121d041ce875f0c261a0c3d6896b134625e2036c06d00e6235c4c4898d0cd200d44c28529056e0112039c06d131a235c4c485dd12b101b646b8989006a013c0d0897d00da177c4ac406d806a013c30481230c1e011446b89890b0226144c082e3130646ec3958541034225f41e184691b9212e429482ba80c7093c1648f48809f011434c89850bfe018c4c388d7024626243078581009e260c1718980809f20b409186090cc2013c036897b0b6a01c630f89dc809f04fc453804e80db265c432830880c701142ff8661132e25fc432869911ea014c4c1897b009e18f4184405980a6016202ec68100ae017202cc0631312180c4bd8dcf0c320162031c06312fa4c74031897d0c0619744c6806d20721ffc1d088b312fe260c2728a1880c7205c3e3880300da1984031896b077601c4022406da5fe2632031c81700e61f243bf839d00c6260c022860311ea10844bf81e909ce23bc4a540638cea4f64330832b0aa2018c25b806d0972060c238817e80e714a4296898512fe056c02e40538b1e256402d89890bb2014a038c675105a182c98d88d327b225f44c4839d0bae018c4c188fd0c1e18ac99081d10e61018e0318859130201e44bf406d806a26c40228983130e017403688f512fd01b633e8d0c80c7252c131852510b2260a02fc55d008a261433e865d0d3217f41af805f0c1e0d54036897b009e21344a580630c2625aa031c8cf12b1017e4c289790afe17f432e835512f6013c02f85290e9d017e4c2852904b225ac309865d0d3217f4184405d931a017402f898880bb263402e80450afe17f40078669205a080c043806300aa0e84309897e80bb263402bc3550045014e1a989870c06017402b8203017a0d14029897f00e225f41ce94190c16056c281851d11a6261404d898908d2110c474881680e3014c2f9897e80a7014c03b405780e2261c02b807312fd015e4c3860312fa0e742cc87c10f9a256402b835512ee01d403bc1a7131101d62e2898080e7120c0298077131101c602e89870c0601c44bf83a100a616644c487c912861e4c4c2832d130101c602e89790d3a25644c3860306aa458c4bb898905be19c410e924d079e1f043a387cd05ea16f4258898080af017433a8057017a0174038815b130901c64c3839d12f21a74301852920a101764c38603131a022410180450afe)) (q (ReplayFast.packedGroup 6 0x4e8c03e88d91b9216949cf90b9034a48ec16180a910ca1de43ce81d900cd02a63528765013a29645979327009d027656b93a112dd01f688a87e30ffa056c5ad4049802a00d427684cf0092003c93d4049806a182400a838911ae158402484ed00fa032c04e86290d76314c09b409d99920f6203ed2690c5d0126867862e806f3ea42574015a476030c30483a7002a4fc41d485d510a24d0a00ac609074e4e9c2128049006a005401b853508ee146439584f5025500de00a80a90c1200d431386190c1e012490a803709ea115c07d93ea806f2d0443683b7006e04fc5c140158c1200d406186270c320e9c024853d00fa23440558133026206ac27a9041013a04841db80df140e4d6400a859c8157182405780ab035d02be8d280f923c21692055c035009218249d383a7084a0534054856d00fa064c205814711424b9a054c1250c120e9c06193a7084a060c055853508ee3b0428c80a901b20d2c19883af26ce02ba055c609006a4e9c313861900920e9c21283d3029a068c0c48b830306183c09f8609074e4e9c21280350346062488f80ab09e60e4c1b18cc88313003c11d4183812a024c95981af10f9037e06f853882bf457c45085a4829b049418f80498186049430480350cc61a3c46991bb04ae137c84483a702be14f402493590b4a194c2c383af093a4f3409182a30c3e48ec1a6889504ae433c2ad90f7009e03bc52b821b007103be0a6840504d6100c1f480ef19f9012629e88d10186198c02483af2672212a024c53d0c1216742c380491d4218ba0afc0c32112182434791bb024a057c8be849909361694317931326e647f4867814f0305057e09293c70695030e33d81250cfa004c32693fb006a18241d3859f07fa0624061413f9682308c2c0815e818719ec33a8b830cfa0c5c37c80c300021ad4048c091027d062632693fb0cf618241d383fd0b3e01842ce8675024a19f40098b8325663b0406c803303de0c5c5178797018503660c480d8830b26bc3134183835a013a0bfc66308c503d610180f50ffa056a0bec6af0b3e4e8c2c381a482f7450c11840f1986e206202dc5530f15015e00583dd00b6015c09a84a701e104d613c810f05fa4f12078c0f10586016c0058b6d157a175c302924d0f961cbc52e825100de013a078c05700b6002c2c780f10bae2ccc55e8211094e29741638f7081e304bc5b6405780ae095a02dc0f100b6095c00583dd0b1e0c5409a82fd021d04d630583dd0cea137c1ee862f1a1a225421140f180b6002c1ee8257062a0bf4078810f8cea32ac30c850081e32d7401c80f116d9021e6a1934f04cd016e48f805784120c4c1a9800b094e021c02d8603073a015a043c7c10e8e013c5ae8b0d0b262c8202bced31f763192005c05700fe031c005860b16e22dac02284a70cea4c6c3478b5d16a2021c031409b83a232aa043d2130659002e02b807f018e2dc404388d9222e234c0058b6b16ba013c5868a5d021e2db2043c6750d1e4c6c3138619008a2dac5ae8b6d16a200e42dd85d914b901fe0928b43002322e403f80350022193433a8cf727f631442e98c6118d24d5c94a8397115630d2008c8b900fe2dc401a868f132e2ccc0089397009e2d449bf81d9013501fe01a81350c12021c90c93c517062a8418b807f1741049609281798c124e9c2da868880af05e402b817b282a147409292d312520d540898b97095d05ee0bc8057024a05ec90a811306aa0d4c5cb8929095d015e02b8b6a82f7015c01a8b6a82f305d40bbc17716d624a446b803516da4644334800f12c105de590800f0d3a180c2c781f10d0e0ccc3fe888f02de1f0c309800d042505d61af801282d748b409c41678aae15641684091970618cc048854302cd05a610e8b1682cf2e6c03f8a98827f3fc42d78fde826f0c7c09c8137027d027e504809f158d059641e813882bf304461182e3182d056e05b815a81eb1f0c07a415b82261a2a0acd3d500c5055e01a806282a71834475407180e2013a0a8c00f00c614a49bb8605036102ae41b80ab14563f94520414d8f4a127a0a3cd33009d0516031804f059207544fb413f8f6e394a09bc33d0ae104d62c187f081bf037c42b829b033e0cca097c6190c5902f605e8e6f12720814038412da81e02f40ea8822825739b4261927d094504a62ec827e824f04e48668244824b0b5491d41218fd642ac1ff41199a4249b208bc01b003e10940c84115806a0842089c1e326ed043e2ec85d08217101402741098212042a086c10d021e3c7c1238f28821f08f411c8f2e821b3c5478982411e39042e4a4896d03ae25c2084c6a7025627b2083c7a508060fd418e8cfa820b3a9c69a81591ca9040616786210c5103fe1ce87ac81eb0114007890a81e74e0c21240d98e3e0d2a038ca59024a276202cc07100b21de44cb8a55009e076402286990bfe43a202cc4e90c12235c27d86e514ae01c407985a50b3a194c2c380590c261fb471f40599162036402c40f389d2235c304839709f61b9452b8071097246ec09180f30d76259c395874d12bd03ce35d872b0f7203cc2a183ec81e729d4234837c807b00f42ce40718b6a21bc038812281e3175c20340eb8a5a062a074c607104903969ea933281bf081c4cb40dd8d5e06ca06dc6990a9902be331880881430d24126409b8cbe43a2048cc47174900862c0802080c7) (q (ReplayFast.packedGroup 6 0x4bbc8e386bd02260d9c307809d259a0b0c365802116710276398807e804301140108176811f094c3f1408186ce01d41a482f3008601041af860b06ca01ac04080a1019a151c4a382c300c6196c4cb815b0ffa201c3b28929011e044c05b86cb098a2cba047c7e306de17fc5f6408180ea0d24179835f0c160d9403590d300fe04746908379212e16e424082150dd2029a03fc60b06920d444a340758cb601044cb815b0ffa0b9c008849100a325340a8825280830104030815b0ffa01d41b2836700d64f6401a853b069202841dd82f3023a038402880a5064901d603a80b7006a4f540899129111e196c3f184870742318a03ac0b7006a4f5432d87c30dfa223c3f1869b0c7230c46ec800a8083015408a806102b61ff49ea865b0082217c1af88db00ed0106305806100d64f641b387310c5618640ad87fd016e4f5432d835f0d7624a42bb84b9008201da035c0750cea19f4030867b1706020402e805927aa174c03f91150cce2c5c5bf8b71008a504c035808f068a484416a860f052e299a047c421158e036c1a98b2a80d701142108b7f16ce148458b805d0c1601aa03ac6750cfa018433d8b830102017402c93d50ba601fc88a866713922c5c5b38b7f16e2504c022842100ea01ae56380db1656013c03584c10f2206043be80e9141101d65c1860b062e02ac03a4081806a016203fc67500fe2d6a02cc05900ff19f4030c043002501762be858118e9016602c86750cfa2d6c030805d01222dfa02ec67514ce19ec5c1805d16cd018633a8b6714ce19ec5c1803716fe01762be85d909b9016633a8142808f084405d4043841200dc104835c80770bac2154039809e03bc52b4033806e017432680330202183491d815f00724c2c2c181a52112055c10d809c806700d40d0805d0c9a422430680390b4a104c1cb803309724c2c2c181a502ae0824080821b00b203c402780a91522076444f82ee807348ec16b805d0b061614106859b007200ec8cd403980ba010c43d859b041200d49928038808701742cd803324760a1c4688101261618342c181a502ae1a04104803501be0894023825b14ae2d0402783d700fe150c793403380ba1834329804301b218bc16b8101024a025401981870309010e02e86530d62010c19085150a26048c91d845f03921cc202ec60d0b3e15a4306859f00c24c2c01a826900ba020404780c30cf242240bf80b309de0f7491d93bf01a2025401380cf05364ae40a78405015d034633182cb1181030e10493c4811f020402e80350a7e2342040c60d22fa4a9c24c908904123b1202ec049041247349e280350c1a167c3318679264a1eec165923b05121964088811b035d00ee4f1812280671614985860d051a00cc01d85a4807f036410480350cb6004c0ad87fd0ffe00fc02e8a111f521fd202ec69d101500fe01a800f0d3e044c06b40058122183404780c3020200d400c802b018a034c14d83db007e020427a87eb000a240a01fc0c30056034c1ed930b004e00640bd803504120244080803f254e193432a80d301a2033c0628e0500b900fe14d80990126009c04b80950752190449e84f11f5e40347118fbf1e2240647a990111d2a039c01f82a903d6070c08182608187040465540918412040465580c30121049636792050a35024610480d9062e004c080930b006a4e8c77c8b830466194c3268585000245b442881c90d9e0242057c0031a0e39242e08e5e808718340218ef9006a1ac4329817d22f60b5c0928367274602ba092d3a7254a0612080c60d11c5035e06b804481e3016453940ed8436018a06fc035034214fa06cc60d11a618341af8101261608bc057c209278a02ba04ec035013a018a06bd35f0bfe3eca061c6f9015f0c5c00980ae80ef01dc02240af80022e0c055c16914cd01f605b80848093184c00a403d8d3646ca01cc609007900de00888d701b205e4009803714ce372452d803500b200e201bd3c500260c5c5c181690001004600a8609006a00dc9928dc9015e0d9c024923b01f6013c01b807d23fa00d46e480d911b200e400881d900ce027602c8a5a802300d400a803711b24c9406c8609007201f406b857b23fa189c3078681008a2cc452a82e300ce004438f814480fb00d400a8037264a198c46b867d0c12191c2c58dc9015e105c1d683970b9600d400a8997006e23646e4867d06be4e7c027866303ea11b47d484b9013a10cc951878d10a6203c57c4037818600da024c36501c2251c1aa9354806f0d9c06f80ab0c124e9c1b28037199218ba01bc60901be03c400a804921521cd406f835f01e2012433e80350a5e158400a84cf132e166c1ff80ed168219ac01b40498c12189c01a80df015619f49d3835f002a133c4cb85a526b202d41cb8fd50ec24d5c02485d3254601f2078c609274e0d9405584b501c102ae06c8019018a4ac404080aa81bf0d54304862711ae18249d3923b0a1246c206cc609125a235c0d240c3806a005427840af91ae182401492b1034a169420980ab86aa03c204ec35f24760b0c04e40a9806a2d4c02c8a84813b00d400a939911b202ac5a989970b4202a435287650e7a027413a80af2742013a057c81b17c502ae00a803516a618c43509115169e2ae402288d91b92048c02c879d10ca183c16393a10ebe1f741af85f704b22c72054c015006a2d4c4cb86090406) (ReplayFast.packedGroup 6 0x3c2e94097801e1d82047c00f0f6901e600787b680eb003c94a4061801e3eaa02ac00f26c9014600788ca8093003c5f44043801e2cf2020c00f165500fe0078b16807b003c5ad4025801e2b1a011c00f14cd007e547800f801e018c00f80410046184c030815b0ffe196c9ea800b225222ca011c01f00c219f4011836727b2015410892ad0599008e031800f801e007e0208049007d003e02080230226010c007801f0c2601d2011c023004a1574173806102b61ff400f865b225214a4047402580c2056c3ff867d0082196c012800b007a005489440258082141402a40238022018200fc02301ea007c0ad87ff0cb60094005401f80a201541a4801e80a30db4011815b0ffe025c2c7865b2252014434e822d1166056400540518046056c3ff80970b1e44a432d8051116601e2028c1750b1e01441168b22812f1ff40ad80228107020487b82fd11b20f7433a85610066020c44a881f093a03bc027408380660f7400d917b0c5e1ab430582110e1a433485c8069011a042405e408187ba19d42b0803300361b1c9e2835306b20dd41bb82090c5e0844356810d0e1a01a486690b912560e54096818f110e02344f5407d8c3e4232036c67504f2043c6558619057a0bf404b80ab0912118404e405b81ae502a00fc60b015d006e6e484eb00ee02cc00d825b00da006c0598dc900fa154c2aa84eb09ce016c8c99189233a00c400f838f24be095c33a820f274a025c03b810b0e1a013c1408107020901b600d80b300fa3724275807704b601b4015918880db0acc03e85550aa6038407c801b01663724275807709ce016c12d9193231200c4017801f24be02040d7806d041e4e9200dc07d0aa615546e484eb053e358c6e484eb218e02cc03e855300ee139c02d93d526e6032c04680831256006c00f8081085606bc49c85ac819737242758800811b032c04683f507be38747c482731f9d0236071808d07d2385c1398f848197032c06683e31f923e0c1398e14819b3f447c582731c41032e70d8fcd04e63e1a05ec0bd1e863d441f18f3a817b02f479f83e91e7102f61fa83df1e9101b6108813900da39bc03880bd0bca3e2c6a783f71f0901f603e867504ae313c1bb80ca80fb4c846e484eb00ee01f4059825b112a032e2f585748167372427584e7016501f633a909504ae0bdc03e406580ca2cc2059c033076102367c082731c2502069ea81c91ce20394286818c80b7372402d84eb26e613ac04684df0582460c0a9805b09d6023426f82c10101023627384eb00ee00cc211405b80b60b5c6e4805b27aa19d427584e7011a14ec9ec86ad0d620da4159867501c214ac1b180cd0166021c14e40b380ee431c8fc825a811b02342a98574811b13ac03b84e7011a0064015829f07a60ecc12d408d85664f84070405b811a0a5406f80b30aea155402d40b39b9202cc04680fc81674f542758083003e023400d84e70902032c33a80b306a60d7c62740e39f960fa47e3408d81c63722036c06d067e0234680406d80da341a071c4eb00ee431c27386750066182c1d888d30ac2096a06fc6ad105101e69ea800a807701e401d40dd80f20baa043c079010d036e03c828a81af01e42e340ad80f202b2068c0790b15033603c8148818f01e417240c180f20e8a05dc079099902de03c86b2816b01e430a40b380f216fa057c079212d02ae03c85b2815301e406e40a780f218f2050c0790ef5027603c82aa812f01e47b2408980f207e203ec07923a1015e03c90e0804301e432c401380c62824595940116cd003600e801f0b19002e00680970015003602b800b80262dc4010804916d6002c5b8800d0bb619a434387fd0f86205a006c01316e20084006801316e200840248b6a801b00345b6406f867601da009c04f001601bc5b884e100262dac04480b700aa05bc10181f70c7d004e01a801280df004c05089ff1666074c5ae809d09ce2d4441087950e0201bc03e409da5f22d7426580a1166627fc0e98013161a050404e84e708fe00d48b08b6b16da175c775409d96a205cc968882080fb2d440b984d702e1004e04e80a11666018c4ff8b710142004c00584db00f90296002801481130284044816d1739028604e804316e1027602b809780662daa037c06f14b902261768012810b16bc071407980f2131a040c37907a501e604080930032025c0148f33186e0ddc00c80970052024c7998c370cc64ab404480788103199402080850cc2013c35486630d56199408e821100f20afc0408c772292049c12287b719390206657866106361aa4355866502c6020464e81c7029605aa042c6610cc6021408e82be810b047433086a90cc61994108864905a2178446e871109e232f2040c6630cca058c0ae8c970232329203cc6630cc20844060407780ee00cc0634077818e00d42b58b4d00ee196c436807908f2056a03ccb4d001e21b4583866d09a901de5a68079168e196c436809102b601dc3fe4079969a008c0ad87fd0b1e196c4368a450ad61f8a020c045008201e4030815b0ffa265c0b04079804201e401fc061007e004203cc06102b61ff40108041132e196c03c80210082021403184d101010216021800f00822d4c5978113010901e603c8a428103010c007806300eb280c0428b36804301840408075016a082c1a4815b0ffa1f7405b804300d60d7c08088d70172)))) (q (q (ReplayFast.packedGroup 6 0x31410b805111b2207405f40158032009c09e829b00e6013a004c6270c5e0004001800900220b0c3078015008a003c05e80410bc6009200ac01b0002000c33e862f0586002400880150a8e00c42ac83651992189c00e84b902ce15044cb801f09de030401d803580c6013c202832f14aa2ce42ec8b3680630004001867d0012004400d801705fa00c200bc2110d22033405e8016806318bc000800306ca19f42a3801506ce332400482c30002000c00d801104220d5489480ed06f6265c46a802da0762952015c2110d22243401140158002000c33e8009002218bc2a3801f003200ac1ed83b9103e006483440098c5e189c00080030012025404c80150d76145a00ac6b10a6e0bcc019800480130b5c003c67d0a8e14aa000c0010c160024313862f0c3e0d8c39840018036000402c8675002a499c0478007005a014c27a402d8036000402c86b910e5001e00f8007005a048403b402d8002193c00d8059000e007431386ad094619d4173805523b6011400a9267003e032c328854510e6002c49f824a803b007c30f803c800f0074000801b00b2193c35684a30a161adc000c01f06be000432b806d00360b9c01b821106a600b49e280070346037a016c6c904220c5434880470196003c05e85d9016637ea00ec01b05ce0d7c1b0862f06a6447401b93c5000f084405e80348003007c068800706a600dc108835f003e08cc9e280bd062e3dcc7be80850001001e014836106be007c00d8235006e007435e8353238e0d8c016862f19920c541088691121a499c0478006805b006c01b821106be007c1b082350bf6189418a86911bb600b200ec03706be0d84014836306a61aec316935519920072016d267000d0076018802d003a007c0688155103e451c7ca83b90d1e038a01ec41b08ae01da004c0d906820bca001c03d0cea1a4418a8003007a19d4019801f1b9200243478077222e137c3488081009e0dd401f80490a7a01a440f40498066372433a868f003e137c348804f007e0ddc03b8393009243344959373041214cc04689d6809300cc6e486750d1e007c26f881f007f01dc1ea936d01dd002601e804906b2002201dc6750066007c06b88f724be185a004c03d0cea095c03e80030076372400d8357010e21a40058033003e156c16880e10d7a0dd4061862f04221ab401f90cd2172016c04583930096002427e89390dc1012e2d68071025239ba01fc0fd007e23340588323082d00fe35685c321024b240544003807a19d4019801f0a8e00fc026806b00961a3c03380030e3e14dc037807505a20d1c36382110116277431680fd0d76028c1008c5280eb4f1401e406f803204ec9e64003807a012c33a868f00d600cc0b2806f003200ac049829b25720ee47478003086a3a0a037c07508a6019c01e86750a8e01ba03ac067007a01ac02686750a8e2444435806f0bd5019e01e86750a8e033c06489dd2789012e01e8dc9007a19d402685470096019c435862d00df0b449354067807a019c03586bb0e5501b6044823280970c64025406b8cea03740794067803613ba032c0a10a290136061803c809700f4024c67500364c8a01fc03d0cea08641048c4e807b00f40488036807b007c065800f24ce180c02480bd007a008c01f80410d3a1d22024c00f0c06007c065857d0036018c01180410a52176413b403d8036265c3098054803f04bc33d861900360b0c159801f007a00cc8b082790d1e4b6425c81a711a6476c8948211008a1a64024881d189e03ec17e804b00e20514033404b86f6265c81d899700ca2cba024c6990d5a44a41bd899705660b0c88e81b7023e40ec597822b166211bc22c8b36807b014400f8cab0c32006c0d3803d06aa0b640b386890b924cdc1b5403d9956234c159801b007a417440e403d803e069c00d88d7011e186465582b30586026c2ab8cc9042202f488e804904320114007803d008a0e5c20b92e5063e3112024c01b014e0d7c01ac317013e37ea00fc2c3013632ac03b801f11ae00d40b385570e6201b4047800f017a006c022839d007b3b4c3e587650afe1a643d6836f0a52012201ac8d700ee006c005869b11a617ec305806d008a02f403a800f0afe03fa00fc6190c4e034c062860b0d1204d4028401ba7aa002c00d80450842012c035801f0d7a15042c493d9006a003c0268e47007901362aa801b006a0a6c182862d05a2035200fc01b27aa002c022804b0842027401a800f0c1e186435d87f701961f7c3c7804d0bb2245c03c80eb003d01362108035001e1fdc3ef87c50156248a025d3d50016006c01a800f0096183c30c80cb008a10843fb87df0f8a205c037404b803600d4007860327aa002c291869b24ce012c45b854110261ea4026404b8036189c0258035001e4f5400585230d3601dc072867b0b22032a072c01b006a4f542c4800b008a108430580d5842202f418f8f748097006c313860b0d5e012c9ec8689018a035430d404b8c4e182c01a804b00ee1ae445b404b803619ec06593d500160114007857f102e1f043ed804b06a602ba071c317028d010e81d8042818f11ec06340df8e1a008a007c00f16fd004e007801280bb003c02e4047801e011a04fc00f013d0136007804c80a7003c02940cd801e2de2003c00f000d032e0078b82817b003c15f40b3801e1f92057c00f23e902ae0079412813b) (ReplayFast.packedGroup 4 0x11403085fd0d36204c3d4801280130024007801f0196001c005801b017a033428f8399001b176401140098002000c33e801f11b24224348805f219e030403b8561112a005a003c001001200340034017903e12740418038801b000c019801101720292003c0010006002433e801f018e14d423b8547000e184c0c8811701b63b1a003c001000619f400480070a8e006c35d872b084a3f5405a82f7002d001e3168001000619f400492b30c4e182430586af000e032429a84770a8e0d9400f8cc901f202b401582f701a2008440f800d11460e2c1da80a10a0e06da004c001000619f42a3801b132e00242fd860906f6006400380c9004a025c00e82c305a2010a00ec62d0012182400f802501960174000809700060064003860b0d5e1ab42fd801b004e501c4f1802f08fa0644278801d01ee0912013c00f0036265c0138397017a1eb2013c4f1082a0f8403b40258002000c0048019000e0324304867d0c16086435786ad0036151c00f90890d22084417e82f7004a1af431284ef01a2009c40f805726d20ee448880a301f9009e064807b0116080403240258002000c33e869105ee0bfc84484b90012006c46c8019000e032430489970a8e0d9400f85410d76034431682c31992207c05b803480331824305800100060d9400f80290032)) (q (ReplayFast.packedGroup 3 0x3c21090a2801b0114002800f0012001c005801b0c1618a430780630a3e108443c400580a20004001801106ce0d9430493ad001201fc00240098002000c0048609006600449d382d700290026161800100060d940048013001a236410882db01f60004001867d003623641bd8997000e002c34d8365003e018c89480bb20ba086c016400d8026006c0048997003e032c022800f017a003496540138002000c30582d7274e004c00ac0510a55004e000800305ae182c9d3852b00120004001867d0d22210c39180148013002400080030cfa006c1aa8613000e007c009805f00ee158444a814504d5004e005800f24ce) (q (ReplayFast.packedGroup 2 0x140198a6100160004001867d000a1a4400482fd0e19002e00080030cfa001446c80330012006c317917b0d5a002c0068773021a2982006d0cd00d21a3c122400b8002000c33e800505fa1a42003c0070016006c031851f000e002c00484211d5e21e2002c0070016006c031851f001a00040578005008a) (ReplayFast.packedGroup 0 0x8a001401980090002079c1084001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31843 : (runProg 6 (evenMask 217) (s31843,get4 s31843 0) p31843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h95 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31843 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7813 u116 116),(R u1 Z4 1)⟩,⟨Z859,(R (R Z4945 u26 26) u90 90),Z859,Z859⟩,⟨Z1836,(R Z5674 u107 107),Z1836,Z1836⟩,⟨(R u62 Z2781 62),(R Z6961 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4154 u84 84) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1107,(R Z5132 u84 84),Z1107,Z1107⟩,⟨(R Z2131 u107 107),Z6029,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,(R Z7147 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5308 u117 117),Z1375,Z1375⟩,⟨Z2318,(R Z6743 u104 104),Z2318,Z2318⟩,⟨Z3439,(R Z7303 u80 80),Z3439,Z3439⟩⟩,⟨⟨Z631,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z631,Z631⟩,⟨(R u1 Z1669 1),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2518 57),Z6857,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z7539,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z4993 u107 107),Z938,Z938⟩,⟨(R u38 Z1879 38),Z5700,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z7029 u104 104) u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z268,(R (R Z4256 u26 26) u90 90),Z268,Z268⟩,⟨Z1129,(R Z5170 u84 84),Z1129,Z1129⟩,⟨Z2183,Z6138,Z2183,Z2183⟩,⟨(R u62 Z3188 62),(R Z7189 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z444,(R Z4604 u107 107),Z444,Z444⟩,⟨Z1447,(R (R Z5332 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u62 Z2354 62),Z6761,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,(R (R Z7413 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z667,(R Z4839 u76 76),Z667,Z667⟩,⟨(R u38 Z1729 38),Z5486,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2610 u116 116),(R Z6879 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3733,(R Z7594 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4026 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,Z5040,Z977,Z977⟩,⟨(R u38 Z1949 38),(R Z5775 u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2947 57),Z7061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4295 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5202 u26 26) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2246,(R Z6410 u28 28),Z2246,Z2246⟩,⟨Z3318,(R Z7222 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z503,Z4704,Z503,Z503⟩,⟨(R u126 Z1535 126),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R (R Z6791 u80 80) u116 116),Z2401,Z2401⟩,⟨Z3546,(R Z7468 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4871 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,Z5564,Z1771,Z1771⟩,⟨Z2655,(R Z6899 u116 116),Z2655,Z2655⟩,⟨Z3775,(R Z7691 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z5821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7082,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4356 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R Z5254 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2262,Z6714,Z2262,Z2262⟩,⟨Z3375,(R Z7278 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z555,(R (R Z4761 u76 76) u84 84),Z555,Z555⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2461,(R Z6816 u116 116),Z2461,Z2461⟩,⟨Z3616,Z7497,Z3616,Z3616⟩⟩,⟨⟨Z783,(R (R Z4912 u84 84) u107 107),Z783,Z783⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨Z2680,(R Z6927 u104 104),Z2680,Z2680⟩,⟨Z3806,(R (R Z7752 u28 28) u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7824 u104 104),(R u1 Z12 1)⟩,⟨Z887,(R (R Z4950 u26 26) u90 90),Z887,Z887⟩,⟨Z1842,Z5680,Z1842,Z1842⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6985,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z194,(R Z4168 u84 84),Z194,Z194⟩,⟨Z1114,(R Z5151 u84 84),Z1114,Z1114⟩,⟨Z2159,Z6046,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),Z7154,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5317 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2326,Z6748,Z2326,Z2326⟩,⟨Z3446,(R (R Z7357 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z644,(R (R (R Z4794 u26 26) u76 76) u90 90),Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5445 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7550 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3980 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z4998 u117 117),Z943,Z943⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5756 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7038 u80 80),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4264 u26 26) u90 90),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5178 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z6195 u28 28),Z2194,Z2194⟩,⟨(R u126 Z3205 126),(R Z7195 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z458,Z4624,Z458,Z458⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6766,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3505,(R (R Z7421 u80 80) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4843 u76 76),Z683,Z683⟩,⟨Z1752,Z5511,Z1752,Z1752⟩,⟨Z2618,(R Z6886 u80 80),Z2618,Z2618⟩,⟨Z3739,(R Z7613 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4036 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R (R Z5057 u26 26) u84 84) u90 90),Z986,Z986⟩,⟨(R u7 Z1984 7),(R Z5789 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z7066 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4306 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),Z5210,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2250,(R Z6542 u28 28),Z2250,Z2250⟩,⟨Z3326,(R (R Z7252 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z4734 u76 76),Z519,Z519⟩,⟨(R u126 Z1546 126),(R (R Z5358 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,Z6799,Z2423,Z2423⟩,⟨Z3574,(R (R Z7472 u80 80) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4879 u76 76) u117 117),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1790,(R Z5577 u117 117),Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z6909,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,(R Z7707 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5096 u84 84),Z1076,Z1076⟩,⟨(R u38 Z2041 38),(R Z5833 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3020 57),Z7100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4396,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5271,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,Z6724,Z2282,Z2282⟩,⟨Z3386,(R (R Z7285 u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z564,(R (R Z4766 u76 76) u84 84),Z564,Z564⟩,⟨(R u95 Z1600 95),(R (R Z5390 u26 26) u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2475 u64 64),(R Z6829 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3642,Z7506,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z4919 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z5636,Z1824,Z1824⟩,⟨(R Z2688 u56 56),(R Z6935 u80 80),(R Z2688 u56 56),(R Z2688 u56 56)⟩,⟨Z3824,(R (R Z7757 u28 28) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R Z7838 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4972,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,Z5685,Z1853,Z1853⟩,⟨(R Z2848 u56 56),(R (R Z6999 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5157 u84 84) u107 107),Z1119,Z1119⟩,⟨Z2163,Z6078,Z2163,Z2163⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7163 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4562,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5321 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2336,Z6752,Z2336,Z2336⟩,⟨Z3458,(R Z7393 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z650,(R Z4814 u76 76),Z650,Z650⟩,⟨(R u65 Z1701 65),(R Z5450 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z6867 u116 116),Z2576,Z2576⟩,⟨Z3712,(R Z7578 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3998 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z5016,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1929 38),Z5762,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2935 57),(R Z7048 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4276 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5193 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R Z6310 u28 28) u80 80),Z2204,Z2204⟩,⟨(R u126 Z3209 126),(R (R Z7200 u80 80) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z473,(R Z4660 u117 117),Z473,Z473⟩,⟨Z1479,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1479,Z1479⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6780 u80 80),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3517,(R (R Z7446 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4859 u76 76) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1759 u102 102),Z5525,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2625,Z6890,Z2625,Z2625⟩,⟨Z3756,(R Z7630 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4058 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1992 7),(R Z5794 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7071 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4322,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R Z5226 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,(R Z6554 u28 28),Z2254,Z2254⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4742 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u95 Z1582 95),(R (R Z5374 u26 26) u90 90),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u127 Z2430 127),Z6806,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4887 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1803,Z5590,Z1803,Z1803⟩,⟨(R Z2664 u116 116),(R Z6915 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3787,(R (R Z7725 u104 104) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z162,(R Z4130 u84 84),Z162,Z162⟩,⟨Z1086,(R (R Z5111 u84 84) u117 117),Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4416,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5280 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6732,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3413,(R Z7294 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z572 u28 28),(R Z4777 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5395 u26 26) u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6837 u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3649,(R Z7520 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),Z4930,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5664,Z1828,Z1828⟩,⟨Z2729,(R Z6940 u80 80),Z2729,Z2729⟩,⟨Z3835,(R (R Z7766 u28 28) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7849 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4986,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5693,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7016,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4226,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5163 u84 84) u107 107),Z1125,Z1125⟩,⟨Z2173,Z6107,Z2173,Z2173⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7175,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2346 u125 125),Z6757,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,(R Z7404 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z654,(R Z4830 u76 76),Z654,Z654⟩,⟨(R u38 Z1713 38),(R Z5476 u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2586,Z6871,Z2586,Z2586⟩,⟨Z3718,(R Z7590 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4014 u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z5034,Z971,Z971⟩,⟨(R u38 Z1936 38),Z5769,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2942 57),Z7055,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4284 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5198 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2242,(R Z6325 u80 80),Z2242,Z2242⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7209,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4676,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1487 95),(R (R Z5347 u26 26) u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2386 126),(R Z6787 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,(R Z7461 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z705,(R Z4866 u76 76),Z705,Z705⟩,⟨(R Z1763 u102 102),Z5546,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2634,Z6895,Z2634,Z2634⟩,⟨Z3760,(R (R Z7650 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5802 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7076 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1228 120),Z5240,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2258,(R Z6610 u104 104),Z2258,Z2258⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩,⟨⟨Z548,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z548,Z548⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2443 127),Z6811,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3595,(R Z7491 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z777,(R (R (R Z4905 u26 26) u84 84) u90 90),Z777,Z777⟩,⟨(R Z1816 u107 107),(R Z5594 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2670,(R Z6922 u28 28),Z2670,Z2670⟩,⟨Z3800,(R (R Z7746 u28 28) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z166,(R Z4140 u84 84),Z166,Z166⟩,⟨(R Z1101 u30 30),(R Z5121 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5990 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z7132 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4446,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5294 u117 117),Z1369,Z1369⟩,⟨Z2295,(R Z6738 u28 28),Z2295,Z2295⟩,⟨Z3427,(R Z7299 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z621,(R (R (R Z4785 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨Z1643,(R (R Z5401 u26 26) u90 90),Z1643,Z1643⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6844 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3670,(R Z7527 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4940 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5668 u117 117),Z1832,Z1832⟩,⟨Z2744,(R (R Z6944 u80 80) u116 116),Z2744,Z2744⟩,⟨Z3854,(R Z7801 u116 116),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7815 u116 116),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4946 u26 26) u90 90),Z864,Z864⟩,⟨Z1837,(R Z5675 u107 107),Z1837,Z1837⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6964,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4156 u84 84) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,(R Z5133 u84 84),Z1108,Z1108⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3079,(R Z7150 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z392 1),Z4488,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z5313 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2319,Z6744,Z2319,Z2319⟩,⟨Z3441,(R Z7322 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z632,(R (R (R Z4791 u26 26) u76 76) u90 90),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5410 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6858 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,(R Z7541 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3974 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z4994,Z940,Z940⟩,⟨Z1897,(R Z5703 u117 117),Z1897,Z1897⟩,⟨(R u127 Z2868 127),(R Z7032 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z284,(R (R Z4258 u26 26) u90 90),Z284,Z284⟩,⟨(R u7 Z1132 7),(R Z5172 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,(R Z6150 u104 104),Z2185,Z2185⟩,⟨(R u62 Z3191 62),(R Z7191 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z447,(R (R Z4608 u107 107) u117 117),Z447,Z447⟩,⟨Z1464,(R (R Z5333 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6762 u116 116),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3500,(R Z7416 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4840 u76 76) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1740,Z5489,Z1740,Z1740⟩,⟨Z2611,(R Z6881 u116 116),Z2611,Z2611⟩,⟨Z3735,(R (R Z7595 u28 28) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z5043 u117 117),Z980,Z980⟩,⟨(R u38 Z1950 38),(R Z5779 u117 117),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2948 57),Z7062,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4296 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5203 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2247,(R Z6411 u28 28),Z2247,Z2247⟩,⟨Z3319,(R Z7225 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4714 u117 117),Z514,Z514⟩,⟨(R u126 Z1536 126),(R (R Z5355 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2402,Z6793,Z2402,Z2402⟩,⟨Z3547,(R (R Z7469 u80 80) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z5566,Z1773,Z1773⟩,⟨Z2657,Z6900,Z2657,Z2657⟩,⟨Z3776,(R Z7693 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2022 71),(R Z5824 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7089,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4384,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2264,Z6715,Z2264,Z2264⟩,⟨Z3382,Z7279,Z3382,Z3382⟩⟩,⟨⟨Z557,(R (R Z4762 u76 76) u84 84),Z557,Z557⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2463,Z6817,Z2463,Z2463⟩,⟨Z3618,Z7498,Z3618,Z3618⟩⟩,⟨⟨Z784,(R Z4914 u84 84),Z784,Z784⟩,⟨Z1821,(R Z5613 u117 117),Z1821,Z1821⟩,⟨Z2681,Z6928,Z2681,Z2681⟩,⟨Z3818,(R Z7753 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R (R Z7825 u104 104) u116 116),(R u1 Z13 1)⟩,⟨Z897,Z4954,Z897,Z897⟩,⟨Z1843,Z5681,Z1843,Z1843⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6990 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5152 u84 84),Z1115,Z1115⟩,⟨Z2160,(R Z6062 u28 28),Z2160,Z2160⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7156 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4554 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1384 95),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2330,(R Z6749 u80 80),Z2330,Z2330⟩,⟨Z3449,(R Z7375 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z646,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z646,Z646⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6864 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R (R Z7559 u104 104) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨(R Z1923 u117 117),(R (R Z5757 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7040,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4266 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6245,Z2196,Z2196⟩,⟨(R u126 Z3206 126),(R (R Z7197 u80 80) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4636 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1472 u30 30),(R (R Z5338 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2364 62),(R Z6769 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3506,(R Z7427 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z684,(R Z4844 u76 76),Z684,Z684⟩,⟨Z1753,Z5522,Z1753,Z1753⟩,⟨Z2619,Z6887,Z2619,Z2619⟩,⟨Z3741,(R Z7616 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4050 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5067 u84 84),Z989,Z989⟩,⟨(R u7 Z1986 7),(R Z5790 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z7068 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4308 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z5212,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2251,(R Z6546 u28 28),Z2251,Z2251⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z531,(R (R (R Z4735 u26 26) u76 76) u90 90),Z531,Z531⟩,⟨(R Z1547 u90 90),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2426 u63 63),(R Z6801 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3575,(R Z7475 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z4883 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z5582 u117 117),Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z6910,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R Z7710 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5103 u84 84),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z5838,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z7101,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4400,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u90 90),(R Z5273 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2285,Z6725,Z2285,Z2285⟩,⟨Z3388,(R Z7288 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1606,(R (R Z5391 u26 26) u90 90),Z1606,Z1606⟩,⟨(R Z2477 u64 64),Z6832,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,(R Z7510 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4921 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R Z2689 u56 56),(R (R Z6936 u28 28) u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3825,(R (R Z7759 u28 28) u104 104),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R Z7840 u116 116),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z4979,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,Z5688,Z1859,Z1859⟩,⟨(R (R Z2849 u56 56) u63 63),Z7009,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R Z5158 u84 84) u107 107),Z1121,Z1121⟩,⟨Z2164,(R Z6082 u104 104),Z2164,Z2164⟩,⟨(R Z3120 u128 128),(R (R Z7165 u104 104) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4564,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5322 u26 26) u90 90),Z1427,Z1427⟩,⟨(R Z2342 u125 125),Z6753,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,(R Z7398 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z651,(R (R Z4817 u76 76) u107 107),Z651,Z651⟩,⟨(R u65 Z1703 65),Z5466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6868,Z2581,Z2581⟩,⟨Z3713,Z7581,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5017 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1930 38),(R Z5764 u117 117),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z2938 57),Z7049,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5194 u26 26) u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2207,(R (R Z6311 u28 28) u80 80),Z2207,Z2207⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7201 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z484,Z4665,Z484,Z484⟩,⟨Z1481,(R (R Z5344 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u126 Z2377 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z701 u80 80),(R Z4860 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1760 u102 102),Z5526,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2629,(R Z6891 u28 28),Z2629,Z2629⟩,⟨Z3757,Z7636,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4060 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5796 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5230,Z1222,Z1222⟩,⟨Z2255,(R Z6558 u28 28),Z2255,Z2255⟩,⟨Z3352,(R Z7267 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4746 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5375 u26 26) u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 Z2435 127),Z6807,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3591,(R (R Z7484 u80 80) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z770,(R (R Z4894 u76 76) u117 117),Z770,Z770⟩,⟨(R Z1813 u107 107),Z5591,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z6918,Z2665,Z2665⟩,⟨Z3789,(R Z7742 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,(R Z4132 u84 84),Z163,Z163⟩,⟨Z1088,(R (R Z5118 u84 84) u107 107),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5853 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z7113 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4422,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5288 u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6733 u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3415,(R Z7295 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4779 u76 76),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5397 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6841 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3651,(R Z7524 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4937 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5665,Z1829,Z1829⟩,⟨Z2735,(R (R Z6941 u80 80) u104 104),Z2735,Z2735⟩,⟨Z3837,(R (R Z7768 u28 28) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z4987 u117 117),Z924,Z924⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5694 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 Z2857 120),(R Z7017 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1126,(R Z5165 u84 84),Z1126,Z1126⟩,⟨Z2175,(R Z6111 u80 80),Z2175,Z2175⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7181,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4594 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6758,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3475,(R Z7408 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z657,(R Z4832 u76 76),Z657,Z657⟩,⟨(R u38 Z1723 38),(R Z5479 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2596,(R Z6874 u104 104),Z2596,Z2596⟩,⟨Z3719,(R Z7591 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5036,Z973,Z973⟩,⟨(R u38 Z1937 38),(R Z5770 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2943 57),Z7056,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4286 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,(R Z6362 u28 28),Z2243,Z2243⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7213 u116 116),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4680 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1490,Z1490⟩,⟨(R u126 Z2390 126),(R (R Z6788 u80 80) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,(R (R Z7463 u80 80) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4868 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u102 102),(R Z5547 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2635,(R Z6896 u104 104),Z2635,Z2635⟩,⟨Z3762,(R Z7668 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,⟨Z1044,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7077 u80 80) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4344,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5243 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,(R Z6622 u116 116),Z2259,Z2259⟩,⟨Z3359,(R Z7273 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z550,(R (R Z4755 u76 76) u84 84),Z550,Z550⟩,⟨(R u95 Z1590 95),(R (R Z5380 u26 26) u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2449 u107 107),Z6812,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3596,Z7494,Z3596,Z3596⟩⟩,⟨⟨Z779,(R Z4906 u84 84),Z779,Z779⟩,⟨(R Z1817 u107 107),Z5596,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2674,Z6924,Z2674,Z2674⟩,⟨Z3801,(R Z7748 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z180,(R Z4142 u84 84),Z180,Z180⟩,⟨(R Z1102 u30 30),(R Z5125 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7133 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4450,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R Z5299 u117 117),Z1370,Z1370⟩,⟨Z2304,Z6740,Z2304,Z2304⟩,⟨Z3428,(R Z7300 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z623,(R (R (R Z4786 u26 26) u76 76) u90 90),Z623,Z623⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5403 u26 26) u90 90),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2507,(R (R Z6846 u28 28) u116 116),Z2507,Z2507⟩,⟨Z3674,(R Z7528 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4942 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨Z2772,(R Z6949 u28 28),Z2772,Z2772⟩,⟨Z3858,(R Z7806 u116 116),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7821 u116 116),(R u1 Z6 1)⟩,⟨Z877,(R (R Z4947 u26 26) u90 90),Z877,Z877⟩,⟨Z1838,(R (R Z5676 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u62 Z2790 62),(R Z6972 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4162 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5148 u84 84) u107 107),Z1112,Z1112⟩,⟨Z2151,Z6031,Z2151,Z2151⟩,⟨(R Z3092 u64 64),Z7152,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4494,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 Z1378 95),(R (R Z5314 u26 26) u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2320,Z6745,Z2320,Z2320⟩,⟨Z3443,(R Z7333 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z635,(R (R (R Z4792 u26 26) u76 76) u90 90),Z635,Z635⟩,⟨(R u65 Z1689 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6859,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3692,(R Z7544 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3976 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z4995,Z941,Z941⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5754 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 Z2908 120),(R Z7034 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z287,(R (R Z4260 u26 26) u90 90),Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5173 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7192 u28 28) u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z453,(R Z4614 u107 107),Z453,Z453⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5334 u26 26) u90 90),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u62 Z2358 62),Z6763,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,(R (R Z7418 u80 80) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z676 u30 30),(R Z4841 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1741,Z5492,Z1741,Z1741⟩,⟨(R Z2612 u116 116),Z6884,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3737,(R Z7596 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z5049,Z982,Z982⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z7063 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1187,Z1187⟩,⟨Z2248,(R Z6454 u28 28),Z2248,Z2248⟩,⟨Z3321,Z7231,Z3321,Z3321⟩⟩,⟨⟨Z515,(R Z4716 u117 117),Z515,Z515⟩,⟨(R u126 Z1541 126),(R (R Z5356 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6795,Z2406,Z2406⟩,⟨Z3550,(R Z7470 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4874 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5572,Z1787,Z1787⟩,⟨Z2658,Z6901,Z2658,Z2658⟩,⟨Z3778,(R (R Z7695 u28 28) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2023 71),(R Z5828 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7093 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4388 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5268 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R Z6716 u80 80),Z2279,Z2279⟩,⟨Z3384,(R Z7281 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z559,(R (R Z4763 u76 76) u84 84),Z559,Z559⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2469,(R Z6819 u28 28),Z2469,Z2469⟩,⟨Z3619,(R Z7499 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨Z1822,(R Z5619 u107 107),Z1822,Z1822⟩,⟨Z2682,(R Z6932 u80 80),Z2682,Z2682⟩,⟨Z3821,(R (R Z7754 u28 28) u104 104),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7828 u116 116),(R u1 Z14 1)⟩,⟨Z909,Z4956,Z909,Z909⟩,⟨Z1846,Z5682,Z1846,Z1846⟩,⟨(R u126 Z2816 126),(R Z6994 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z5153 u84 84) u117 117),Z1116,Z1116⟩,⟨Z2161,(R Z6063 u28 28),Z2161,Z2161⟩,⟨Z3107,(R Z7158 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),(R Z4556 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1385 95),(R (R Z5319 u26 26) u90 90),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2332,Z6750,Z2332,Z2332⟩,⟨Z3452,(R Z7378 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z647,(R (R (R Z4797 u26 26) u76 76) u90 90),Z647,Z647⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z6865,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R Z7564 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5013,Z961,Z961⟩,⟨(R u38 Z1925 38),(R Z5759 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7043 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4268 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z6254 u28 28),Z2198,Z2198⟩,⟨(R u126 Z3207 126),(R Z7198 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z462,Z4650,Z462,Z462⟩,⟨(R u95 Z1475 95),(R (R Z5340 u26 26) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6772,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3512,(R Z7437 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z686,(R (R Z4845 u76 76) u117 117),Z686,Z686⟩,⟨Z1754,(R Z5523 u107 107),Z1754,Z1754⟩,⟨Z2620,Z6888,Z2620,Z2620⟩,⟨Z3752,(R (R Z7625 u104 104) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z992 u28 28),(R (R Z5069 u84 84) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1987 7),(R Z5791 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7069 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4316,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,Z5217,Z1210,Z1210⟩,⟨Z2252,(R Z6547 u28 28),Z2252,Z2252⟩,⟨Z3337,(R (R Z7255 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z540 u76 76),(R Z4739 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1580 95),(R (R Z5361 u26 26) u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2427 u63 63),Z6803,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3578,(R (R Z7477 u80 80) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4884 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1794,Z5588,Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z6911,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,(R Z7713 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4126 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨Z1079,(R Z5109 u84 84),Z1079,Z1079⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z7105 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4404,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5278 u107 107),Z1341,Z1341⟩,⟨(R Z2289 u107 107),(R Z6726 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3390,(R Z7290 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z570 u28 28),(R Z4771 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z5392 u26 26) u90 90),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R Z2480 u64 64),(R Z6834 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3645,(R Z7512 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z830 1),Z4924,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,(R Z5639 u117 117),Z1826,Z1826⟩,⟨(R Z2691 u56 56),(R Z6938 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3830,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R (R Z7844 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4981,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5689 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7011 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4192 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5159 u84 84) u107 107),Z1123,Z1123⟩,⟨Z2166,Z6090,Z2166,Z2166⟩,⟨(R Z3121 u116 116),(R Z7168 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4570,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5323 u26 26) u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z6754 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,(R Z7400 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z652,(R Z4828 u76 76),Z652,Z652⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,(R Z6869 u104 104),Z2582,Z2582⟩,⟨Z3715,(R Z7586 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4010 u76 76),Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5022 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1931 38),Z5766,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2939 57),(R Z7051 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R Z5195 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6318 u80 80),Z2210,Z2210⟩,⟨(R u127 Z3254 127),Z7203,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4666,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1484 95),(R (R Z5345 u26 26) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2380 126),(R Z6785 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R (R Z7449 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z702 u80 80),(R Z4861 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1761 u102 102),Z5527,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,⟨Z3758,(R Z7641 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R Z5797 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7074 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4336 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),(R Z5231 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,(R (R Z6562 u28 28) u116 116),Z2256,Z2256⟩,⟨Z3353,Z7268,Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4747 u76 76) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5376 u26 26) u90 90),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2437 127),(R Z6808 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3593,(R (R Z7486 u80 80) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z771,(R (R Z4899 u76 76) u117 117),Z771,Z771⟩,⟨Z1814,Z5592,Z1814,Z1814⟩,⟨Z2668,Z6919,Z2668,Z2668⟩,⟨Z3795,(R (R Z7743 u28 28) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z164,(R Z4136 u84 84),Z164,Z164⟩,⟨(R Z1098 u30 30),(R Z5119 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),(R Z5858 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7130 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4430,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5292,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6735,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,(R Z7296 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z4782 u76 76),Z609,Z609⟩,⟨(R u95 Z1633 95),(R (R Z5398 u26 26) u90 90),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6842 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3656,(R Z7525 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4938 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨Z2740,(R Z6942 u80 80),Z2740,Z2740⟩,⟨Z3839,(R Z7798 u104 104),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4989,Z926,Z926⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u120 Z2858 120),(R Z7020 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u38 Z265 38),Z4248,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1127,(R Z5167 u84 84),Z1127,Z1127⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7182,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z436,(R Z4596 u107 107),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5330 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,(R Z6759 u104 104),Z2348,Z2348⟩,⟨Z3491,(R (R Z7409 u80 80) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z663,(R (R Z4834 u76 76) u117 117),Z663,Z663⟩,⟨(R u38 Z1724 38),Z5482,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2607 u116 116),(R Z6875 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3722,(R (R Z7592 u28 28) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,Z5037,Z974,Z974⟩,⟨(R u38 Z1940 38),Z5772,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2944 57),(R Z7058 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4288 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5200 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2244,Z6386,Z2244,Z2244⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7217 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4688,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1498 u125 125),(R (R Z5350 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2393 126),(R Z6789 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z7464 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4869 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5552 u107 107),Z1765,Z1765⟩,⟨Z2637,Z6897,Z2637,Z2637⟩,⟨Z3763,(R Z7671 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5809 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7078 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5248,Z1235,Z1235⟩,⟨Z2260,(R Z6647 u116 116),Z2260,Z2260⟩,⟨Z3372,Z7275,Z3372,Z3372⟩⟩,⟨⟨Z551,(R (R (R Z4759 u76 76) u84 84) u107 107),Z551,Z551⟩,⟨(R u95 Z1591 95),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2454,(R Z6813 u104 104),Z2454,Z2454⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩,⟨⟨Z780,(R Z4908 u84 84),Z780,Z780⟩,⟨Z1818,(R Z5608 u107 107),Z1818,Z1818⟩,⟨Z2675,Z6925,Z2675,Z2675⟩,⟨Z3803,(R (R Z7749 u28 28) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4144 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R Z5128 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7135 u28 28) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4478 u107 107),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u95 Z1372 95),Z5301,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2310,Z6741,Z2310,Z2310⟩,⟨Z3430,(R Z7301 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z625,(R (R (R Z4787 u26 26) u76 76) u90 90),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,(R (R Z7529 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5672 u107 107),Z1834,Z1834⟩,⟨(R u62 Z2777 62),Z6952,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,(R Z7808 u104 104),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7823 u104 104),(R u1 Z7 1)⟩,⟨(R Z885 u26 26),(R (R (R Z4948 u26 26) u90 90) u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1839,(R Z5678 u107 107),Z1839,Z1839⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6980 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4164 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1113,(R Z5150 u84 84),Z1113,Z1113⟩,⟨Z2157,(R Z6042 u80 80),Z2157,Z2157⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7153 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u95 Z1379 95),(R (R Z5315 u26 26) u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2325,(R Z6746 u116 116),Z2325,Z2325⟩,⟨Z3445,(R Z7356 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z638,(R (R (R Z4793 u26 26) u76 76) u90 90),Z638,Z638⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6861 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3694,(R Z7547 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3978 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,Z4997,Z942,Z942⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5755 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7037,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4262 u26 26) u90 90),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,(R Z6194 u28 28),Z2188,Z2188⟩,⟨(R u126 Z3204 126),(R Z7194 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z455,(R Z4616 u107 107),Z455,Z455⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5335 u26 26) u90 90),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u62 Z2360 62),(R Z6764 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z7420 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z677 u30 30),(R Z4842 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1746,Z5494,Z1746,Z1746⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,⟨Z3738,Z7605,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4034 u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R Z5052 u117 117),Z983,Z983⟩,⟨(R u7 Z1981 7),(R Z5784 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z7064,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5206 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2249,(R Z6538 u28 28),Z2249,Z2249⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z518,(R (R Z4733 u76 76) u84 84),Z518,Z518⟩,⟨(R u126 Z1542 126),(R (R Z5357 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2408,(R Z6796 u28 28),Z2408,Z2408⟩,⟨Z3572,(R Z7471 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R Z4878 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z5573 u117 117),Z1788,Z1788⟩,⟨Z2659,(R Z6902 u80 80),Z2659,Z2659⟩,⟨Z3780,Z7705,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z2031 38),Z5830,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z4392,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5269,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z6723,Z2280,Z2280⟩,⟨Z3385,(R Z7283 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z561,(R (R (R Z4764 u76 76) u84 84) u117 117),Z561,Z561⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2472,Z6822,Z2472,Z2472⟩,⟨Z3620,(R Z7502 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4917 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5634 u117 117),Z1823,Z1823⟩,⟨Z2686,(R Z6934 u80 80),Z2686,Z2686⟩,⟨Z3823,(R Z7755 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7830 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4964,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,(R Z5683 u117 117),Z1848,Z1848⟩,⟨Z2825,(R Z6997 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5155 u84 84),Z1118,Z1118⟩,⟨Z2162,Z6070,Z2162,Z2162⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7161 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4560,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1386 95),(R (R Z5320 u26 26) u90 90),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2334,Z6751,Z2334,Z2334⟩,⟨Z3456,Z7384,Z3456,Z3456⟩⟩,⟨⟨Z649,(R Z4813 u76 76),Z649,Z649⟩,⟨(R u65 Z1700 65),Z5448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6866,Z2560,Z2560⟩,⟨Z3710,(R Z7568 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5014,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1928 38),Z5761,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7046,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4274 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,(R Z6294 u80 80),Z2200,Z2200⟩,⟨(R u126 Z3208 126),(R Z7199 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z466 u26 26),Z4654,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u95 Z1476 95),(R (R Z5342 u26 26) u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u62 Z2367 62),(R Z6779 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,(R (R Z7442 u80 80) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z699 u80 80),(R Z4847 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1758,Z5524,Z1758,Z1758⟩,⟨Z2623,Z6889,Z2623,Z2623⟩,⟨Z3753,(R Z7628 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z995 u28 28),(R Z5071 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1990 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7070 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4318,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5223,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,(R (R Z6550 u28 28) u104 104),Z2253,Z2253⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4741 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1581 95),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2429,(R Z6804 u116 116),Z2429,Z2429⟩,⟨Z3579,(R (R Z7479 u80 80) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4885 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z5589 u107 107),Z1797,Z1797⟩,⟨(R Z2663 u116 116),(R Z6912 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3786,(R Z7716 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4128 u26 26) u84 84) u90 90),Z161,Z161⟩,⟨Z1082,(R Z5110 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5843 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7108 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1361,(R Z5279 u107 107),Z1361,Z1361⟩,⟨(R (R Z2290 u76 76) u107 107),Z6731,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3412,(R Z7293 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z571 u28 28),(R Z4774 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2481,Z6836,Z2481,Z2481⟩,⟨Z3647,Z7515,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),Z4925,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5663 u107 107),Z1827,Z1827⟩,⟨(R Z2692 u56 56),(R Z6939 u80 80),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3833,(R (R Z7764 u28 28) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R (R Z7846 u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z4984,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5691,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2851 u63 63),(R Z7014 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z5160 u84 84) u107 107),Z1124,Z1124⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7170 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6756,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,(R (R Z7401 u28 28) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z653,(R (R Z4829 u76 76) u107 107),Z653,Z653⟩,⟨Z1712,(R Z5473 u107 107),Z1712,Z1712⟩,⟨Z2585,Z6870,Z2585,Z2585⟩,⟨Z3716,(R Z7589 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4012 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5029,Z969,Z969⟩,⟨(R u38 Z1935 38),Z5768,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z2940 57),Z7054,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4282 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z5196 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z6322 u80 80),Z2212,Z2212⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7208,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4668,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1485 95),(R (R Z5346 u26 26) u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2384 126),(R Z6786 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3525,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4864 u76 76) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1762,Z5530,Z1762,Z1762⟩,⟨Z2633,Z6894,Z2633,Z2633⟩,⟨Z3759,(R Z7646 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1028,Z1028⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7075 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z5237,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2257,(R Z6566 u28 28),Z2257,Z2257⟩,⟨Z3355,(R Z7270 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z547,(R Z4749 u76 76),Z547,Z547⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5377 u26 26) u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 Z2441 127),Z6810,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3594,Z7490,Z3594,Z3594⟩⟩,⟨⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨(R Z1815 u107 107),Z5593,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,Z6920,Z2669,Z2669⟩,⟨Z3799,(R Z7744 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z165,(R Z4138 u84 84),Z165,Z165⟩,⟨(R Z1100 u30 30),(R Z5120 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2115 121),Z5974,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7131 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4434 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1368 95),Z5293,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2294 u76 76),Z6737,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,(R (R Z7297 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R (R Z4784 u26 26) u76 76) u90 90),Z620,Z620⟩,⟨(R u95 Z1637 95),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6843 u28 28) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3658,(R (R Z7526 u28 28) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4939 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨Z2741,(R Z6943 u80 80),Z2741,Z2741⟩,⟨Z3840,Z7799,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3911 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4992,Z935,Z935⟩,⟨(R u38 Z1876 38),(R Z5698 u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7025 u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4254 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1128,(R (R Z5168 u84 84) u117 117),Z1128,Z1128⟩,⟨Z2180,(R Z6130 u28 28),Z2180,Z2180⟩,⟨(R u62 Z3181 62),(R Z7188 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,(R Z4602 u107 107),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6760,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3495,(R Z7412 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z665,(R Z4836 u76 76),Z665,Z665⟩,⟨Z1726,(R Z5484 u117 117),Z1726,Z1726⟩,⟨(R Z2608 u116 116),(R (R Z6876 u104 104) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3725,(R Z7593 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4024 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5038 u117 117),Z976,Z976⟩,⟨(R u38 Z1945 38),Z5774,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2945 57),Z7060,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4294 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5201 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z6409 u28 28),Z2245,Z2245⟩,⟨Z3317,Z7221,Z3317,Z3317⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4696 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5353 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u102 102),(R Z6790 u80 80),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3545,(R (R Z7466 u80 80) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4870 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,(R Z5562 u117 117),Z1770,Z1770⟩,⟨Z2652,Z6898,Z2652,Z2652⟩,⟨Z3764,(R Z7683 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4092,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z5817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7080 u80 80) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4352,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6713,Z2261,Z2261⟩,⟨Z3373,(R Z7276 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z553,(R (R Z4760 u76 76) u84 84),Z553,Z553⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2459,Z6815,Z2459,Z2459⟩,⟨Z3615,(R Z7496 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z782,(R Z4909 u84 84),Z782,Z782⟩,⟨Z1819,Z5609,Z1819,Z1819⟩,⟨Z2676,Z6926,Z2676,Z2676⟩,⟨Z3805,(R Z7751 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4150 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,(R (R Z5129 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6022 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7146,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4484,Z387,Z387⟩,⟨(R u95 Z1373 95),(R Z5303 u117 117),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2316,Z6742,Z2316,Z2316⟩,⟨Z3437,(R (R Z7302 u80 80) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z629,(R (R (R Z4789 u26 26) u76 76) u90 90),Z629,Z629⟩,⟨(R u1 Z1666 1),(R (R Z5406 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z7530 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4944 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5673 u107 107),Z1835,Z1835⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6957 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3860,(R (R Z7810 u104 104) u116 116),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31843 ok31843)
