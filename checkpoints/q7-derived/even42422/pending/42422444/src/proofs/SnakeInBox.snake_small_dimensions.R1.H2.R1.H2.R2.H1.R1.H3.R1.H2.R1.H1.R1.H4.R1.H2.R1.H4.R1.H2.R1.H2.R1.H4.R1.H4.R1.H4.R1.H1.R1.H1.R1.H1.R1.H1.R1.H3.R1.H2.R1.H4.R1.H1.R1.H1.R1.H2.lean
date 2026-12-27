import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38183 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 936849888569327652) (lf 90117)) (node (lf 14966579355) (lf 9150449837458353291292) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 954865381355978810) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 7305658325498614562824) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3473789) (lf 8560226095687728234544) (lf 221195)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1144030862041071700) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252833928) (lf 954857684640038923) (lf 999907976310145094) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 9371783753541599313964) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 1103486372243030036) (lf 6107586627) (lf 6107586627)) (node (lf 17114775742) (lf 1044912086746726412) (lf 17114775742) (lf 17114775742))) (node (node (lf 828750302433935496) (lf 1035944471588290644) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11585104751532957843482) (lf 119852807929908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376087631) (lf 16443441336) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 8560181045397803286550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3440987) (lf 828755801064947750) (lf 1204359)) (node (lf 106113677893777) (lf 1035913683047989276) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 954868679756546112) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 7674701293364533772296) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 85765396856843) (lf 936857586492899398) (lf 774698310208405636)) (node (lf 24741897609229) (lf 15301640264) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 9371972930014716657754) (lf 14698537163) (lf 14698537163)) (node (lf 8523817079) (lf 7010510422517748121612) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 139646432870411) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785941) (lf 1103489671180615706) (lf 121510330785941) (lf 121510330785941)) (node (lf 3514795) (lf 720657311621971988) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 1144050653250650123) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 837769592020877366) (lf 12685107357) (lf 12685107357)) (node (lf 1144036915530023070) (lf 134703328641092) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178801) (lf 855785094605422618) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 7305793449980110340134) (lf 2483200005)) (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 8412697187890150195264) (lf 46734143692867) (lf 46734143692867)) (node (lf 15168258218) (lf 936823496666382344) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695889) (lf 425995) (lf 127555697754216) (lf 1695889)) (node (lf 103915728511141) (lf 126458467762266) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495254455284170764) (lf 1103489669972656136) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1144050661371723958) (lf 882806691430170636) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117108525670533) (lf 954865381221548043) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419007622332438) (lf 134700912721952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244303) (lf 972885281584218132) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682651) (lf 774704903586414620) (lf 121506840682651) (lf 121506840682651)) (node (lf 96114251527134608588390430) (lf 1144014369366540342) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892579) (lf 134705744560232) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 855785095008075808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3473779) (lf 1044936280029069354) (lf 319495)) (node (lf 125355399856260) (lf 16643981364) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 136347495612488) (lf 56629748359235) (lf 56629748359235)) (node (lf 15570960560) (lf 7674512144379207122956) (lf 15570960560) (lf 15570960560))) (node (node (lf 2214731785) (lf 14630469643) (lf 8560181070686570725444) (lf 2214731785)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 738667312957390860) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 7453376395475658784780) (lf 1007707) (lf 1007707))) (node (node (lf 10805764233) (lf 1144019866924613643) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322647) (lf 1026926274868150324) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733439131) (lf 101166210785318) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 7084369465202851627036) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 9372062982216054931510) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 7305586267904576503816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457347) (lf 972891879459389472) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 101166076510244) (lf 155659)) (node (lf 8191210140627843104918) (lf 981870486714122268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 9371900854828492554298) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 828759097586614280) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 3383707) (lf 936853188446388286) (lf 1269899)) (node (lf 10994520702000933650442) (lf 139650460008506) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874309) (lf 9150611997831264501844) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 693631315811188748) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 1144008871808172043) (lf 1044957166723465310) (lf 3422724115)) (node (lf 12953460909) (lf 8486367059599694495788) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 134704671129620) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320429704) (lf 125351037157387) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399583387) (lf 139646433148980) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376054815) (lf 134704671473726) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 6125039693076896153626) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3318163) (lf 882806693175001126) (lf 1335435)) (node (lf 2617548835) (lf 8486484144393913319452) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1035933474257174592) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 972885280778911752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 85770967253020) (lf 108864000081990) (lf 253969)) (node (lf 59926672416781) (lf 14227783764) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315529803) (lf 134700510175258) (lf 7315529803) (lf 7315529803)) (node (lf 8523800679) (lf 972868788372684812) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 100064618414134) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 1116987273641639980) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 118757591572506) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 972868788909555732) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787617948) (lf 864791188845625398) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 193520355377184) (lf 1103509465343000646) (lf 193520355377184) (lf 193520355377184)) (node (lf 3375413) (lf 936849887898239002) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 972886382303821862) (lf 10000343173)) (node (lf 55528357404707) (lf 126455380754476) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042054213) (lf 9371972915721065496640) (lf 55531042054213) (lf 55531042054213)) (node (lf 892973) (lf 5534689831825006821388) (lf 892973) (lf 892973))) (node (node (lf 1302663) (lf 12482723851) (lf 882809987951788094) (lf 1302663)) (node (lf 792728653582860428) (lf 136354743648356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 134704671031304) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161204) (lf 118759604977676) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832447049751) (lf 1026922976333217803) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091763) (lf 102259413696564) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644776148) (lf 101166076616740) (lf 16644776148) (lf 16644776148)) (node (lf 3178773) (lf 8560181044298291658772) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 9371720694350722990108) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 9150539923744552026166) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 828739306377019400) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 118759605141536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3408249) (lf 891813893100847152) (lf 1368199)) (node (lf 56628540137507) (lf 12214403126) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 1117012562409111624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 666609718046916620) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 15301959780) (lf 936856482015215684) (lf 5436088337)) (node (lf 11879702695) (lf 8043600165833586163756) (lf 11879702695) (lf 11879702695)) (node (lf 663631) (lf 1103489670241091596) (lf 663631) (lf 663631)) (node (lf 208915397509228) (lf 8560181039900245147660) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14563860617) (lf 119856096297032) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 116553870278708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1103496269055787046) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 972874286601994262) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 8486322014807327686684) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751548574) (lf 8043645209526441345082) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 125909316706469) (lf 828747002958528520) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 972885282657959972) (lf 548883)) (node (lf 4362346525) (lf 1144000075715379228) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305118368) (lf 1144016568389910586) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 127008828350631) (lf 891813890416492552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 24740957921293) (lf 3539327) (lf 891820490707484740) (lf 24740957921293)) (node (lf 12550774955) (lf 119859653066816) (lf 12550774955) (lf 12550774955)) (node (lf 12101532530700077023300) (lf 1026940568519524438) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 991349) (lf 7305631306099873546252) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 9060286516) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 94563771940908) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 134700107415572) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 972862191839690772) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 139646433148939) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 1144034160575987764) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 1103492972534120516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7674566195271317061658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3490145) (lf 118759605190694) (lf 1597603)) (node (lf 11208532131) (lf 9371972895929856196636) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 8412670166292385923136) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 7674737322161552801800) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385055) (lf 981870486713761803) (lf 999913478834339920) (lf 385055)) (node (lf 11068532859376786292748) (lf 136353669906516) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7315480589) (lf 1103464381204840456) (lf 7315480589) (lf 7315480589)) (node (lf 7986798647) (lf 828755799320117260) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 100061329932299) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461703188) (lf 9371927868729675431980) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9002984002601856041108) (lf 101165808181280) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 891813891221798932) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 10469687324) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 8486367065097252634678) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 1103509465611436106) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 7231862355198526914592) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 118758396772390) (lf 11074117765)) (node (lf 55528357404677) (lf 12482723892) (lf 55528357404677) (lf 55528357404677)) (node (lf 125358554259650) (lf 981901273039798344) (lf 125358554259650) (lf 125358554259650)) (node (lf 1648378493358686254) (lf 6124985642184786214924) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695903) (lf 1105992) (lf 8560181067388035842110) (lf 1695903)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 666609718516678668) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 7305766414088694906892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546408279781031942) (lf 105562176553024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 1026922976333217844) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696389844703002698) (lf 1103492970386636836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162391) (lf 7674539171474529533974) (lf 3162391) (lf 3162391))) (node (node (lf 121506572181645) (lf 85766739230748) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117047) (lf 1144014369366655030) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930162520101) (lf 5682263782215928414216) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326271) (lf 7674728328156437577760) (lf 3326271) (lf 3326271)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 101166881816624) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 125356540198966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486173379) (lf 1144039658134208584) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007667) (lf 8191029985643268849676) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 15436177510) (lf 972891882009526342) (lf 11879456909)) (node (lf 12819226791) (lf 7084387488397454164012) (lf 12819226791) (lf 12819226791)) (node (lf 14027440272) (lf 118756652048396) (lf 14027440272) (lf 14027440272)) (node (lf 16376365244) (lf 909804097925365772) (lf 16376365244) (lf 16376365244))) (node (node (lf 14563942549) (lf 136348502523976) (lf 14563942549) (lf 14563942549)) (node (lf 136902151184567) (lf 126450682888244) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 134704671309866) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 118759605059606) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 837755298369716252) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 7305631303900850290696) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424585) (lf 828759099465662500) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 8560226089090658467876) (lf 1138821)) (node (lf 106113677910173) (lf 8486457122796149047324) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 8486529196882861523002) (lf 1597507) (lf 1597507)) (node (lf 1044962122311188646) (lf 999900281473581064) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 95118293082253) (lf 10470088732) (lf 999906881764573252) (lf 95118293082253)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1117019159478976598) (lf 6107553867) (lf 6107553867)) (node (lf 2040053) (lf 828752500785184780) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 119852807651339) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 1116987273641525292) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685190164) (lf 134704671146006) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3293443) (lf 7231844334202947633172) (lf 3293443) (lf 3293443))) (node (node (lf 102815008792731) (lf 1035953267681312868) (lf 102815008792731) (lf 102815008792731)) (node (lf 846779546229620890) (lf 1144040757645852724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610177917086) (lf 134704671522884) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391789) (lf 828755800259641370) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 7231979452087373643814) (lf 1409359877)) (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 981890277923536960) (lf 15235375299) (lf 15235375299)) (node (lf 15235375275) (lf 7674755336560062316552) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 127557845844072) (lf 1187979)) (node (lf 103915728511147) (lf 15435874390) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495254455284219972) (lf 738665113934135304) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16712130743) (lf 765688909849247756) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1144014369366392843) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 9372062976718496792620) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1103496268653133856) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 1044936278552674324) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635340) (lf 136349911810076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956063) (lf 981884780365283382) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504023779) (lf 122060287205470) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 972868789714862112) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 7305703380186586021930) (lf 13221798021)) (node (lf 125905692565637) (lf 704564) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1144030862041055304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638077617) (lf 7010429357724455305228) (lf 15638077617) (lf 15638077617))) (node (node (lf 1140957193) (lf 14228217940) (lf 999903578263633982) (lf 1140957193)) (node (lf 7449485359) (lf 94563771777068) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1103466580496564236) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521802424) (lf 7305793435686459179020) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819742003734659206) (lf 1026926274868150279) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 105557948629044) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350227) (lf 118758262661156) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293463) (lf 828752501456273430) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615939724) (lf 1035913683047710748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911309471) (lf 8486529194683838267446) (lf 105015911309471) (lf 105015911309471)) (node (lf 59930162274341) (lf 7305577260705321746440) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 7674737335355692335136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907717) (lf 3375485) (lf 972885283463266352) (lf 9731907717)) (node (lf 1035923583015338118) (lf 105565599039546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457663250566) (lf 981901273039814740) (lf 126457663250566) (lf 126457663250566)) (node (lf 111830139851395718072385586) (lf 828747003226963980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940553) (lf 17046683659) (lf 999917877820375110) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 8043618180232095678508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933443) (lf 1103466581033435156) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529086) (lf 936825695689637900) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458889) (lf 116554004594699) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 981901273039798324) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 107764488560708) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 7674728322658879438870) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 9150422815860589019164) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 1026922976333332538) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 828752500516749320) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 972874287541518372) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 118759605174308) (lf 155653)) (node (lf 12819095703) (lf 9371810766343270563868) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 8412670162993851039802) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 7674593206973476683784) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 3506557) (lf 999917876343980080) (lf 352267)) (node (lf 25841543503907) (lf 125356808634426) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729796874311) (lf 8412697198885266473044) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023651) (lf 7674539165976971395084) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 981879282806915083) (lf 999917878491463760) (lf 1204243)) (node (lf 11879702701) (lf 864785691287486508) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 1103489670777962516) (lf 14698586323) (lf 14698586323)) (node (lf 140204243140798) (lf 7674521155976508391444) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 972865490509791368) (lf 1117009263874179083) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104749883086422042) (lf 125351037157428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604059) (lf 134705745166440) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 972891878788300822) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3473755) (lf 828759099599880230) (lf 1335431)) (node (lf 12953329809) (lf 1116978477548617756) (lf 12953329809) (lf 12953329809)) (node (lf 5570617411) (lf 105558888218688) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755045) (lf 972881982243979272) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523466) (lf 819740897712504843) (lf 118760544862278) (lf 774704907479523466)) (node (lf 59926403964965) (lf 15435874376) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698504387) (lf 9372063002007264231514) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 7305658327697637818380) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 139647305891892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 9371900847131911159852) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1103492969715548186) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 828752501322055700) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 94568469331996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 8412553067204515938358) (lf 12953559213) (lf 12953559213)) (node (lf 6376005665) (lf 1103496271203270726) (lf 6376005665) (lf 6376005665)) (node (lf 3211569) (lf 882806692369694746) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 7674728331454972461094) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 11543429164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 9150566950839874437184) (lf 55530236715075) (lf 55530236715075)) (node (lf 15168258218) (lf 999917873659625480) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302667) (lf 1138740) (lf 7305793463174249873470) (lf 1302667)) (node (lf 97318390243469) (lf 136354072559706) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1103490769484300296) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 891813890684928012) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 102260353220619) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 1026920777309929524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248573974) (lf 1103473179177041956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260687) (lf 7674737328758622568468) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 8043555121041219354652) (lf 103914386186389) (lf 103914386186389)) (node (lf 96114251522628260181950494) (lf 954863182332723254) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 882806692772347936) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3506547) (lf 7674737340853250474026) (lf 581639)) (node (lf 1026915284114751620) (lf 17046683700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 139646433149000) (lf 47834058006599) (lf 47834058006599)) (node (lf 15570960560) (lf 972858892767887372) (lf 15570960560) (lf 15570960560))) (node (node (lf 3288473609) (lf 15301640199) (lf 972891881875308612) (lf 3288473609)) (node (lf 7449468967) (lf 6863008545114027376684) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1103473177566429196) (lf 14966972615) (lf 14966972615)) (node (lf 1007675) (lf 7674737324360576057356) (lf 1007675) (lf 1007675))) (node (node (lf 12416458903) (lf 116557292929096) (lf 12416458903) (lf 12416458903)) (node (lf 7010591510958326464662) (lf 1035933474257109044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 134702523793446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 7674593214670058078230) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 864793387868880954) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076773038304034852) (lf 7674521149379438624776) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 8191291205416773091360) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 7231979450987862016036) (lf 286731)) (node (lf 1318945) (lf 1026906483658915868) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 981886979388653626) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 7674638242969750470664) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 3408255) (lf 118760007991358) (lf 1400971)) (node (lf 102816082665643) (lf 12885491776) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 9371972926716181774420) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 6125039685380314759180) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 100059182432267) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 9150449846254446313516) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 118757188919316) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7231817312605183361044) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320413320) (lf 126452897726550) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911276715) (lf 1026940568519524404) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604047) (lf 118760007491646) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 828750302701420570) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3375457) (lf 891813892429758502) (lf 1597579)) (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1116998268757803072) (lf 13624713411) (lf 13624713411)) (node (lf 1621353597059760200) (lf 8191237149027105013768) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 385041) (lf 85766739034123) (lf 936859785516154954) (lf 385041)) (node (lf 59926403915789) (lf 119860995244116) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436432397) (lf 16443441275) (lf 5436432397) (lf 5436432397)) (node (lf 8523800663) (lf 8191102043237306908684) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004465157) (lf 954863185621057590) (lf 29139004465157) (lf 29139004465157)) (node (lf 837769598262853778) (lf 1144008871808516140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 1103509462390210586) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 972874286467776532) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539877081226) (lf 105563585773596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 23622975520) (lf 134703462858822) (lf 23622975520) (lf 23622975520)) (node (lf 3391797) (lf 7674737332057157451802) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 8191246172719034187814) (lf 11074084997)) (node (lf 55528894275619) (lf 136350985551916) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778691653) (lf 9371981922920320254016) (lf 6778691653) (lf 6778691653)) (node (lf 69826438291535) (lf 5682263784414951669772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 12885426187) (lf 7674737351848366751806) (lf 1433735)) (node (lf 846773498580123788) (lf 139653278580836) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 1103503963624030216) (lf 7449747535) (lf 7449747535)) (node (lf 206716307144808) (lf 1044936278015803404) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10256632915856606773254) (lf 1035930177937129530) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 954865381221548084) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 972891878654083092) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 819740897712701468) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117051) (lf 9371900852629469298742) (lf 140200686117051) (lf 140200686117051)) (node (lf 59930430972003) (lf 7231754255613330292744) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244351) (lf 1044936279357980704) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3424633) (lf 936849889374634032) (lf 1630343)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1144034160575987784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 7010438364923710062604) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 15435874311) (lf 999917877686157380) (lf 5436219409)) (node (lf 12819243183) (lf 8412535047308448284716) (lf 12819243183) (lf 12819243183)) (node (lf 663625) (lf 1103490769752735756) (lf 663625) (lf 663625)) (node (lf 2007261) (lf 891789699415851020) (lf 2007261) (lf 2007261))) (node (node (lf 14564139159) (lf 125353654517832) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 5771952180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 134704671277094) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 855785094336987158) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 9371765730346996776988) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 8412580091001303466042) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474179749) (lf 7674539163777948139528) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 7231871364596804927524) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 7674737337554715590692) (lf 548899)) (node (lf 4362346513) (lf 954848888681562140) (lf 4362346513) (lf 4362346513)) (node (lf 869299194305052832) (lf 8412697184591615311930) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805189808295) (lf 909828288926007304) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1946296333) (lf 85770966892555) (lf 909834889216999492) (lf 1946296333)) (node (lf 12550791339) (lf 125357211287616) (lf 12550791339) (lf 12550791339)) (node (lf 12101532526851584983048) (lf 1117012562409111638) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 958565) (lf 7674566187574735667212) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 4832264203) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 981879282807144492) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304900) (lf 1103472078725873686) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3252619) (lf 693635713857699860) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 1026940568519524363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221098) (lf 1035953265466703924) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202699612367) (lf 936856482484977732) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 972865490777276442) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 9371981903129110954012) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 8486457142587358347328) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 972886380290555912) (lf 16712016103) (lf 16712016103))) (node (node (lf 647199) (lf 1026906483658555403) (lf 1044949475108126800) (lf 647199)) (node (lf 11068532857727317475340) (lf 139652204838996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315529797) (lf 1103466580228128776) (lf 7315529797) (lf 7315529797)) (node (lf 7986667575) (lf 7010528436916257636364) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 981884780365135883) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363716796102272647188) (lf 9150611975841031946284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002017000365523092) (lf 1103486373048336416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 936849887495585812) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 9150449851752004452406) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806307) (lf 134704671621200) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 7674584212968361459744) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 8560289140584953397286) (lf 13221601413)) (node (lf 55528894275589) (lf 12885426228) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561454579844) (lf 1026937269984591944) (lf 116561454579844) (lf 116561454579844)) (node (lf 1648386740299874350) (lf 6272559594774731063308) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695919) (lf 1138760) (lf 972891881472655422) (lf 1695919)) (node (lf 3288719403) (lf 819749693805723692) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1103463281961631756) (lf 6375989319) (lf 6375989319)) (node (lf 136904835801273) (lf 7453340366678639755276) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159251) (lf 954868679756480523) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 1035930175722176564) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844703002650) (lf 1103496268921569316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211543) (lf 7674566193072293806102) (lf 3211543) (lf 3211543))) (node (node (lf 6936696433977169445004) (lf 85767678754844) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200686117039) (lf 8412697182392592056374) (lf 140200686117039) (lf 140200686117039)) (node (lf 59930430971973) (lf 5903624711100845686792) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 972885282389524512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 7231979457584931782704) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263053914246) (lf 1117019159478976584) (lf 113263053914246) (lf 113263053914246)) (node (lf 811091) (lf 675616917301673996) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 16643981319) (lf 8191291226307494019142) (lf 14026940557)) (node (lf 1450033) (lf 837764093523214380) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 999876090942701580) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 972891878117212172) (lf 2089087) (lf 2089087))) (node (node (lf 12416360585) (lf 136347495497739) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 136347495497780) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 118758665314346) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 1044936278686892054) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 954865381221662778) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867796758692) (lf 7674566185375712411656) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457353) (lf 7231916400593078714404) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 999917875538673700) (lf 1204357)) (node (lf 12953329823) (lf 9150539909450900865052) (lf 12953329823) (lf 12953329823)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 101164197462024) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 10469212171) (lf 1044942878038360132) (lf 95118293049477)) (node (lf 26941055131685) (lf 14227767368) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521091) (lf 1144040757645852758) (lf 6107521091) (lf 6107521091)) (node (lf 2007269) (lf 7674584201973245181964) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 125351036878859) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1144008871808401452) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237843) (lf 1103509462121775126) (lf 121510599237843) (lf 121510599237843)) (node (lf 3318163) (lf 7305631310497920057364) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 1117018059967332363) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 1144050653250650164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139652943790238) (lf 118760410144836) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440941) (lf 7305676349792728727578) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 7305766428382346068006) (lf 2483101701)) (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1026926274868330560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1851594) (lf 972891877848776712) (lf 1851594) (lf 1851594))) (node (node (lf 1187975) (lf 1144000075715018763) (lf 14497022062) (lf 1187975)) (node (lf 97318390292621) (lf 16643981398) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061718728716) (lf 1103473177297993736) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17114783975) (lf 828759097855049740) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537312389) (lf 864793387331960843) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 837769590141796404) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 134704671227936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 101165002768404) (lf 3293453) (lf 3293453))) (node (node (lf 1279038238836817932) (lf 139648446742556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 1026920777310076982) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 134705745428584) (lf 1876195) (lf 1876195)) (node (lf 3473719) (lf 828755800662294560) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3359091) (lf 909828291207708714) (lf 1105927)) (node (lf 94569074278532) (lf 14630469684) (lf 94569074278532) (lf 94569074278532)) (node (lf 125358554259588) (lf 119852807929928) (lf 125358554259588) (lf 125358554259588)) (node (lf 1900752) (lf 7231790286609372577804) (lf 1900752) (lf 1900752))) (node (node (lf 2214731789) (lf 704519) (lf 7674737355146901635140) (lf 2214731789)) (node (lf 3154468903) (lf 981879282806980652) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1103469879031496716) (lf 14027448519) (lf 14027448519)) (node (lf 9187586568371679461560) (lf 7674728317161321299980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805764245) (lf 1026926274868150283) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 954868679756480564) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 1103503965503078436) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 7231862349700968775702) (lf 3326231) (lf 3326231))) (node (node (lf 8117414155484147122316) (lf 1116978477548339228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551866551) (lf 9371972910223507357750) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 7674512142180183867400) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506497) (lf 972886381901168672) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 7674737344151785357360) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 12482838586) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 1026937269984608340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023669) (lf 7010456379322219577356) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 94561490010123) (lf 1044953874094161990) (lf 11879587985)) (node (lf 1369121227842879504) (lf 8412553061706957799468) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 1103469879568367636) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902398014) (lf 999917873928060940) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942537) (lf 981901273039798283) (lf 14563942537) (lf 14563942537)) (node (lf 34638576050203) (lf 1026937269984591924) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510666338460) (lf 134703463465030) (lf 121510666338460) (lf 121510666338460)) (node (lf 3195173) (lf 972885281718435862) (lf 3195173) (lf 3195173))) (node (node (lf 14966595743) (lf 9371783744745506291740) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 1035930175722291258) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 7231862342004387381256) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 882806693040783396) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 999900283352629284) (lf 286725)) (node (lf 14966579351) (lf 954848888547246108) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 8486457139288823463994) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214755541699262988326) (lf 972868788104249352) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 3539325) (lf 882809992917844030) (lf 614411)) (node (lf 90067113590792198824411146) (lf 126456320278586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 9150566961834990714964) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 972862191302819852) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1044953874765250640) (lf 1543675923)) (node (lf 12953460911) (lf 864785692227010604) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 1103492969312894996) (lf 14295916739) (lf 14295916739)) (node (lf 17114579134) (lf 972859992816402452) (lf 17114579134) (lf 17114579134))) (node (node (lf 972878685320429716) (lf 1144030862041055243) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105016045559979) (lf 126450683002932) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376054863) (lf 1103489673596534846) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 8560226081394077073430) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3490139) (lf 972874287675736102) (lf 1597575)) (node (lf 864779649745649808) (lf 1144000075715493916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6644359235) (lf 981890277923422272) (lf 6644359235) (lf 6644359235)) (node (lf 57731273498697) (lf 7305793433487435923464) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774704907278172292) (lf 837755296490422283) (lf 999907981276201030) (lf 774704907278172292)) (node (lf 26941055082509) (lf 16643981384) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 9371981942711529554020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 7453232280287582666764) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 837769590141796363) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 981879282807259180) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 1103496268250480666) (lf 121510599237829) (lf 121510599237829)) (node (lf 3383707) (lf 972867689397911572) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 10469408796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 8486340043499488362550) (lf 12953559197) (lf 12953559197)) (node (lf 23623090256) (lf 134704671539270) (lf 23623090256) (lf 23623090256)) (node (lf 3244337) (lf 891813891624452122) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 972885282792177702) (lf 4630814725)) (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 5704851525) (lf 9371927879724791709760) (lf 5704851525) (lf 5704851525)) (node (lf 893029) (lf 1044953869933412360) (lf 893029) (lf 893029))) (node (node (lf 1433739) (lf 12214919222) (lf 7674728344649111994430) (lf 1433739)) (node (lf 103915728511117) (lf 139652607492186) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1103492968507588616) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 909828289194442764) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 981886979388424203) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1035927976698888244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038389123694614) (lf 1103478676735262756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293455) (lf 972886381095862292) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 8412490002516081475612) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405495) (lf 8412670160794827784246) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859779) (lf 5682227753418909384712) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 891813892027105312) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3252619) (lf 855785096081817648) (lf 1122439)) (node (lf 125355869642884) (lf 102266795671606) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 1026940568519524424) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007735) (lf 8191020978444014092300) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 15301927012) (lf 8191291225207982391364) (lf 5435957257)) (node (lf 7449600047) (lf 7084369473998944649260) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 134702523580428) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 972886380558991372) (lf 1007725) (lf 1007725))) (node (node (lf 14563942551) (lf 116553870278667) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925158) (lf 1116998268757737524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 101166210834470) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 972868789043773462) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 8043600157037493141532) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 7822284280641524072506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474425541) (lf 972859992011096072) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 8560226086891635212320) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 7305766427282834440228) (lf 548875)) (node (lf 4362346527) (lf 1035913683047874588) (lf 4362346527) (lf 4362346527)) (node (lf 106115288670369) (lf 1026922976333447226) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 855785093397463048) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 3441023) (lf 999903583229689918) (lf 1663115)) (node (lf 11745468587) (lf 116561118134336) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 9371981933915436531796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 102258474123275) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 9371810775139363586092) (lf 12953460881) (lf 12953460881)) (node (lf 981901281160872082) (lf 1103503964429336596) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195139) (lf 7305604288900155785236) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 136347495612427) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1035947767908483124) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523603999) (lf 1103509464806129726) (lf 8523603999) (lf 8523603999)) (node (lf 3162411) (lf 7231844337501482516506) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3408225) (lf 909828290939273254) (lf 1335443)) (node (lf 2886000675) (lf 9371927859933582409756) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1144019866924679232) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311496) (lf 8560172030501967134728) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 647185) (lf 954848888546885643) (lf 1044946176573243466) (lf 647185)) (node (lf 11068262641749675245580) (lf 125358553464916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7315480645) (lf 1103458883646619656) (lf 7315480645) (lf 7315480645)) (node (lf 8523800631) (lf 8560036924712169029644) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 954863182198259723) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 8412697176895033917484) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 1103472079396962336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 855785094202769428) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 10469572636) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 864791189785149494) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1103496271471706186) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 999917874867585050) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 972891879862042662) (lf 13221568645)) (node (lf 29140078338053) (lf 139649520484396) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182403) (lf 9372062987713613070400) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291503) (lf 5903624713299868942348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 12886040640) (lf 972886383914434622) (lf 1695879)) (node (lf 846771849111306380) (lf 136354877866086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 1103509461182251016) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 101164465897484) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777031044682629126) (lf 1116994970222805003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 102260353220660) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 1103489671851704356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 8560226080294565445652) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682637) (lf 837755296490618908) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372719) (lf 1026920777310191670) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139264581) (lf 7674476113383164837896) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277119) (lf 972881983854592032) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3449251) (lf 118759605272624) (lf 1122313)) (node (lf 10846928735012479320070) (lf 12214517814) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 1035953265466703944) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007715) (lf 7674521151578461880332) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 15436144742) (lf 1044953873959944260) (lf 9731940489)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 663569) (lf 1103496267310956556) (lf 663569) (lf 663569)) (node (lf 2007229) (lf 8191264172823892541452) (lf 2007229) (lf 2007229))) (node (node (lf 10805747849) (lf 126452897726536) (lf 10805747849) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 119852807815220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867210) (lf 118758396878886) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473693) (lf 882806692101259286) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 7084387479601361141788) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588483047582) (lf 8486367067296275890234) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099005867797004484) (lf 828750301493461000) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3342663) (lf 972868789983297572) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 972886382169604132) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 8043735265026314502172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194036617376) (lf 9150566947541339553850) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108013067185963206) (lf 936849886690279432) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 3020136461) (lf 1105931) (lf 936856486981271620) (lf 3020136461)) (node (lf 12550758563) (lf 126456722931776) (lf 12550758563) (lf 12550758563)) (node (lf 12101532530700077006856) (lf 1035953265466703958) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 958549) (lf 972865489837752332) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 116553870114827) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1026915279751938092) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650685304852) (lf 134702523662358) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 1117012562409111563) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221082) (lf 1117018059967332404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612319) (lf 1103496271069052996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1044936279760633894) (lf 1089541)) (node (lf 12013838499) (lf 9372062967922403770396) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 16712016101) (lf 8191246156226359771144) (lf 16712016101) (lf 16712016101))) (node (node (lf 647215) (lf 1035913685262712860) (lf 114361558220880) (lf 647215)) (node (lf 11068532859376786243596) (lf 14630469718) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436383245) (lf 1103469878763061256) (lf 5436383245) (lf 5436383245)) (node (lf 17114800375) (lf 7453250294686092181516) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537312403) (lf 1026920777309929483) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461588500) (lf 9371972904725949218860) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834291348) (lf 1103489671583268896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 118759605043220) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 954863182198407222) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 1103503968455868496) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 828753601639006240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 999890384124100646) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 589876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125357547602052) (lf 1035944469373550664) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503584176538181550126) (lf 6493920523659648335884) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7600842271574581133446) (lf 14228185172) (lf 999917877283504190) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 94562832252972) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 666609718919331852) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933528) (lf 972881982512414732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282224791) (lf 105558888153099) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 1116994970222805044) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844702937114) (lf 936838890701586468) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227927) (lf 972865490508840982) (lf 3227927) (lf 3227927))) (node (node (lf 8117288054694580748428) (lf 981870486713958428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200686117023) (lf 9150566945342316298294) (lf 140200686117023) (lf 140200686117023)) (node (lf 59930430971941) (lf 828743704423596040) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 8560172043696106668064) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989884648439812) (lf 3187075) (lf 7305766433879904206896) (lf 1188989884648439812)) (node (lf 127005875298467) (lf 136351656640566) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 1144040757645852744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 6125012663782550487052) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 16644104312) (lf 8560226107782356140102) (lf 10805715081)) (node (lf 35737416622125) (lf 7822257251347178405932) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 1103509461450686476) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 8191291194421656813580) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563844233) (lf 139647037456456) (lf 14563844233) (lf 14563844233)) (node (lf 16711688377) (lf 139646433034292) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 134702926594110) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 972881983183503382) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 8412553052910864777244) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 102260353335354) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 972865489569316872) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 7305703376888051138596) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1044953871812460580) (lf 1335429)) (node (lf 10805813393) (lf 981870486714236956) (lf 10805813393) (lf 10805813393)) (node (lf 5033730115) (lf 9371981919621785370682) (lf 5033730115) (lf 5033730115)) (node (lf 1108013067185733798) (lf 7231979435594699227144) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 6346382602072256233604) (lf 774704906874748956) (lf 107764488454212) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 704584) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500754599946) (lf 1144050653250650198) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007253) (lf 6272640659568023879692) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 126452897726516) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 8043735273822407524396) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530437) (lf 1103469879971020826) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1144039658134208523) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 837769591081353270) (lf 12953559227) (lf 12953559227)) (node (lf 1144036915530023070) (lf 1103503967650562116) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457325) (lf 7453250302382673575962) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 8191210143922015158310) (lf 4630585349)) (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1116998268757917760) (lf 1613893) (lf 1613893)) (node (lf 1851562) (lf 8191291192222633558024) (lf 1851562) (lf 1851562))) (node (node (lf 1302673) (lf 11543085067) (lf 1044957171689521246) (lf 1302673)) (node (lf 103915460059301) (lf 17046683734) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495254455284219916) (lf 134702523547656) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 17114783927) (lf 972874285930905612) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295474325) (lf 102263641669690) (lf 14295474325) (lf 14295474325)) (node (lf 65424633159703) (lf 100060390408244) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 1103503965234642976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 774704902646890524) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823216705591) (lf 1035927976699035702) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 14496522350) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 828759099197227040) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3391859) (lf 936849888971980842) (lf 73735)) (node (lf 125355869642914) (lf 15301640244) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 125351037157448) (lf 1630279) (lf 1630279)) (node (lf 1900720) (lf 7305577262904345001996) (lf 1900720) (lf 1900720))) (node (node (lf 3288473613) (lf 1106006) (lf 972886384317087812) (lf 3288473613)) (node (lf 4228243499) (lf 1026915279751774252) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 720652914447876108) (lf 14966989007) (lf 14966989007)) (node (lf 1121530463204868280) (lf 972885281047347212) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12416376981) (lf 1035933476472012864) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 105558888153140) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 1103509463061299236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 7674584207470803320854) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615890572) (lf 1144000075715215388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200551866543) (lf 9150620988537844842550) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 972858892499451912) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 8191246169420499304480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3416479) (lf 972886382974910512) (lf 1138699)) (node (lf 1035927981531652230) (lf 116560715481146) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 1035944469373567060) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 7231817308207136849932) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 819749693805658123) (lf 118760544256070) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 8486340038001930223660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 134702523645972) (lf 5839151171) (lf 5839151171)) (node (lf 140204310257855) (lf 1044953870201847820) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14564139169) (lf 1026937269984591879) (lf 14564139169) (lf 14564139169)) (node (lf 11585104751532957909034) (lf 1117009263874179124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 108864000188486) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7674737329858134196246) (lf 3227941) (lf 3227941))) (node (node (lf 10671579287) (lf 864776896133988380) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 1116994970222919738) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365639) (lf 828753600028393480) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391821) (lf 891813892295540772) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 1044936279626416164) (lf 548869)) (node (lf 14966841503) (lf 85767678918684) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 9150539925943575281722) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 7231889363602151653384) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 3359103) (lf 891817192172601406) (lf 1155211)) (node (lf 10994466657705893576714) (lf 136351925076026) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259986953) (lf 9371927890719907987540) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 8191048000041778364428) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 118761215344720) (lf 1812111379)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1103496267847827476) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 6125012668180596998164) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 972878684649324680) (lf 119852807929867) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559963) (lf 136347495612468) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604055) (lf 1103496270666399806) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 1044953870872936470) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3539291) (lf 855785095410728998) (lf 1204363)) (node (lf 1335331) (lf 8412697168098940895260) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 1026926274868215872) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500755017) (lf 7674728314962298044424) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139275) (lf 864776894657298443) (lf 1044943977549987910) (lf 139275)) (node (lf 59926672416805) (lf 17046683720) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436432453) (lf 9372063008604333998182) (lf 5436432453) (lf 5436432453)) (node (lf 8121147447) (lf 7674593209172499939340) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 864791188308672523) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 1026915279752052780) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 134704671178778) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 100066027552796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 9150422830154240180278) (lf 12684992669) (lf 12684992669)) (node (lf 23623090208) (lf 118760544362566) (lf 23623090208) (lf 23623090208)) (node (lf 3309873) (lf 909828290133966874) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 29140078338083) (lf 125355869110316) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778593349) (lf 8486529200181396406336) (lf 6778593349) (lf 6778593349)) (node (lf 7315693613) (lf 118756383506440) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 12214255627) (lf 972885284402790462) (lf 1695883)) (node (lf 846773498580123812) (lf 126459138850916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 1103496267042521096) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583272) (lf 936849886958714892) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832446984211) (lf 1026922976333217799) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503480342) (lf 1116992771199516724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885013) (lf 134702523777060) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 8191246162823429537812) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 9150359765465805717532) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 8486457137089800208438) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859747) (lf 5903588682303826657288) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 936849888300892192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3375481) (lf 882806693846089776) (lf 1237127)) (node (lf 30239724199971) (lf 105565330604086) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687883331) (lf 1035947767908483144) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 8559955859918876213260) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 15301640203) (lf 8560226106682844512324) (lf 3288604689)) (node (lf 11879702699) (lf 819749695013699628) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 101164466003980) (lf 5436465225) (lf 5436465225)) (node (lf 958573) (lf 8191246158425383026700) (lf 958573) (lf 958573))) (node (node (lf 12416376969) (lf 119852807815179) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 1144019866924613684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 1103490771497566246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 8412535038512355262492) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751548590) (lf 864793388808405050) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 128108474425509) (lf 5903651732698609958920) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 999917875270238240) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 8560145024297365651492) (lf 286739)) (node (lf 35736342732817) (lf 1116978477548503068) (lf 35736342732817) (lf 35736342732817)) (node (lf 869299194305118384) (lf 1116994970223034426) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608413863) (lf 882806691161735176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3506559) (lf 104465953570878) (lf 1155085)) (node (lf 11611234467) (lf 12885606464) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874249) (lf 9372062998708729348180) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108019663920054450) (lf 7231844329804901122060) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570224147) (lf 105557411659787) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 954857684640268332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1103509461987557396) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 7674539170375017906196) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 139647037456470) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 1117012562409111604) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 1103490773510832196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7305631313796454940698) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3440993) (lf 936849888703545382) (lf 1597587)) (node (lf 3422871587) (lf 8486529180390187106332) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 954868679890862144) (lf 15235326147) (lf 15235326147)) (node (lf 15638257893) (lf 882780301137838088) (lf 15638257893) (lf 15638257893))) (node (node (lf 253963) (lf 85767678558219) (lf 118761215950928) (lf 253963)) (node (lf 11068532859376786292772) (lf 126458065109076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5033730061) (lf 1103463281693196296) (lf 5033730061) (lf 5033730061)) (node (lf 7986798679) (lf 747674511339733004) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 100064618528822) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461703204) (lf 8486484153190006341676) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003002018649834406036) (lf 134702523744288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 882806691967041556) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 8412580088802280210486) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 118760812798026) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 828752502127362080) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 8560226090190170095654) (lf 10000375941)) (node (lf 55528894341157) (lf 12214255668) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 116554004594760) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648386740300070958) (lf 6051198665889813790732) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1433759) (lf 589831) (lf 8191246185913173721150) (lf 1433759)) (node (lf 846773498580074636) (lf 139653412798566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 134699302109192) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 7231979437793722482700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777044239291965446) (lf 1144016568389681163) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091735) (lf 981886979388424244) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 891802894427799588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 999917874464931860) (lf 3293461) (lf 3293461))) (node (node (lf 103914386137229) (lf 864776894657495068) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691372703) (lf 1116992771199778870) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520133) (lf 972854494452875272) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309887) (lf 7305793446681575456800) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1188959098322862084) (lf 3473785) (lf 1044936280431722544) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 119858981978166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 1117018059967332424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007699) (lf 972859992279531532) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 15435874315) (lf 118760410038340) (lf 10805715085)) (node (lf 12819226795) (lf 9371765739143089799212) (lf 12819226795) (lf 12819226795)) (node (lf 5436416017) (lf 134704671064076) (lf 5436416017) (lf 5436416017)) (node (lf 1810621) (lf 8560199054298754662412) (lf 1810621) (lf 1810621))) (node (node (lf 12416458901) (lf 136347495497735) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 125351037042740) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867162) (lf 134701315375142) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 936849887629803542) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 837755297430192156) (lf 4228112407) (lf 4228112407)) (node (lf 9371806279240076607646) (lf 9150449853951027707962) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1099005867797004452) (lf 7231844327605877866504) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408201) (lf 828755800930730020) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 972891879727824932) (lf 1106053)) (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 869298094524989600) (lf 9371927876426256826426) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108013067185963174) (lf 118759604944904) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 80999653353768227677749252) (lf 9060401163) (lf 118760410644548) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 136352327729216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1144039658134208598) (lf 1663051) (lf 1663051)) (node (lf 958517) (lf 720652913575460876) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 5771788299) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1035922479140896812) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 1103489670912180246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3285391) (lf 828750302298767380) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 1144039658134208564) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 139652943790286) (lf 936856482887630916) (lf 139652943790286) (lf 139652943790286)) (node (lf 3326251) (lf 828753601236353050) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3375461) (lf 101166210727974) (lf 872488965)) (node (lf 15235063971) (lf 11543150636) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 9371900858127027437632) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093924) (lf 8560181037701221892104) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 122060287705182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 15301640278) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315529741) (lf 1103472077786349576) (lf 7315529741) (lf 7315529741)) (node (lf 16712130791) (lf 8191120057635816423436) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 1035927978913873974) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 9371981911925203976236) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1103492970118201376) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 999900282278887444) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635348) (lf 126454307012636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956079) (lf 100061330079798) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024035) (lf 134704133947472) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 7674593220167616217120) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 828759099868315690) (lf 13221666949)) (node (lf 125905692565667) (lf 14227767348) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1117009263874179144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538181550126) (lf 828743704692031500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187857) (lf 14227767307) (lf 1044953873557291070) (lf 1187857)) (node (lf 4228259887) (lf 954857684640104492) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1103464381473275916) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933496) (lf 8191210129628363997196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 100615985488019) (lf 981890277923356683) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 1144016568389681204) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388194831515674) (lf 134704671260708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277079) (lf 8560009908611962896406) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615939732) (lf 1026906483658752028) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911309487) (lf 9371927874227233570870) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 7231790284410349322248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 882793495277371424) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989885118226438) (lf 3219847) (lf 7674728336952530599984) (lf 1188989885118226438)) (node (lf 819750800901554310) (lf 139650191573046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126457193447558) (lf 1144050653250650184) (lf 126457193447558) (lf 126457193447558)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 16643981323) (lf 936857581526843462) (lf 11879456905)) (node (lf 35737416605713) (lf 837764094462738476) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 134699570544652) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 8560226075896518934540) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139157) (lf 139646433034251) (lf 14564139157) (lf 14564139157)) (node (lf 136352328261814) (lf 116554004594740) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 134703329247300) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 7305793441184017317910) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 8486340029205837201436) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 981886979388538938) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 8560009900915381501960) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 7674638258362913259556) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 118758262554660) (lf 1597573)) (node (lf 12953329821) (lf 1026906483659030556) (lf 12953329821) (lf 12953329821)) (node (lf 5570601027) (lf 9372062984415078187066) (lf 5570601027) (lf 5570601027)) (node (lf 1108012517094375590) (lf 7305766411889671651336) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 702640716170477700) (lf 774704900767711243) (lf 909835988728627270) (lf 702640716170477700)) (node (lf 59926672416811) (lf 14630469704) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198019) (lf 8486529214475047567450) (lf 13893198019) (lf 13893198019)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 136347495333899) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 8412670155297269645356) (lf 3959840787) (lf 3959840787)) (node (lf 121510330785989) (lf 101165405528090) (lf 121510330785989) (lf 121510330785989)) (node (lf 3449251) (lf 972865490374623252) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 1144040758250029158) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 7822257256844736544822) (lf 12685107373) (lf 12685107373)) (node (lf 139652943691934) (lf 1103509465208782916) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522861) (lf 765696606430642202) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 8560145025396877279270) (lf 1409392645)) (node (lf 12013887651) (lf 11543314476) (lf 12013887651) (lf 12013887651)) (node (lf 4899512387) (lf 1144019866924793920) (lf 4899512387) (lf 4899512387)) (node (lf 1654954) (lf 8560226073697495678984) (lf 1654954) (lf 1654954))) (node (node (lf 1433745) (lf 1105972) (lf 122058139615326) (lf 1433745)) (node (lf 95119232770189) (lf 125358956118106) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254454881517580) (lf 101164197568520) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16577781943) (lf 855785093665898508) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 102259413696523) (lf 14295408773) (lf 14295408773)) (node (lf 11437260579116744491030) (lf 100061329932340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248672278) (lf 1103509462792863776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 7822194192156302082076) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 1116992771199664182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 1103509466953613406) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 972874287273082912) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3424627) (lf 999900283755282474) (lf 188423)) (node (lf 1026915284114751620) (lf 15435874356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 126450683002952) (lf 47833655337027) (lf 47833655337027)) (node (lf 1704112) (lf 7453151215494289850380) (lf 1704112) (lf 1704112))) (node (node (lf 5435957261) (lf 704523) (lf 8191246189211708604484) (lf 5435957261)) (node (lf 7449468971) (lf 1035922479140732972) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 8191237151226128269324) (lf 1040507) (lf 1040507))) (node (node (lf 14563860629) (lf 1116998268757737483) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322663) (lf 981890277923356724) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733439179) (lf 134701181157412) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195163) (lf 972867689532129302) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 6863008536317934354460) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 9371981917422762115126) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678058756990325784612) (lf 7231799291609604079624) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 8560181050895361425440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3441021) (lf 972891880533131312) (lf 106507)) (node (lf 8486322024707295297670) (lf 12482953274) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1117009263874195540) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 837764092583575563) (lf 8560289158177139441734) (lf 14027202705)) (node (lf 1369129474381430800) (lf 9150422824656682041388) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839151123) (lf 101165002874900) (lf 5839151123) (lf 5839151123)) (node (lf 17114775774) (lf 999876090472939532) (lf 17114775774) (lf 17114775774))) (node (node (lf 14564139145) (lf 1026937269984591883) (lf 14564139145) (lf 14564139145)) (node (lf 11585104751532957909018) (lf 1144030862041055284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376087639) (lf 134704134553680) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 972886381230080022) (lf 3309861) (lf 3309861))) (node (node (lf 12819095707) (lf 8412580074508629049372) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 1144016568389795898) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365607) (lf 7231871349203642138632) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440973) (lf 909828290805055524) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p38183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a261d88a64a50f017401d806ea50b0c2420952838e561e92940c0e105aa1e2293fc05d007a1234038527d87e60bfa8f8c6f50ca91e2602e921710521e24136800f000a47c290bc05d0e5e1d6490b5205a40a09c23e6c8530f9949ee14c830ea4f304340f4808306f60cec0c8926524ef482c3b051f7802a02dc8fb870c8f2b20a43ca47ed8fa61fb293ac051057e49ce119825aa4e31cfc05b51f986f602dc8fc81908e9700e402e80e1035e01c43a58130a4df03c4187526da4620852935c309059548061189200a4d3017406c809700e2499e3958736a4cb04340a5526389f615fc2a951df80d2477a930c1ff24bf0bac1f5428581060a12925c691249549761d883f48f8321f43e0525b80ba03840f18215029649669058776a4af214c3c9447380d6136c21484728e771e54414873aa4ab03c4161830ea437021c07882c32435494e43587d8a4a30ba413b46c78d8e493e374886910fa21ea390c721101d477e17491dea49b45d42d3524b8d421b1a924c88b103f21f440f486b90da21aa923c745016d491640d8833111d202643e8808a3631a5c18a83308f7f0fd48d887be8df71aac2c386faa4870c54197524183fe0fba91fc623224548f618d83bd06fd221e4448887238d1d2e3a588770e5148ee348831506fe1efc44488670d8d1c76076871ca45b1a5c18a922ca47301843a18787016e192c1395237850e48d605b91f70f1d1e3643a878ca46708b430082728f0b21943c252318eee1cae432872aa44b0184912522f80be02dc9048150a45b0cbc8ce837ea45722243df522981a20fba909c697065e471436340a1810e028239ad2130e69489e3c79213a4260bea912c03900dd488e43b8734a3cb479417d51278cf21ba4893885aa4431c9437d521b80a20272903c8770f1d481690387848f03018490d471d810e011c04e471b8fda02dc38e87468e171e043c4870b0e361c9c3f592048fcf1d0405b4713816e1cf43a0870b0e261c9c3f39205a40a01ca90fc8650fcd48763c488290fd5486e116826ea433108429d846ea42f01bc001814aa42b012c89e521390ee1e8a908c08d241f136406a520da41202da38bc717016d482e4328754a4131d54903c8650e811c5e38b87428f4f1c6c3d35205800e11aa3a8c8750ea11c3e02f870ea407017c01d80e123c701bc05b91e30e4d48061788069069a09da3abc8530ec51c5e38b8757029547fe043809ea3db47b43c051fd83d2052a8fdc8750f011d7e43b875e8fc721d43f151f98ebe47de43b873e834f02240d351f5817a0c3a387c10d016e1cfc3a0870f0e261d7c3aa81930afe05328f9c75710a61e1a8f8c14b00de47be3a891ed90ea1c9a8f5c8770e9547a638d878884cb1e2405b871b0e89097612e801d04c906ae04481190355479e17c91e5816e1e848f1c8750e79478605e80bf07dd477e1188276a3bb1a9459551db80d610a423b51d9803e475e018825aa3ab013489c51d38df21c96443872510f321e4374511d811206aa1f4c6a122390f9e1f480cf07cd1ef606883ea8e471c8c3de519da33a1efa8e8c23b047a1a3a8e7c6b5239b151c8e5c69906ea1b62390c72110e1472635186270d89471e35091a0a31f463c3df51c590d21eae43e87aa8e3f21ac38f87d907e9470e17983f4a38303f411251bf8d5e119429e51bd89ca197a8ddc69906e61b628dcc0d30b3d469e37485a9234e21ea8dbc6b90d320dc436c51b5a352169a8c6c699231946ce8a78032a3631c943ea51af8d5a1bea8d6c7d50f6b22243da51ab8b4a46a640491a790fa20b28d2c21107ed468e10e813d03ad468636f86fa8f5b1eb41fb871f0fb1467e443919d91121ea28cdc33122a31ba48a887ac8d931a44364519989d6169242fc85f0cf1465e3b5880b90da202a40ec81d11121d9a8cac6b50e01464e4039191911220728c7c88910cd463631986d4a31703ec18751898e3e1ee41a151878aa6461633c882110da217a8c1c53d100e204e4448812a30321b43d6517f861a0c1406a517d874a1bc28bdc2ef052d45e636291778b4a45d6435886d105d17b634d85eca2e71ab41da8340a2e31a5427a8512a2df006c0178452a2db3b741529078a2d708d41198398a2d30f2c1ca513b886244ea8b3ce3b090638ca8b2c2fb0f0221d43d05163873e0e628b0c0bd018216628afc3a30de145760358472a2b71fa48acc8530ead455e303860b0d1d031e06380cd0065455634985e322a71ba441d915190da21fa8a7c235046e1a3a8a6c06b09be11ca8a5c6b50b2d45260fd8598a28f00bc0a151458b0616a28a1c0bb0192089236ec6990db9450634c86b50db144fe067822480f7019407b807aa27b019403d513b811a137c2525133811a10ac899459b89b611d6035842908e9165e2cd80d10b2d44e603280f900f544de0fd84dd0b3944d603284db08e944ce26c84a4a263136c239512f8dd20fd443d887d0fad44b61d386f0a2571544894c6e9103a449e4448878a24b08e414b51238d221b1c2ee8869107321f441c51218dc21924157c2af223f1ba43ce88591101447636386f92237219c88cc889110d445e09081a4a22b1a4435386c8a22714142838032a1b31a44364866b065d433e371831b075a0df281ed0d9219e180481e511184720bb413f510f8dc215fc27d8550a21b13ac88546c58d221b12885c4650921) (ReplayFast.packedGroup 6 0x3bba989c45500620982988c7490ee604c410a930f865e1eac3eb83f4a61b05348ac8714a617136c27853098c6a0972983c42922b94c162148452a60700c422a53018d321bc297fc53b02a14bf68b5825aa5f7053493b8192a5f3008c12d52f786f20f9297ac5f508f54bce02891fea5e3106c23552ef89b611ea976c04723fd072e0e5809ca5d7454c2f052e981de0282913c22d05a6489a973c5eb08ad4b9626e84f0a5c703cc27852e1903619e2966c051257b03cc8ff52af821a078439b87330e72482c3ae87790296064410a833725470de41f883e4a53f025c39b872b00dd4a4e07980a0a51b1ba4940c7dd07ed49f6217842d0d1d49a603791ef23f949960e581cd0de148f6169829b0456489e91382868efb1df43c8523b90f648e641885a4a46703f4278522d89721cd6401887a86d713dc222851283931cd404b409f809e072404f436386c61a1c1b5521da43a11aa3a0c0690e8147c626b91f0816f07c405b470f83da1c3a132c06104c948160309204a4431b7c91052198d4e48ea901c2e32471451e02b91468e37133438d470b80c61c2a8d7c1e32405222616e9264910b0b5c93e4883810a4aba440c2e1254521fe031923290fb133c90c474b820e1d2a43bc07f24d10fa636f83e890eb078c966486d80d64af2432c1e32525218e0f1928090bf131c94f48598dc648b242bc6e32479215636f91ae80df0174037407580ba01d2038c05d00e101de02e80768aab1b842aa45518dc215422efc6930bbd178634985e0832302040c8426d80c209b2143c083050d064e0408192832f02040cb446b80c611aa04bc07f012d11a6031846888df018c237446d80c611b20cac081032909ce030827284df0184137427180c209c20a8c05f02a1053602f814c829f017c0a7414b80be052a199c69706650cc634b8330866b1a5c19a45198d2a146228bc6950a2d145634a8514865f1a5c197428981060a2224ec08509391bde36f86f686fb1b8c1be45578dc2155a2a9c6e10aa50e0e371838287031b8c1c0437f8dc60dfa365c6910d95144e34a85128df31b7c37c45e38d26178a2edc6930bb5177634985dc90a721b442f481790da205a3f8c86d0fe11ee643687b8907721b441d484d90fa218a3fec87d0ff91e6643e87988ed321f43b4471190ca1c42424c86510911df6432877c8e9b21943a6483390ea4a32384c8750e111fde43a884c8fbf21d43fb47dd8fbe1f723e4c7df0f911ece3ef87b28f3f1f7c3cf47718fbe1dc2418c833106120964198824903720cc40d480f9066203a401c83310051fd641987f48edf20cc3b7442790b2109a422c8591089200642c88008fe721643f9483d90b220f238cc8890e311f4e3e98856905320a442a484b9052212a3bfc8290efd1de642987788e1b21dc386477b90ee1dea374c8850dd121ee44186e890c721ec374486191021ba242dc87f0dd119e643186788fc3218433c471990b619e2213c7e1084d005638c80148e2b1c5400a47118e220052386c70d00291c263848014a4db038402e926ca5bf01740f080e3007206bc93651fd821a017c8fe51a38af2468a96cc1e125b14ac626d92b0a4a301a492852438d2e490a931c6e124c51bee36f86faa2f7022c8bd513180d644c2252c08d0949029604380a48bdf1a6c2f7427780d209da13fc06904fd09ee034827a84f301a413c427d80d209f214bc08b052d449604591248dab1a6436a452f8d3a14ba0acc06702b10276043809c8147021c05145f38d3617ca2f8c69b0be114d634e85348a631a74298452d8d3a14b2299c69d0a651b5e34c86d68db71a6436d46d98d321b6288bc089222d069604481a4834702240d141a9811206a223bc06b08ed11e60358478a31b1adc8c6514d8862453296ec04b00f54b6e07c9214a22301a4888526da4da01ba96cc081020e06bc0c852d78b8a00ca96ac7af0f3b21643ce522581c648920eac3a3058d074e0ea86ef03a5499604181eb06f64b540c85259808e03b489e478f83d61d5492c82148eab07ac030833b24c9027e04380ef013d1cfe2f58454816f1e443c7886510ee1d5439f80b7029911ee035847a8b1f482c3e540b78b1e02da96ac7630511495e0fd859e8ec7495c3b152d3a42e1f3e41487cea5a31bbc20752cf8b0e2c923fdc7d30ff51d7643a875ca59b04140a552cb805e1162964c08904024aea963c1f701a94b161188260a587054c09152c1817a03042d05235a46a0a2295fc4dd0cbd1d0e3a180b6a4f3018493c52bd81fe136c06a52bb81fe27b626e80d493bf277c1da89eca51f087c20b474180ba02dc02e874110ca1d54947814aa5730a6417d52b787e6085295ac7e30e4d1c6e02e80850e364a72959c75f0fc94ac6034860f08f14abe210849ca40b481405b52ad8fca1fe643b87f88e7b022c17380d480e7017405b873d10ea1c9c039800504c94aae18580d4a553016422a5209816e48240a652a780d20ba406a52a383d60204951529780ba4a5a952c33b0f114a8e086833b245d1d1605b87451052215432a52a18e561e4294ec4c500ba108494e529f80ba4a76242846aa5334a6405b529b81e60b3a94cc7410e5601ca94bc00700e11d1e3a380b6a52b1bd41e1529380ba0532948c62f04c14a3e19b82768e27121c02e8712a51b1cf405b528b8c5e0972132c26504dd217643e885d0cf1)) (q (ReplayFast.packedGroup 6 0x52fa9a8d35100e153ae34893a6a0c34184765829d20dd53a62539028a9cf1aec38054e5854a3ac2a71c5990dfd538635b86d6a9bf51542d346798cf253764078512a9b70e94a6cc69d26a9535e2cc87049e2f023404593209e133c5c78481b11cad535643487ab2361534e19894d18f6621cc36454cf8bba533641e87aea9970c4c19854c9810e02242bc813d03b5126e41492468933126424d91f6a82350443745151a2a2490aa63c869298b1eac92154c389ee1452a60c08d011215d49bc54bf843e074aa5ec51529770cc4a5cc7b310214de62818572a4d749ac9bc54b7810e022c16653798746021c00c808b0052457c9bc82cca96b218441e85daa70f13349c354b3803200a413054a9868652a4362526b8dde021c045926aa9631b8c42654af811a022c31f54ab8d4e52aa8c4d189111952b6a548342a93b1ecca4e54ab86861b24a54c72310e5529e18a919aa94b160c2a954a3843e1042741c1b5035e3a0aa50c85311194f4e9e9885aa93f5004289549d90e61b12a4dc1b31d295266176823904f1525e24694958bae2a82a49d1ef029552461749482a91f2ab42238a9aa91b199c339853c85571a5c3d5884d05560cd2a45c87924560df2a44c23f04821a3aa43d10f0afe207c41685a6a90b020c1699246a90708c413c5481a5260e9c8ff547f899a108423792ad093951f603082290e1151ee07d840d061d51e626884210c0211baa3bc60108d951d604284cf106551ce17081f30fcd51c687585a31fa551be07882bb014151b60ff838f034551ae07d81f901a951a607d946783f60352a32c2e7056e518e1198296a8c307e4175840707c9221e4438866a8bf514c06a80890731517625584a71cb54db69b68468a8b749242a95459894a190a1a3c0fd01de398219fc33f0cd60d1a39dc22d012e1cec142419183d204340c8545785d60f92933c29d244a499c04b5455906221eaa29c08b05de0352a28c105021a392aa27c11f223951363868728a413017c904527783d2064493b814ca5434a84142544b845a0a12a24c0590bd60982a23c0590065511635f868ea8870b4c115829b050d510626a85f708d550fe06980c104f250f600e913ca87707f408c8158a827137ca09520d83c648340a7543983fe0e3c17783e4a86f0e3c8bd5435a3021f62a19c3c506420e4aa18c3bd222a50be88d91a0a85b105c10182eb07dd50ae2fe853ca7370eac9cd54298b5e1772a13c4f50a29507e27a941ea84b161c37d94238b4e5086418888ea83f1bec28a880b1119507635c86350dad506e08981a2a8330eac37d54178ed220b29fcc64527f1505617783eca82710c423d54118ee206ea22dc69922591146228801f08b5503e02c845aa81b014ca05c42b08a5502636a86830bdd501e31a93b2a80b2044a01c3130f660cbaa00c80f10f54ffe2c185a6a7fb15d4281852ea7f7202441c85db0ce6144a9fcc44b097d4fde2818532a7eb0ec41c053f38d361bc29f8c19f03b54fbe2c385a6a7db0c4c1da8342885b1a242f785ed00b210b422953eb8f8646048d853e98522458a9ebd3d70a294f9e1d086f0a7cb16ec31d53e38d021bc29f0c3ab07294f6e2bb93daa7bf20242c393dd905a16929edc19f0add4f662c18554a7af203c9eac8710d914f4e4058514a7a319dc1c153cf8d421b229e6c2ef07d54f2e43486c8a79316fc2de8032a5570c0c95553c7873e1bc29e2d25307ed4f0e09e852ea78304b40dd4805900a1e7c15953bf87560fda9ded22b0ecd4eee33e863ca7730a4431e53b78ed61dc443593b58dd2199436453b38b7617ba9d8c879062a48ac1c153af85220e4a9d6c3cb0e014eae184865ea7530c541c153a7a49e1b229d2c6fd07294e8e040807f274308440dc539fa4c64e769cc8820a737082c208539990d61b229cbc4f70aad4906177838f24814e5603087eb243e47a49c9c7e7001609ba9c8c08509a220ca9c7c08701de03529c6c01b04b51dd610a8775012d4e2e02991fea713015413053878842121c9b7538589c607d42b38598a70707ec07e89eca703017c29d887d22b605429bfc03f00be036c9be88750ea21cca9bec1b5012d4dee16b83f3077d4de634d8260a6ef00f4071848d00e14dd62e0863aa6e70b5c1f992470f9e0efa9b8c03d09024dbe235936da56a01c2770cef10c023b829b5c1fd0232068a9b4c5f70ca14d9e07b9365809a44f29b1c68f229e00cc2de8262a6c307bc19d814aa6bf068c0d381210ad94d7602980a0a5af171c96b535b8a9616629acc4dd0b3d4d5e16286f0a6ab15e437853538d7a1bfa21ac43508661a3a8fcc08305ba47e291ac08305ba0dec91a5351a3da09ba3aac33b0eaa47cc136534f839a47fa205c40b0de14d3642988210aa14d2e17580fb080e0c3a8b5d16b04c14d26114928723da09b29a3c06704060352204c4090de14d1620183e4a68716ec2f652c780ce4b1a9a0c2df0fcd4cfe06984f0a67b005c8ff533b840e0f9299cc04f23fd4cce078805126654cde1f6832107310f261e480d4a66b0bac10392baa6670b0c050477d84560a1c3be8254a6631704320532f883611a2996c7d30f154cae0888158a65301642294775a4461dd2993d27d08ad4c961b083590d1d4c8e2718478a64316ec320531f88524c76271915ca6370c541be531990c2200425f5317866e0f9298acee10bf6) (q (ReplayFast.packedGroup 6 0x1c9c001806e9bbb01ac6ee8f45090a3d2a6eec0651bb956262428f8311bb14ec46e557380d655cc8518485215d561e86e848d21f55616240848721d9560e6d1848b1b1d56060328df50b4638eaabfc485090e4412abec22d04c955ee12a85c908a955e6a6685e28f030b6c3c055778502433aabac887249555ce0328e16aae30e7c0d1556f854a4792ab5c2f30cb9558e3c2826eaabb1ad436a5559804a005c34e869b08ad53560cf94d186420e52a40d4d123614dc67e384851f893f467e784851fa14dbe3358330a67b21a43d594caa61f0cec865442580d601a48244423a1e2123c87d433da9021bc219cc60105c61f9c90f846f00221094211922f067a0ce4362871910cd441e35d85c10c3d187606680bb00ca13ac30e910709e2376a973c47f1c4d48362dc85eea20f033405d861d09e2441a884c7f510e1441e27580651c76019427581771c291fe63fc8782a1ff16bc2ed4f4985c24a9247ac8a911e91876883861d21fe13ac06680bb00d63d240bb84f121e13d26243861d21fe13ac06680bb02ee13c4882461d89d6033405d91070c3a121c2788f4c9e8f1eac19a461da20e22a406680c900d63d1c7a4861d11da23942cf461d8c4e23d230cc61d0d061862883c4eb0c4222a4880c8f522ee1b2a87fc4eb019a02ec87f84f11e6543fe87f817109d6033405d9100a1ff019c03290ff0311440627890aea1ff22a42a4852900d613acaaa9055a142414e2409094a0a3009400b92e6a09b04cc2878548a09717acaac4f8f81764cf2748d04b1f1e06cc748504b836a06bc73f4fed8ea2052a6f3c6a10ded376619d82e12419375e454854891cb1aec4724dd18762471a6e3c8691b8b1eac197499fa9aa1b2a4ccc9991ba6370c0d88dd0933326646e381b31bcd26660da81af1b89263e12786470bc5225e44b9208931724dc7084981802600149b748a9915213ac468496d841606024b1c3a12ac5257627a91be92a30e8c1848416929701ac4a5848509163cf24a5c06b00ca376423e8dd6926f1214245909092571ae41b886d6923b4a1c393826b10652446189930e917f106c9b848a9923a0dcc49588a9117d2316a66832e917f244436a806900ca005c011863504c22314702904d1fda196401d88bf204a414407182d9127a01ba462c9110daa18d48c6806b118a23b4135893712a21964aae894b20f9254603580651c8e1804719494b802e008c130806b01c6557480a88bf250e24f694182fa926f01ac8788601220d244606680c9122124ae454806b21f223748c688d108ca23b2494c339261d247645490b7019a032436c89118d6a167a46ac27323e6054245ac8b520a6412c2fb9054916b22d487f85f9220122d62fd8601221122a645486d31256033406480690b3e40cc454892b116a0324066859f0da601ac8528601217d22d645486d31256033406485470b3e009400b86330c6a25b44c0899908ae112484c48a98a8e22a436888d49153151cab594e1115224a449b48a992565384ab580c9019a167c065957111520fb484688b512221ac4232898a922325d41da8950916b25741da899e9153032449580cd0b3e55c42a386d70d3e1adcab7908d131622a4232899f13020ef44a585a5073a20b42088809043e509c45a812d123922a6064892b019a167c846854712ea258c1de893d0b4a0e7441684111012087ca1388a9025a24424c5c0c9019a167c034898f1316169441591190dee18042fb9052aadf0eacab9957508ca55bc4c75575aade267aab9d56f12e955c603590a4aadf1a7cab6d1a12472223aab5c6b90dad55a61da88552acf0fd4ab2c7dd1121558e2bb819f03ad55868c0882eaabf119446e555b8aee1bc2497d4b9236124ae2a3955b0a8e1ad436988d4925324a449795571255239603580690c392356035806911ba234446a84f50b4a20b44178809102e45c48df844911da239430dc5b90c35557646e846511a1556e35a86d70c6618d4012801708ae01ac46e88d111aa23b4472846508924242aacc0170046098240cc7f31031555e27a91bf0b4a204c4155555819a554e05d84f0aaa31cb43f48485252e11a2aa7c6390c294dee0f2937aaa9b0b54132470b8e1609baaa5c3212a930e7c1ca55478aee0772aa2c2292a870b8c13755418af214b2a9fc60f290554f62e08614aa7710ac25255398d7a1c02a9bc2d901ba1f9aa9ac567223954ce8e88276aa63153c0cb529583e60b9494a552f83d204340a8552d80be07c4923552b88721a3aa94c5692275549e16d8272aa4b04740ac52fb83d204340d792faaa4708b4a8fc26f2a3e1e2aa90c2870f2e547e3e986508937126c328551d889e01542f8551ba78a1b2a0e1c1c3283550ce1ce9432917f239412788beaa3301a413c802901a9545e43488390bb5461e370831b031e461aa8ac81d0371544e1ce86f0aa231aec37f550f8d461b12a86c6490971541e3229506aa17533419855098cea0ccaa5ec6690cd652f2a83c4470c52176aa82c1f928a5144633985110bc1540e31285af0c8a176c25c9501900620faa05c5ef0bda0164a0554ff8b760a3431e54fd8c920254a7dc86110021302a7cc5830aa14b2e00d92caa9ef0ed41fb54f580a60292998c08d01164cc2a79d09d1c36120485451518d2e4542a78cdfd2052120481554ef90b6460419754ed8a8e1b62a5fc0870112) (ReplayFast.packedGroup 6 0x72c162848102fa01ac0128017067256247e84339858a563c19c473b9012144a19cc2c5039610942408485090e439c36983390af2152219cc2c5039610942408485090e439c3698d931b2e01a482181e301c2053c05d805b002e47fc76d807f036a22dc365887110621694269853b067243a22f2d5591b290cf60da81af1d090b1621288dd11ea053c1628425090e1214092806700ca1b2c0c18871041620c42d542c580ca55542758e3a8397072c032955509d638520e5c425019a02ec24284870e76179407080e301b210942428481039641ac8338ebb067a3ef20e5c6590bca038406c8425090a02ec03580172ae641546bf8ec726e2563c37882c503951d3605d8025002e1154050874d0b920a643a782558efe09522f2c14f007201bc2128487090a033405d85e50e7713c485945e58e521cec7fa9555029e109424280671ede0414ab9955923d600e406480250042005c229874d0a1e149476381332b2206b48a185e51f51224e0f8877b8a76053239dc425090201a48148485212a1c9c3fb806b00ca1964a79906709aa180416c86508bcb544c0d1442580d61094aaa84eb2141109639d894b029e01ac2f28f8f20fa3e3c449814f129600e47ec81050ef610949128ee58e5247ac3a6c0bb004a005c8ff8453035a1d323bdc06b0ef65554211477b807201ac21292250e521dec82590151dca08a40128017054a55ea7ecc06b00ce3dfa19ed5590176005c9a7833c9f570a9404b4f8f82fa1cea771c1f10295224e39d894b00d655540be88929db3112486e48999132122c24690f49133436c24790e08bcb01ac09280cd017617940be84f10845179632c817d019a01ac01280171126114c22a93fd0bca129431d4893a1ba122c878478f891a363a39dc73b017601ac06684f109d63f6239dd5551db21cec4a5814f00d601a403384eb208e3df483d922505aa43c444a8dd68e9b143c099473b89d61e3c1798ed9113255544a5814f00d601a4033805b2142411c7be81050e9a1cec1f88403261e496a39dc06b11263eac7c7806900d6411c6d180c900421bc487b8577038e0b8c88e8ee306f201fc39d4f8f80d643c2449c06700d63df40928065010206441bc901303051e3e1798ed92aaa252c0a780e1024a01ac034806700ca016c449818103063e3c27590471efa3eac3a6819106f2404c1f884030f1e432a809c06700d63df403490470072032c064805b20261c9c6eb875105c255c443a501380ce01ac7be8069208e038406580c901764a1c809830f0586519414c8ee320c6025c93c92af21951d360f1810501c200e43b0875d0e561d34905928702624d8443a831326213e3e4a5814f09d6008406481a306f2224c0358069208e1cec17082db219651b4831473b80ce01ac7be8069208e038401c80170046375c943901304b60a6416182b71dc61cec8314dd783c60414070803900b61c9c3948751106647ac43281330a1e16146eb4ed9aaaa252c0a780e1019202ec035806900ce008400b81ad036a06bc76c90471efa3b8c7d581e3013a068c14c83791f1e486c15d901320c64a1c11482db25413e3e01080c903460de4033806b1efa01a4823907b20b24894952872721961e34a36944b20c53b660a781ad1296122c0da889900d63e3c76c8ceb1dca41d6ac786f0a0b301ac01082d505c20b6c83a946d20b12276352853d10364f5244cd5551fea22744a5814f09d6038401c80cb019201ac0348067208e3df47d581e3035e49b444c926907e20e8419b833b07ca432a44ec06b25f222742758ee29feb053c092806700ca060244ec14f036a252c064806b004213ac93381a3073e0e2444e8ff520c5499e034806b208e032c05d802307420e9c1d2829720c6499c187907aaae34c5c8655267836a038401c9266a5f3032405d8021002e0714ab8809c9feb0a7415086ef0dda01ac97c95971fe94be600b92f8ab2f032c05d8409061d1c36041822d0e19565637983ecab2300fc0d98132aaa704cc884c74d0ec1252e06680bb09e2019403584eb1c61187636291090925053e06680bb09e218740a7806b00ca252c7088e0f08fa38524a5c14f0c3a252a973c06b00ca37bc6f9847d1be14146035806520a2389471884891c6d41466e98e2d08fa38fa4a5d05112953d0e23e8e029e7b019c0328ddf1bbb11f46f14dd389064b9a4a5c0651296376a30ec0cd2aa6374c245861d1bba01ac85081771e853c0e19d88629ba718740a78ddd00d642440bb8f3c8c3b37740a78481090a374c0bb8481029e187403388dd1ed9374eaaa8f3e829f3774012801708a614a4ac8814f0c3a033405d806502fa13c47818dd30b46376a781c067090a23747815357819602ec2049357061d56460a78ddd0c3a01acaaa95911e86168c0be8f1aab2706fc8ff5591829e41460bb8ddc9f8f1ecc19a414faaaa37740358065029e14a46ea8f31090a3cca0a7c0651bba1874034806700b6564426995931e6638547b7902f090e07c429d90b320a205c48008fc70076038403787270fc61d440a788650012004448e846eab271874ac880651bba12146ea81710b4637b2ac8cddd0c3a01ac79890a102e2168c7e2558f804a005cac4c52508a5560635286c89bbb555430e806b2ae637740b7958121e2168c7ed558182de019cac49580ab1b1b148e28330ab17038c16a88332412)))) (q (q (ReplayFast.packedGroup 6 0x3cb479d86f51e6d4c468c08330a61f343468086f51a214be6348869516f94bb60fa80d4a5cf4604a6552af86de0d8a950c3b110b14a7e36f884d10d2492a93cc5eb0cc149de43486c4a4cf1464a5c8334836f08442d59417036d496e35a8702a46b044c0a1521b83ea089290cc5150cee0cc28fcc6e3276145a634a812d2821459e36f86a1274d456e92786caa2870ddc6c05125842224a2880c6ad286143de34893b68e7f016439f50e983d647e2870c1eb2469436e37192188397188c0e54d9381ce364a840c0e52aa141f603f9536a0f7111ca81507581d60bfa835c06128e5418e0f89380a0b313549b4475585c21d5238dc0e50e353d0e07d8f429d37139474d470d80c21c326e9c4871ba54156ac29586a0a307b4a98504f89aa51da826c2eb28d5412e0869276a03300fc9be488581ce2212441c4cd110521fe16f887e90fb018c43e4877806e21da1f4c69107d13dbe2ba8f6e9c1701647054dcd84023732809c20111b93fde1da88549feb07ec8e0487580be21d27f2c39d22d138be1008e2e912f182444b4fd985da44927e8c6010e153ef6040808327513ece2818fab827a14ca7c9c6df10c13e3e36f86e1132d3e1e12782b29f0b21ac3624f6f833e37ca7b3c23104ed3d9688f82b09ec720ec2ee4f5f8d0a1b527aec3d12a713d4e174827c9ea300b400d82609e8710341124f3d846209ea77cc68d06d13bde995818a930303cc051470b93021c2a772c22d2a4d3b6e02a8142867b0cf4a4d8f929d4f1abc35286ab194d3a6e24288989cdb1afc2dc86148847108c8b34e418846391271ccb6f18a604b45054423aafe108a6f2c0371bc938be09095349c4f03b49764e0b856e17ac703c23304bd37ce281856e9bd70804a0d4de581b24a7a6f1c1210ad644726ebc3eb26a60f926e6c4e10ad216726cbc9a3136a093c4d24d1784060fb247ac291058d225e341867d0d124744230c2e904f1109632285da83971a8c2d795170d89053e1899126819b1804aa1405b819a016c212814f00ce01a40e58f65090e3e1c2408f7b20963d7c11484851f0619647b482d5244a23d439341cb80ce01946f240cd819a016c21284610902345c0e5446180ca016c0338cb1019a10940e5d55520ea225a066c1cb00ce019402d8425029e033405d846109d613c46f1446182fa1bbc3768067007212142439555112e3e148258f5d1ea6038494387270e52488c2308f6726ae565c736829926f911868fd806700d23d8c11482d504de11846c98e6d25f23d44040810728f9364e0da8faa9a2f019caac8d1692971c9c03748f5a3f6557c137489780ce3cf424084851ef11d3623e8e3c8e9313dc289473b901220b42d5445f90d213dc39d433984525532162c71f0d95016e0a7842503960b1419c845f112e13ac02d4267a3d209ba02dc17d020a01a4032805b004a005c47a807f007e555471c8e031be6133421081e3036a036c229850f0a8e04cc3a687490ea21c241338874925351542d548f5aaaa05f40328df31b9a23d4705958f2ab24d5a47ac0651c72133404280691c06041416a88b70a7638f4ac79559019a03242cc88a90a9214742b992f90de1225e22f8339058a072c0be814f020a109409280cd017601a40328025002e555422984a50a1e14942758e031be6078c4948e0b11ea0b540738dcd014247fc1d381d70ad238f4269853b112d24a600b845f004a0b1422984eb0a4a5554aac83390396019449493571b9924a600b845f004a033416284530a1e1294aaa8339039605f4212814f00ca13ac47ac03f0a9604146f981e3036a04cc3a487510eba224c0c98e3d0ad237aa46ec569034922de0f180e72411225612d85f088bf555422f477f8d3a1a642a4445f88be197a3bac33728711d3608288330e9241322f2c1b501b61dd222fc42500ca0ce40a781cb058a55542f284d508be18040be92e703c6041400b874d1c4e03a43bf808300fe381ca378dca8eff0b8c06580c900ca016c38b8747066e0cec3e98e1d0e9f195420195948e9b10940328339029e072c162955520a2179426a845f0c021b4c6e9810508361d3429d889322b611ba3a6c42508fa44022f2ce4108fa38ba22fc06900ca3d0c6ff4339aaaa10940a78039058a072c0be83390e9a038422f85e500de12142408069112a410a2f2c0e1090212142f2805b0efe1d3c45b889526ae41da45bd28726ae3fda44ac039020a3b923a7c05b0efe120424285e5090e1d3c84082c32b2d1dfe0f180e1020a489416a87270e561d448fd886508ca118c9c9474f83c6038424084850bca041402d904b26ae41dc91282d50e4e1cac44a87e70ea2118c432445f89021214243845f0e9e3b6c8258ef68e9f121c242848100d21d3c827904b20851d3e12280e100721d3c037445f81c2121c2428039020a01a402d88b70efe413c22f9018916f038424280691d4e3a6c94387270ea247ec43284652a8a3be23bfc6d301c200e408281b500de1ca48f5904c8e9f06d403f81e301c200e4082805b0e4e1ca43968dd70ea247ac3bc82d505c221d409889290429117e03f845e8e9b1204242848700720414035806900b63f447db8fe50e9a3a4c03f80d920963ecc22fc2290e9e4a1c22f944c8e9b1d348258fb28e9b01a47db803904521d323a7c22900fe036494387270ea247eca3e814d08c202c41374339884a) (q (ReplayFast.packedGroup 6 0x475e8eb8452ad7b0dcc36b56bbad2e15caa0ac399282a0e52b5cc02d0062143217ac2f705ea1d0ab5bc0c10b3d1bde426888b0ded5ad62229170ad670c4c8cd56b1888a13ac28984b92d5f200440656ad831a074a8bbd1770d914ba60eb92e903b55aae00e803108a55aa622293d6ad4f111463a54458d3616e4a2256a5a76a1ecc19786710cd64e9aa52c4f729495a8e557862715355a8635386a3178d5a7e18986a706815a76b4683929f933dc48188e1720da3f24781908aad371a8435386a317bd468e2bc813d23464d740ed569989c239029eac5a527aa1552b4bc4e10b3d4e069c0882ead2b5a545c8857f17115a562c3858317015a4e348915aad230e541cb808b2d195a3e044808b072d3f367e690d30b464352b46c327065200cab45c2e126915a1e36486a70d4a2eb28cdc6972335571eae39686a76b21cc9da568981a61662b43c3cb0e05543639a950cace315e4b38568587424fcaac2c4f30cee561261cc5871871559eab983b52acd5616ac28532ad07091490955a189f65682b38c5472ce15a0619083db072959fe19083db072556f635395bcac2f1b84b0b567d909a59ee3eb83faacf30844b3bd66b037959d61528334ace714f440b8820a6234c44332867129a543ce9258dc5a24621a433a8dc4918b19ac4624e3da1ca43cc2408e3c9e8f04947a386caace304f429a566f824a59b62a393fcacd71a5c3b5877123021ba43388330acd35334a1456618c8e5982b33c4fb0aa159961278b2eacc70ed437d5509a3025422b30c24f2c71597e078865eacbb093c5254fab8af23eaa988c6912621596e1278a44acb31a8c3528c9a8d8f1a44363565781a20692b2acf51266d594e3458392aca34934364564fa30220ec199963f0bc159362ba85030a5a4ff4b25c42b2c93015c22a5647812a4e82988d5bd10b619ac98856458b7218bc2f65643a29a1862b20c587187958fe21e81250a6558f610894f6ac7715d4281805900aa14ca9f0c583104222349ec91c7031a4f82b1cc697280558de1da912eac6b1a6419086b90d1d58ce34b884c8e3f1c7c362563185e6197ab17c2f32b9524461da8910ac5b13ec63f562b8c8e2132a6ed4dd107d58a627a8c92ac4f093c51e562588964f5ab11c8290fd5588613b861eac3f57cc2d245cd8b9a449ab0ec7b32c29586e322844b293d58662248512a2531a54894561789ee527a9e5c31310ba4f2ab0ac66b065d51f6108947cac2719ec33e8614a66f069499b8396ac231a5ca7754bba9761462ae8d5d1107d583e00e9250ac1b18cc35b960b86ea1b5ab04c5870ded581e10593beac0b191c127923f8b5e1a8c91f560386261ac438c51c38756470aa08c8311036203c3559410ac03161c910541189ea161ca0855ff86421afc1b45353a6a6509aafec3732839527e34a949eabf7093c6e3cdc7222957e610583faabef1ac434986230d8d57d625f95010bc157ce272865aabe3014405255ef85e61982af6c24f2bd70c4c197552b886e54aa7e3cfc70dd157a631a865aabcf0e7498044398062007c21c55e5812a12faaf1c0ff061d578617991bcabbf0e840cf856f0cfe1bc2a01d4030dd157761ce8321078a0e52aedc30f2b954c6688f82b2912b025498c4439887210ac44a55d988a617c2790c3131e41575e108928cabab139425e55d385e60b1aa87c6232a1d549ea5e9526a8fb0ed4a3e43f98ee21f74108839f22c60e4c0c683ab27420fe404782f3059557464078518ab9f1ed41a04f21848a0cba789cf131e4206c473455cd8b7218bc2f755cb89b2197aae4c50b034215ba83dc4eb20f5571e3438fe4ab8b1ec43d9880f0dd219bc28b55c38c8a072aae0c3db2b7f1af438154318c6650c2adec697274d56ee2c391b5284d5006a008518ab73161ca6f5281a502224299bc1a5266d56de27b84f5192156d66e3924aab67454c2ee4dc78626371aad8c17d06d156be040807f11de52643008e74ab5b465ca1355aba3620cc41898ba2ab53189c56355a7831e282aad2c2b90cbd568e7a386c8ab4316442a8559f8d561644910559d826e4b0aacdc0d107d945d62d391750d894e663509398972b1a443498b94ab330eb49a7497580b625d24b8c05b12e1565e1089595876a4d3aac8c6a5274d563e177958983fe0faa9eec81f27b9561e016911cab0b0494198557f85e60feaabdc677065d55ce35683b50df155c610b80d4aabf06340ed55598cce1b12aaac0fd03b146768ce931aa94f1b8c34b94a6aaa30ec4925918f2635550e407883ea38b46c48e2924aaa6f44a49cb54178d76187a9cec6a1273a505aa9ac3672a6307f408c81a4aa4f1b2490cc8690f56202490c5503848a10f42f8549b9b8e1b2aa3ec7ad29954dbe426885b10d246049b786c4a8ef0634aa454738c6216e4a18546b842206f2a2ad4010a2d512e3698deca8631adc30a4f479e8e21a2a0bc4f729f15046289853d08fa1692720c6b50dfd108e2118e40a7af13dc9cb91930a25329e6518ca718ee3274232857f21f140f61da903ca6c313d49b053d5a32220aa9dbc01f04c14d5e27a9356a7633bdc0c45393a75246749214887910e1b229c0c8170a794df60969426a6e311248b8473b825a084439d94268197032c0195369828a14fa9b0c12d26af1a949eb533da67a44529a9c8110f66532a9a7d3c522293cee12c85f09e6f) (ReplayFast.packedGroup 6 0x4ecb9b576f879215dcba9979305ce0c3c0609273003e12949f257538b7617c49f2863d08560b9c252971b81820c3a1e4c3a50d364d541d2869b07921bc2b69d3e5163a5e7ab54c68b046a5b4a1e4c21f07912c76ae593e487935d3c58e83c9074a0c24165841305de25441b783ef017a0344bcd569b9ef2074a9f0c0bf01a65d4a9ead4652f253de60ff911c87933de41e4813b271b49ccbc943c98aee2c747bc974f03a6448488e80bd242a07f41e45121805a4e3258ed71d0b7615dc7bc8245074a5d3c97c9793050249cc02c80552c8a17b40e98621031a0e3c1c8841108260dbc17986590c76125c6e68b1d2d525a6c3628869103e44845c88dc717ad44869cb912116452c7658e8ac30b064f542a48efb096a43aa58ec6df0d424f3c43593e10a925dbc58e971b16253de61d2869b1ef21bc2bd5c42b00655ea621597a7ab9612927bcc21f1ef15e96348929e9ef315dcba783a52f3a3de420897710b765e4c2f8838f0c76074c21c80572bb15e8e00e80312bb13de6ba783a52f3a15dc7bc9771a7ca10e42dd97932bb2129400e80d3052d3de6ba783a52f3a16ec2f8836f2ee2104c9b393e50872114c02b81d30a923de23e8c6530fa61f42bd0c10502995dc6bc985bb0be25734ba7869b071e0e2c0e980572ee25762bcfc43909495e7618482ceaee31b0493e57438f562024bce92432ee25d0c5bf579d9812305c1b58bfeaf3713c49d55799874a4fcabcbc43709495e561d09790af2716ec31e57918af24fca649c5830b0e324ab54cc77191e5aa465147ad8f5a0cbabc7c1c70de15e36028978b8b7617c22a6c7c110ba15341bf52f98d2e4be2b8bcea72e2d5e261788278af0f161c5ae574fae9e16ec2f892750c794fb635693ecaf0b307c1d68be0af070ec41fb519fa33e490aba3c4a327c9420e7f390d507e6420ab64d6c90762435222fd74708bd58a623f8e32990b58b4b148c84994f165c6535781ae9604e4bbfc3a10336048c0b281d6aecf5d9c51f577d8c022b32a56c6a1295a4f3abbdc4eb15495d5e35f975b0d1d5cf6b9e9756aef32e6c9338c8eaeef0ec45ce57758b0e303abb9ca7715120eb454c577196fe1d245c85759a21a2d8a944d7592512299ab9ac5032e695dbe32486c6aedb30d41d88c06aed702fc05e83eaaecf5d9c52557698a92062abb3c62714915d962dd864124e617baba7d74f0d364f94a06935d018254ec9ae80bd0182140c2bc859f0ade0714378576390d221bc3e087f327ea5d865798afd221a2bdaa17c6a124960eaca17575b86465d6abafd31b2ebb463c365575b864a00cabacc3b5077a29e2468c05b11a15b4635096d0ab170184ac5575797de0ef45d9575589d616aaba9c4f10cbd5d462c185872d2a324caa88c0aa3f31a4436588711062169425484eb17fe47e45ba574f874e1a6c9f2935528195d368ea8662ae9715e48898033027214ba86ccad12d4643643a48ac4a1b3204440787b310e24364531421783ba076c10b911cae9331dc2228c8eae8f30b42228c36ae8b05d40e95743888a2dd2b96c68d06c9472634b91f897430ec41da8ba09887310cb96445f989a312c6168c37188a117c8e4574187620df2b9fc32b24f92f965f283bd17555cf61da83b1174d5b266038c152d922ff2621c58318855cee3dc888c822f045408b868eae171a84b855571864a0d9210ec21d2ae15ce68568ecb095642cab9bd11d03a55af635c96bcae6b15dc2b6519da4860ec48ce573397c62fa4b648be4ae63531c92556dbadb655cab97c7ad24855cb66218c352d9230aab95c6c10d1d5ca63699094ae3713acb8d4b5b96b22d7c5ad97278b065b22b92c09903b15c8e3528abcae43142c2b756598d8a492cb2c571f8d46326ab8ec5bb27715c6e22290e2adef0ed4b7b43c98a92060a1e3c3c707910cb61968516aaf313dcb654f79a876060a7bbd579065d377e7bc8ddf090a3dda879c24f21e55c660cf8572ae2f1aa464c5715817e02f41f6571385d60fb2b88c3b507e95c3e1278a40ae1b2234ab9516da2da4042abdc7b32af55b2eb658878ae171aac3568bceae13559437c570787ba1c02b82c57d0dfd58b627b962ca3470e840cf91a2ab231a44ac85703a2fe105aa77c69329dd5c061d594aa918b23142ee5245a48a14fab7fc6770aa55bf632396fcadeb1a4cb7a48878d42221a9ccc6fb27322232b7ec693049e216cb6fc83b23020cd419781250cea5b7c29956fb892e1542b7cc3130d5a214ab7bc583294a492442a56f5849e5a92b79d5110cba4cd432d53cb8d4e4f2ab43c8692d0d5bc635b86330dad5bbea5c8516addb0eaca2dc6ab09f61644a2d91a0add7093c52656e58af25b92b74c3130d66214a3fac7f5107d5b9ea1191a0adcb473434296d8adc70dd4a5156e18d6e18ccb5e56df887a1782940d2810df54b3e2c192ceadbb3fdcb6dd19f2bd55b6609e85470a5d30e62c18c388f3f1e7c4205435a86a0cc2b6bc4e10b3153be12794eea6f315e40cf9378a77f15f49df925aadab151caae56d38bda016412d55f98fba57e2b68c6c922361be29cfc6a5273d5b3e06884f0ad9b034ca6b51678d22459ab0fc82d2c3d4f769ee8550ad9746442a953dfa7be45c2b64c44509d646ae8d58748ac3f161cb0f56c788ca3ff2b62d2e92d87014c0ed56c1888a527a36dc3730db55afe2f785ed00b2))) (q (ReplayFast.packedGroup 6 0x108423457f3820e07840c94241852e090431d57f18232404abf7c4010de14bfe0f892feafdb03e497257eb81e613648ff801f09495f5ebeb87d69be715d46f957e98a8e45023f7c8090fdd5f9e2bb9300afcb40c419d908aa97346c4a5c9426a9031a94a4057e38b824ee2bf0c6ab23121beabefd5652f054e963438685033e4f6c1d093a4afbb041427f853eafb7067c1d08394a43b1354114921cafb3125c31d53c38af24f0abebc7c12f9d5f562d284e527555f4e0c79262afa304b4a6557cf862a0dfabe6c6452b215f2e27a853caf8f0e94aad523181c208549188070a1cf1204873517d8af245f2be0c7c106f95e8eab9973b22e55e1681597818a7640cabbcc6e3062a1c62bb7cdfd0c023842bb1c31b075a0d02bb0c3090cb94ebe1cf93aeaea3156c31d5653a7720a44b294d93807e364a83ac2d920e95c662bb9718adb315e4b6c48f5873e23d280cc0db20315c862bb9720acf71b7cbb04b958d2e2e520a7c697029d2476030891c8933021424c51f185ca47c26ecc0611bb11c5e02f8716a6e707949b940b780be02da387c0810e1d4876300921d01994db60f197a0a103122c01e807090cb4204242915910ca0044001936caceb012c8d942abacea0aa637282a9055659eab3ac84d10b61f5c8c0967507f558ae349962aa8031a54a004301860e0c0406a574f8b864572ba5d51129ce18bc99a865cae935bcca735743825a46c2b9bc05708a54f169e286c4ae6b0f541e980d4a86b50d4bc157338422169ab8fc58310a958a631e8fd90c3d415682a8e292c523912b8bc3510d1d5b260a98368ad5b1a143438122ad4f03b405056a58b7a11342f656a38be617bc2de84528197031406553638ebe1ca2841c1d328760602653c6a12e2d310e26c84f092e35a344b84be98a06141c88e4025804a15e4b5149718af2444cbc080328fab16fc12b85ee804b009431785b928164f921e4c1f522390096b51974f0faa0e9c65382cf048a0b2c045802512e20f242bb93630b760a345f493e5163a00bca05821d0cbe5b3c88e81d3024a5a948418c42ad4b5d24bbc56a38faa5a161d393f2994f1f54afc978b0faa329cafcc2b72f25329e3ea83a727e64ecc9b183c90aee1f54ba783a7059a0a04012862127ca504c21584a501a213849e68549194e310cba896c8a7ab5e1462650d983f2074a012c7d5074e00949f94b5b8b7e5e8a22fc03303365a42012c3c90aee4d8c22f978b048a43649ea85bd0bda00940158b5b210715242bb85970c420f243ea863d051a4f9414094652b96197c10e96cf279a5d44841459dad9e167286cd74310d21b2436586a321b25a9cb5153d588be4d8c2dd978b17d315dc31e93e528ca5e9a5adcb5b279e21a43d5924317d2160cb994ea7826a4b0a22fc5770faa5d3c22f9363274e0e9c2298259059e0bcc2dd93e50bde129431080d10d965cdcafc887298733a9cb8f445f879215dcba7845f279e21c4418936318724e9e21593e49873114c9f284a501a25cdc1058c390b4d4d8eb8e87d4a3f3161c91d515baf6e197a7d9c3152f592cde14d83f492eb082cb5647d5a7aa2cdcbb787d512ea5914227844d0b725f1c31e974b27c92cde9ea85bb166e3ecc2f84b378faa4f54bb7843d089e5a1459b8ad1149a140ca6085bb12ea1a6c8ad86210bde091489096a926c61a7c34886492d4a4e9c3718b56a2b7140c8ad849726425cd42b982810afa06348fc515b8d9621a43fe86910c92456c25c86e309d62ffa59bd76f27aa1f54b42844f087a16ec9c685ef0c425d8456886910d9621acbb38b36aec31b843718c16966f21bc3f98b37163644345955753889a141429947d5a7aa1f54b2295cd0b72113cbdc550da4860a6c98d47d58b764f54bb797632ea60f24bb79685152e543499082810faa292aa86c43d092e292c36f8a610d2e2a94275950cad635ac48ce550d8c9254323eac6df150e0ec4bb097c10fae1f543e0911926361bec5c357c194c20fd434b931b054e1f243745761a33a2982ba9d7530b7617c49ea8fb3aede5f041d08fb2aea70f24bb793d52ea6113c2dd97610c424a7e3488649253d5f2624b93e4aecf192442d57538b765d4cbb1c5f12d0a3ece7d996d3af265194b6957538b76113cba99761a71a17baba9d7670bd64fcc9f297530a060e849e7886f0fe610f4be485bb2ea65d84bb1577f85024c6abb1c3a1279e219c88c91c70afa18f42b78281031a5d8abb0c3b12ec15d4eba997a8ae97023414a968d22265d2cbd585292efd5f265818b09221a2c12be3c5bb0c5e4f9431e8fd92c855ac6140863ca9cb02240458398a0af5c6c32f473589d65ac425c866f0e693fbe82b94e51fdd561eac38296925319242758928af8b421484c86f521395eae04697aa9b9b16746e697c3840e0e52bdfc3b507622b8abd6c3b106fd4f569ea843927c94f569f297bf0b764f54be083a12f865eb4119863caf870e842dd95d9003a5eb2be0d76f27e55efe9ea95caaf7b02e4062830eaf77189c5675721833a5c82b8dc0d32e355ee6939863ca7ab5dbc9ea57b785ce18f2bdac5bb2b9a5ecea32863ca7ab1a6c37885bb07424f549f284392bb218f400e97b185ce0a5abd7d2330cbd5eb632f863d09e202fc14b56cf817a5b3abb7d76f0aee5b4abb2c5bb0bde5d94bcfc0590bd95e6e317865ca3eb033c8fa57378036) (q (ReplayFast.packedGroup 6 0x11ac3f49159096a47f46568cb3037e486a6bdc1530cf61a046bd588182fa3322ad8cccb0612006cc3f8153005e1a6c33d86810d321a74c6a84570c6e330423e8cc31af7332430795b099970c2c6bd8ccab0ff1a641bb8cbc9af704d4017801b0d361a7422c91ff198212d46564ccb8d360c2c00d802f0042009c34e83031996116466084a7096a331465684e1310247fa665ccb50b46332a69bc4ab036a34da1b6c67b0d0205541b64d1bb0fe2a6a687c30931aa343c68d8d7b0cfa19ec34086ed0c2a634c6cf8d8f090e3664660817f24b205a41b48d7fa93252441664d7b8d320ddcc6d8d7b1aee35fc24391d51979346e68d8d0f31aa1a6c34e8d8388a2365268dc30b2615343e33e83090532623c036848d1b76636c19b8d8302d605dc0be8d1b1a1e34fc9bf98dd19e9360ec47848d1b05636626b91aeb11f19f433d86810dda0c24c708ccd31b6623c92c98d90c2a0b34a4c8dbb02fe05a41b458e18d320c2423f98e106ee35ecc6c8cbcb1c311fc33e867b0d021bb4c708cc31b4a05fcc47925902d218541b4949905996386c6c98df195a45342578cc4b1bf19f4c6ec2bb0c79636e34c83771b05346e658848d1a356366c6a830b308636cc0bf8d7eb1ab6354244848b31af36ec666817f1b05635634d869d08a2367c2478cc11b3205fc6bb58d38d361a74228446985be194a008c01108d163468b181ff0725633e100855d034d5dde32d88a9318d30fe1da9776986f2f2c60483ad186d30466088bd1075a30fab13ca532c4e2a4ac66c6490565632e34b94fcb1935edc32e58c789ba5b3c2cf58c586e60d8ac61d3670cc538b6242847d1c59630624490f0aaa7554c0c95861a8161142a10c55b306522a6a5798611c8215f44545145a8424512c5fc08d011602241cb839b0dde1a342b9518fa22a463c8674f11867a3c42b3ec6912cf93e367c68ff6b17b0e74a7258bb8d0e1a2c30a58b9812a1302a1ac315286922663108487113123a678b88e89e1b022c044832122c53a2e0d98e8a9d233a4478658b78eae065ac5ac3bd244162ce0458089073a0e5a828c87d25664142474d33111d162c635d953c91d323c4474862511a562bead2863cb15b00c4017832ab15700cc0d096909e77113c79d58a985220e7c47a98a7859a629607891feae130ec4b849782b147526444b863c8f3f191c15a879f0bc162862258b7cb13f04b44d3589d82ca0d9ac4dc569229162661309897851e0b2a941d28305fd08be114822f065d35166a986591a895276353949d2bd5211e3028847067d625632288c4b12719d419748478e46211ac48c1b51b2d623e34d804b04c208cc12e86ed24b24b74165588dac4611b295ad2b52fe9493e927950eae53191cb94588b8452622616a826eb10f07bcbd058858b5e52d2c41c0e52101620610e80d50402614ac3fca55025a26b2c3ec45119816186c30865ab0f718d4af49861b0c21972c3ccf530cb9571e0fd81f52b8d61de1e59194aba70eb486783f50502574ac3ac3ad30e71b8c8975871892e4dd2c37c69d26ab0e9c9aa5729849e23129fdd72921c549de9fd9276b0db1a3c30f91d130d94c0e00e9302b0db0bc41ab827690b3063c42c553385e20d34a99574b8c5e5d2c32d586b89c24dd2be1c2012f8561a635d8616b0cf017402f80631bc161960188029004600741d0969c85f30be4943559d8a060c840d0959ca1e71a8432390f2b0c71a742ba86f0b0c3390499a91949bcf160c6f351798d4a15fc8bc52458d5649148d0585f8dde0b2ab53c0472d4d617602b852cb0b745c48c1c4f5230561461de831b06f93e2e2e0863c9d1b61447c58e8ca2cb0a9406e9164b0b31e9417d5857809e4a4ac2ac5790a65614e37686eb03ad61460da8e8cb09f06d40d78e74b09b0b84138572d8d0a5cb25d8cc4b17da0ef45d84fd189aa3f42c25c0d900e161260f280e90e8d611e26d84788f7f433c1d687beb08b111c2124f8daaca53da747c695109934767478d1d036a3362747c1b3035e336a73ece7d036606bc7474e7d9cfa06d47c64f0d9e1a3972783cf071ca1610e8989841803e44f2788ce631e2206c478f4f159e1606c478c4f0d9e3606c47864f079e0e06c478a4e8d9d1a06bc73c4f8b83663e2ac1fcac92cbb5974530583d807601c2c1dc27d04f20d548e85839806e025a95dc5bb257560de0868192a5775edc95d5835874a0762a44d489052d60ce270953ab063152c0d2582f885e1152c16d48922f50be694182f8b0570ffc3785829806e01c2c11c01b3045609e18d837eb04b08040d14e778106020473b580f8bd2603ac11c02f08a95cfe018802f2e7d608616982feb03f40ac19d9086b03b012c2f68260941328442c18a08b03708e41768276b0334e542359817801a004c1325815912e52442f85623ac4619421a2c05f00c20d126e2d20b0e2213f4bd048c59b8a199c4624dc59b8a1b12c09c12d2a4d6046071893d00e11c863909580a7971a5c9e5580f80b2098aa50d4a12341603627084a4b017572c31d580984360f3c20a5807894615b2c02c7b32485600e29b8342a50b0e8c942580180b25eaabffc0672d22046401957fd8a9e3e5abfdc6010bf2429a8c4c6ad23122152907c1f5011203f4907529980ba4a62bfcc039020e06bc070819326c601c24f6c0f900ca081c4f657f781160bb406a57f5899a) (ReplayFast.packedGroup 6 0xd761ae8d059a02395a106c41b1cb6003420c820d1cce0b6407584c700c61d1c92387d30f2a19442fa86011ca21cfc72794432932394a106cd0520ea17dc24182d9098e083423587eb10524162106c2d90bee120c263820d311921264148650841b0b642fb84c7041a2144328420d801a0b640758d0505f617dc24184c700c6334466a88490c56191c82c87d30e8e08342c494de9a0b0b643d087f720b1340e72b816b1cc534060b18e4d03c250ec7254cfba4fa00ca67ac601083613542374ced870a0e9c8bd4ce9874e02640ee4ce38a5e4f0ca0d4cdf81aa4afc37f4cdb99b638a424290e299b711f42408e3a99af168c7dd4ccd9d1a3c225d8cab3076229f25d2cbb1183a0eb45ef4b0d97b631241d68c1a95e32bc45d783bd17d52bc61da83b117452bbe5d883b507622e92572caef15ca2bc41de8b0c95df5efc57783ad1601332eb9e93d4995b44545ed4c359aa6353425a8cde90eb038410a467f873e634222bcc35140204b45b242c381ce48f200bc0170586115c65a9881002e32f422bc2c308ae05e40bf8d3a88af0b0c697817b1b010b0e18482c3066e1a6434e854919990b0e3bf8d81002e0b0c664436da29a18ea161c1731a1205cc34c830906da0ddc1a683530532346422b8d8910ea0aec16187531ae2355c903822b05ba0a1a264c69b25890db600b836d099219fc0b58cbc8cff005c66444c986da05a40b38d8086db637c00b829906da13246588cad26fe32bc0bb8cc88993637c1b6817302fe0a6422bccef1a324dfc684436d802e19ec340830b06120a641b4987f19ca34549bf8cfd009244f20adc1050e2d005ec6f8d1300760c24671801701ca01c4393875102b6339434c83770cfe0cdc6698cef02fa05ac66d887519ad056e00b84b502b60c241858ce3053221dc0d6801701ca344c01d8071096a1c9c3768245059a017422b869d06da13240a1817700ae3662264c017096a1a6c34e84511a050db60d6807f036a06cc1b68d371a3a404ca368d3d1a6613240f9883305ca35021b6c69b0d3a486c2288d2082b71a6c34e84511aed005e67186ed1a26091416684570d3a0c2c181830905320db40ad8ccb0286005c02b8ce901b221dcc14872719da51b467d86591a0206c469f8cf51a6934066908cf51a5533ee69c81b11a4933b606c807f00ba33b46c38d391a4e07940d88d25202636dc6da82e519f3135c4194ced81b201fc02e865919da12bc67a8db11a7e37046c684d903620b940f2873d1a5620cc10084d71b7d33d634d949699db01fc6c28da11a6a079417281b11066348426b92c91b3933a634d8ced19d21964a4b8cf4999706b443b8ce50cff05dc677415b82e205bc0ad867f19ee06b443b8cee8cff19ec3408367303634546728d751ac6036419d968a86db338c3768d13048a0b3402e845706160c2414c836d1a0e334c03f80d910ee60a468881ad0e4e19fc67d8ff51a1a135c6658cf903da20cc1728d0119ef07e41124ccb8cf63fd437f946d261e2a9a33fc1ad00fe06c467c946d1a02079417288332722135c68290131a190db667186ed1a26091416686eb06160c2414c8cf71a1e0db40ee8d1a86db0c2434c83770cb2022c33e867b0dda0c0c0be836d10da18546bf8ccb1b750db632c86eb0cfa19ec376867f03f607d40fc856f06da35fc31d913b0c29343e6728877035a346a67bcced10ee06b40da81b31a72486c6924ce39a261a6c34c869d1a1e196431b85f519c633b46db8cf71ad2183c6d18d2d8902360a67bc0d91a5933ae8fd8d6699c71a6434d8d0f0c6e344c072848519c61214245869b0d3a12ac2288d91229a363a671c5f519ee33ac3078ce31a5b4a1c8f695449a4f35ec6ca4d139b56637c693805d0dda0c2c181830905320b3466f808b00fe036401b8d4500e221dc39381ad1a5a354cc698ff51abe35346ad84af09ae354426c92c71a2607c441982e505c6352c6a181f900d2514a696d8df19be12d46964d458d361a741798d0f1a8a122c6d64d1b8d3a346a693cd270d361a746d58dad88a235326b7c057028534b6c698d4c9a4f637c18483031a4e34b46b78cdf1b570adc9dd4d6f88ae1a6c34c82991ade343c24586371aa60adc7c54d7b895e36b26b7cd6f096a354a6b7c69d10ee06b40da8edb096a341a696cd2d1a72495425a8cda9a4f634c32c867d0cf6349c30a84db0d3645748a68031003e09846a68d5127760aec2578cde9a4f19f46938d5da93218f2665cccb1545349e33e865931a6349c15b863c9a4f1a6c34e8d5d1abe350c6a685f9158e32ce2258aae88af1a6c7a884571ade05dc6ab8cb31ade115c09a816f00360c2c69380e101b247fc66d4d2786121a646b78377066e115c0bb8113022232cc01d8d2724d234626b7c457022232cc6b7806d0d321a742a481889adf05c46c04d6b8c1e196a6b3c727250d115e3bf8cb300da1a6c7a881030612355c01d8ccd066e054c0c38d191ace052c8ac872d00ea32cc017801b0d361a7468784570cb236642458db29acf0cdc05880a903de4d246c4834d1ad5333634c91429967006c185913d1965332e66585f90bf636aa665cd6f0bee359a659c01b1966331c32c8d0f199a1a6c7a88cb7005e1a7422b9495198132ce34e869b259656c466584e506120c2c32d8cc1199e132cc3f815319620cdc34d86990c6e17d46bd8cc30836))))) (q (q (q (ReplayFast.packedGroup 6 0x804104ce591c965144170833b2409080e05a8e6102ae393426380e910ca34820abc0b51cc2131c0648e511a5607d40fd81f91b86392c7328e5901ca14ec44040b59a420324728806103be02d473381571cb207e40ff82071c9a392c73280e10102080c72e821d0cb211cc72a8e5b05aa00f48f1420382ae39640ff8e4b0102081c73282031c9202d473380c91ca2077c269853b2b164a8a0abc0b51cce4a8c0ab8e4903ee393407081fd1c9602041028e6501923944170806103be22147348cf90f41055e0648e51016a399c0ef8f4901c64a8a05ac0c91ca202d40708e4d03ee07d40fc8e491c96396419d81570eaa1d648ac800523d21cb410485f5309902d605a80c91ca2077c6688e5d0bf6121cc0c82e11cb208ec8f7807699a3453472f80850192394405a81df226a39a23d1d3071cb502d605a8e6886bb032472881df040a081c7248f491cb102d605680b5019239440ef84d71cca0814103835d1cb11dee07380e3047b1e8c726423b83be080c0ff82071c9251443bd8e64841b0b6417f420980de01d4072848d090e398472d859b1cb9055e0fb81f51a723922064c2090192370c10692a48193032410481f71c9a038402e82051cca080c72c81df00de1cac0ab981b1ca60b7410ec4d71cd1055e10682088193082406780c90186334c01d803d1c9e396c118827904ee1afc1ad81571ad1082668e8e49041239340fc8e5903f639940fa8e4b019e087413c82770bea0cdc73491fd0eb220a48f8421d9c9a07e472c81f51c96034406780c90186334466a823b046208e47278e5307360dec10e821b135229e40de87710ede1ba43ed82a3147655fc16442099cd2370c07081df1aea082495f8001000600ec38b8e4f05b20b7c11e8e552286394a95fc20901c2077c95f806f0012524a95fc05d03be0384104926923c6392c17281ff1cb14a960678277017a50f2951c6591ca9495690b8e549aeb13542688d749e1314ec2364209866e02f40678277303608c47298e4f01060b7c1048f09287a370a104c3373036394c16f8083019e09dc1188e4f003a09f405e913d1b8608248d78e6709aa183c72e52178cb23982902c0810e2d0f060068e5308de17d4a4c423d8412399c6e180e1019e08c4a9f94831cba17d473484d5117e512472d42099cd2370c0708e5903be033c90282091c96080473286f50782395411e8885066e1e947b3872b0e274a1c72743c19b8603841048e4b0402481473284d707820cdc8ef8e4f235e10c6c0d80831ca50f0672c8e650dea135c07081df242e20a48f885f50e0a524447c91af1c9d08f607083f325a60f02104d20503be370c04082091cba17dc26a87128413082c0a2818d0412020490280d11b86334c2188031047a08c411c8e4f08f6184c8d791d109a23a3472f4431a40a370c92a84d11cbe10c4068915ca4ab043404081df019e1d02902c0cf1b8602ac16f82e505b2394c72c8e550472080c0ff8e491c96450c727803b24d247b619b8276a287477c1ec9464a26b017417185f920eb09944a5c833000a252a82cc2e30986138c26d84df0caa39947308e5f091e03942c680729f77039494c4f0983f2081c72698d91cc93a362b294589a37346c6e14dc185be39a26dfc20302b136dec0d8e529b6b052c73181e302fa393208ec06906b61a3c93e811d222614326d9d841226936c6246847b0852396a6d6c5f91cd136ae2fa82ed1ca60ba472a8e6900be0b44a4288290caa034c06786f30dea167c732400f83de017c19d88d50fce48bc3c2800f04e52356004800b11a9368e1788d251ca1368613991f32a5d3676164829b147d0be61698796850b0b4c14d82f925460a126cac53b1aa136469a28e569b1f395c9008e4e9b1b1fa43f5915923d20534007826e9b1319647334d8780ca03dc06a4d8586f206b40d14d8383ca0b5c41942dd81060b743f34d7b82c6395a6b5cd6b1cb935de2628d759a1a39726b8c435226135ae26a8e689ad349f4a234d6783de357e72b83531c91356e16c8e689aa7395407582d929320bec14d8e529aa305647244d4d81ca01c26a5c4850f4734ac6e1479785360bea106c3531cad004e24284d510be4a74236820d1cbe16240098e6485fb0b4c041944305361e5c90387d30f4649c423483b905f93516b07913c9a7f0b7ca904d3d9cd2399426b82e7061e0adc1488d3d1c9e3944171865110a21e14aa24d3da9320b9c18782b90d121a146698d3f1cc235ac69e4d43869a395a69ec2e7061e0ae421b8cd30de2157c69e80d1094934f6a4c86851cba018c73484cb0bea01a469e8de31cb2392c172808103d619443e98e570e8e61240728e4d02f2370a6a0d14d1cb934fe32c86f10c2a157c89d4d3d8e7a4f34c3586fe9a7347f47254d378de6193c7344d35810655f267dce530acf50e4725406780b2334c0ef81e703ca078c0f08e651cb2392472584dd00ce022408c859f0b3250ec37e856706b2453c67d4d3384e248148fd8001129534ae0bc8e569a4f349496d8e609a4b3464690cdc31a3b398c68dc17f1cad34660758d1585c6344e2428fd09a230b54030849a9a1f0004005935080e7021426280729a1b453472f4d0780ee370a1aed2a51c91004e2638d0710a2487c235801308360d7472d4d0785b2131c328435d85b2131cc1985691c9607ac0f48e591c920d7472886012a3d) (ReplayFast.packedGroup 6 0x163e0f8853b2411029e3c18e55001639747348601077e340c72481f10a760bfc7259135016a163c04180a711aa394c00783371cb2395c201838f07c9163e3c18e55001639747348601077e340c72480b50b1e1d3c23083370676364472c43bf801639746818e4902060b9c1758e531cb20cec1df92fe8b1f39a43c18e55001639746818e4902060de43e582eb1cb20cec94a858f25fd1f2e0058e5d1cd218046818e4903e214ec17f8e4b226a00843a7823d1cc2483c72f8d8d10f91e0e734877b1a0639240f8800b1cba14ec89a875f8c020dea3a7cd031c9244d40f8800b1cba14ec081920886f74e54c0b846e85ff39a417f8e511a0639240f4800b1cba44d430084d50e9e0dec72a877b0f9a0cec7fa8e5886f71d3c069800b1cba0bfc7288d031c9207a408180b505ce0bac7298e59045a0dec19d8d7710fe39943c1875f26b6065a3a7c00b1cba0bfc72886011a0639240818021004e02d43e5874f01ae08f43bd846101aa398472a833b09ba136472c8e571cca397c20192f720a11d3e0058e5d09aa0bfc7288d031c9207a4040805f226a491c8f4874f1caa349c066894b1b851d3e6818e4905fe39443e68e57067639640058e5d09aa07a489a808100be491c41487cb0c0202d43a747cd80161f3472e47cb8016397426a82ff1ca218046818e4903d2020489a8103066e1c5c230c00b1cba340c72481030042009c05a80d7047a035473084dd09b239948318e5e85ff00b417f87cb0ef6118472a47cb85fe344401692c70f9534de26e85989a23002c6b542ff805a0bfc17885679a8609da17fc2ff1cce159c11e877b24a9159e72c82ff1cce18242b3800b1cba39a43e6c4d50f97340c724808103d21e9608191350e2d159e0058e5d1cd213546818e4903d2020402f9135020600bc0168337078639543bd8277303649c40698e530ebe0dec0cb854b28b10bfe0c6800b1a061884b5698bb0c2a1a24091428989b63982005cd031c9200bc00581f1263a3992005c2891ca2009c6818e490f960cec72c91350f9a17d49518ff5066e02d472b800b1caa100c4368e61047a0fb402f8d351ca650e47258081248e20a469b400ba26a1dec95187cd0bea34d47298d031c921f2c19d8e59066e39a4688800b01020fc42b3400b8ef6344417f800b2ac61e927fac2eb05de3954729877b1a690a2695187cb066e340c724805f005a4944c0d82771caa394c178877b1cb207bc1449485075a1e9cc104d399a0639240108027016a4cd407f8e59254e0cec72847cf894e54a472f47cd805e11da3e5d29709c639946818e49098607c426d8e61047a040c89a84df1cbe021438b43bfa3e63b92144c0831a06392489a8103016a07bc1df8e550512394417483c30e2e34e473443c385d200b48f642899a0639240f7808300be44d419d82890986138c3a18e651cd21f3494a43bf9a0639240f7808300be44d401792a51c9647c472f92051ca20cec3e792bf0f961f9c1df83c326f6131426783f10de639347308e651fea067489b47cf8986138ca428e650f9e39a2902d2a51c96048408f8d031c9207bc02f802d19a6184490280d30986138c13f94851cca39a419b87cf8f9e4a52902ccd3254a392c08f81210c2248128f8d2a51c96048408f802f19a6137c96591f11ca14b2e26f82899a06392489a802f045a0cec95f879105114afe3c292f51dc94a966818e4903de040c95281970a964afc27184df1cca153c72f52bfa26a340c72481ef00be4afca4288291cd248142fa8650a58f0cdc13d52bf9cd2134489d8e5ea54b340c72481ef0106017c89a87570e864a8e2619297805e4572902c02f08f547c6308847a9a4f1dec30083391a4e393a82cce5f0bea504a309d0590e8d184630886130d1d44d6734913505a200b413b82e51cb2350c89a5143a0c6392289acd011ca141663fd849c9a030b8c7344ceb8dfe1a0c31d434f83e634041a78e58893700c423b42738bf20b8c137878b0fa64162011c02d016a3544265823d0bea017c01182731ca208e4729808305be126a139c023047a089c01480b505c609cc04180851ca6397c173823309be393c6c38dc319d609ba139c2e300be132c11e8227016a1f9c9238785105209cc19d8e571cb20bac3a74da18de61952011c029004607c40f181ef1cca393472c84e3209935de171853b0c02368269cc4cb09aa13447308e5d1cbe02344364713a9061c4a67cc1ef00be08f469c8d770e4e1cac3a8814b001233e26bbc23d19a6420472d927d00e212142478e5d1cce183c23b4d3983de017c11e80010006052c9058cf99cd2335626582e50fcd334672c81ef1c9207940b18e4c9103180423547558f1647ec3f6872708d6001c03a420984120d760f881e71c9235ec7264209890a08f426a806305be020c419872706ba08243008e51292260f4727420981060b7c26a8063047a1d1c3f688330e4e1214104435d80c608f43a387ed10661c9c24285f504134a5c42f415785be0a1a064d1e91dc902d605a8e610192055c6bb40c99cc6346c0648e4d016a398411e835d03bf168c73240c9816a398411e80c91ca2077c0fb81f503f20824724423d81ca03a411e423b88f6504c214821da8ba397a0abc0b51cc2055c724820503ee39942d18e4c840711f49974157816a398426380c91ca2077c0ab8e4d01d2080c29d8e65040e)) (q (ReplayFast.packedGroup 6 0x1cc39e80d51ca602a417580830f0239643c291fb0e4e01dc68e8dc3091a396c98f8d7520d63992011c1211cd223a43108d1d1b8602d495380231cba62ec24380c71cc2136426e8e5f1cca108401387ed0e6209cc8ef8e4f007601d2139cd1d1b86108401387ed0e62121c47486bf0e9e01d2063cd1d1b86121c474800b19a608f42368e4f23be08c435f8d691cb6126c01e87ed0e623532011c4c305d223a400580b510da138c26f84711cc2399472f8273006a031c13a802284e7021468e8dc305d223a405a886d1cc2123c11e805d19a63534253872f0e56396c425862b0b46172472684511cc6147430881651c9207c494c8cd505be3964729840706ae0e2c1f2412191d234746e180b504e639441bd82e92922393c090846d1cba21b41a98e608eab474413c446d9a3a370c243803b0986002c05a938700e2397c39384e10fc639942368f090e83357c6ca42739cd223a468e8dc3016a0b8c039873d01aa394c054878123f61c9c1398e5d09aa1d52139cd1d1b8636c43a0407385c623a468e8dc3016a034c26181210eaa397443684e309be39847328e5f091e01cc13981ed03e608b47258e591ca60e3ca3282291c9d1d56243870a824334740908dc28e9f34746e1800b19a6000c01e803b1cb6393c8ef82311ad20cdc1ad91428e83347468345a181f236ca2c7c2d90fcd159e307943f08f1126e263847d25e111a67288d251cd10d4e1a984df08c3397c25391db1cb50d4e1a980b52a310f06271823a86f702d495383539ea603fc73082ff9cae083619b8353069a0d541a58e4919f239620a8d46d1c9504860708e4d0193398c056c17d1cad02a66e1877b1caa02b417482e71cd2394472985f90f0202a472e84870ea902a66e180e11c9a35ec724877b1caa0ba472882eb1cb20cec73485f905ce394c3c091fb0e4e1e1c8ac823d1cc202a40a5800300ea12342398e5a814f183c24d8278804f121ca204021816a01a4bfb8e530e5e1e9c39387f700ba23a406a92a705e239547348e590ef613449c8820d077211a2007c1e728e900361a58e56801700bc0058e5d05fe392c00684c309a613340078e64801b0034734400f8242397a006c00d1cca003c053846105fe392c0058e5d1a06392489a81030042009c05a80c91caa4b2473081511c9a078c4328dc31b0e138472f808524110546007800d1cca008417f8e4b019239549648e6108c20f047289135001639743008d4b2c46413a064c00b1cba0f047288601001a399400780a708c2340c72491350042009c1bd81e31c9a34ac9c18dc31a323982007c461078239440058e5d1a06392489a8567019239a4300800f1cb20bac1778e551ca6368c3c08e610f161fb4a3c8cf51cbe44cc72d40c981a611841e08e51001a39940058e5d1a06392408180a9047a1dec7308e551a720b9c0a88e691ca61d6430080c88acf39a417f8e4b001a39942b48e5f0a9611841e08e5100163974300947e88c30f04728800d1cca002c72e80b508c208f43bd80a71cc239540698d3905ce16647348e530c023b943fc856688c3002c72e8d031c920f04728800d1cca0bfc72581030042009c2c781e303de05247268e591a56370c2308e691cbe180421085a12706398442f87e922b236d472b45a1817e034c92b914907a6067490d458f878239440058e5d0e8239642c782eb05de39547298e69010608b4300954c8b1f163c2d08e688b1f340c724858f066e1d0472c800b1cba398c02f91350fce1cac3a783c11ca20bfc7258d031c92017c89a802d1a6a09947298229071e50dca1c8e4f28ca0a641f891e71ca91d3e23280771a351d066818e490782394419d858f9cd2163c6818e49226a040c38b85a1801639741e08e510c02003473282ff1c96008401380b5010602144778e531cbe13842b480d5258218e4a0b458f878239440068e6505fe392c0058e5d016a034c2c78083010a394c72f85691cd2168431c8601282e23ba2c7cd030f4a39221e0c00d1cca0f041768e53010644d41748e550ef6340c724805f05e239640f787470ff6159c06980b50b31159e17f8e4b001639742a585691106397a1e0cd211a0639240068e65014e44d4081802d07821d040f78e59005a159a230c4e131350f060068e6505fe392c01780851cbe0efe27081218ad21292053c021004e02d406b823d01aa1374730400d805a029c72883bf05e247b40538e51077e0bc46818e4903e2002c72e853b05fe392c090811f226a040c0168cd325fe1d6c3f683c1245e020c042800d1ca6397c23785f504fe18e41af868e878300b423043bf814e39440168e59077e0f043bd8e5505d2118623083c38bea09e21e0ce590782002c72e81031a0639241df92ff0eb61fb490580a71ca207c429d82ff1c96047c02f9135005a48bc16e800d1ca611bc17685f504fe39a41b386bd0dea26421e0c00b1cba040c6818e49077e4bfc3ad87ed2416029c72881f10a76017c89a83c3245e0b741e043c385fe392c0908cd30ef63954174983b0bea11821dfc0a71ca20f0c72a877b066e340c72481f1005a09ec6d58276814f340c72483bf0676029c72c43bf8f0639540058e5d1cd218041df8d031c9207c429d91350206118446a922e814f029c72687831caa002c72e82ff1c96340c72491350206006c19b8e57080650e472980830b1e035c070913d1b85) (q (ReplayFast.packedGroup 6 0x4a1a013c0210012000419b8d031c9207bc00380d71a3a370c0138e5501fe3984245949300e1009e01080811c96021472f80831ca600246818e4903de0cdc6818e491fda34746e180070182334c39393771cce526472b86090d7e0d2c347856b2f2d008619b8d031c9207bc00380d71a3a370c02e88330fce1dcc90580211a0639240f7800701ae34746e1805d001602d4730834701fe393472a91fd07e64dcc7258d8510e9008e1188d688043347417f8dc2801b340c7248e5903de001c06b8d1d1e92370a003c0211cba008c00384e306ba3992003c0211cba00340038e510046009c72481ef1cb202d403594531ca60b543bd80670e4e1cbc8fd87a70f020bec3cb85f50532393c8ec847a804f009c73080211cba00340038e5105aa002c05a8159066e019c39391fb04e217d411d4067804e39840108e5d1a3a370cc4187a28047009c73080230042397400680071ca20b5468e8dc30ef6019c72d803d09164a64687808520b1019e0108e5d0852008472e915d0042397426f8e5f010a11dc2fa8066804f008472e8069004d016e0f18e4c804f39a40108e5d09b602d4035802700b6514c72980071ca2008c00682d52a45009e0138e5f010a019c0108e5d00d317d4c234067804600340038e5105aa34746e1877b00ba41d202dce5909b602d40f98e652646539c2cf402780423502011c0211cba39a42688d0c804300840598d030045008600580b500420cdc6a8805b1cc6078c0568e4c8043001c72880211cc2009c68e8dc3001a0b54138878b0fa6016c3bd8e690e16120472d8e632692393c0338e4d02ca39240f88e6509ba368492b405b800e3944013800d05aa34746e1877b001602d40118159066e34ca013c6011cd1008e73480230bea34746e1800d000e394472480211cc20b543bd80b51fa213543af805b1a6a14ec7298e6509ba167ca2994e6804700340038e5105aa34746e1877b00ba39a430084d511de41d2010c00d000e11a2009cd191cd1001e0069631000e0bb4729800d0ef6004c91e8e4e8027001c73480131cce34746e182ed00d2002c11880213002396c2468f8b28262a8c2fb8e5c804308c40068d1d1b86001c17682d101a60314034800b1cbe00849bb8e5b00b200cc21786428027004c9588e5c8027001c1768e531cd2004c26a82f11cb200343bd8d1d1b86017401182fd1c9d008e1189448802734746e18e5b0902004c00382ed1ca6003417980231e7a367472740239a3a370c72d8481007a001c73484d505da394c04182f11cb20b44006877b1a3a370c6b392988027001c1768f8a800f01a405a80071cc2484472f802300263972011c0071cc201a405a84db01aa00ac4748e670c1e4bba009c0071cc201a405a84970026399426e97f70c7d004e0068e631cd201cc16c8421099a02143bd8d1d1b86017400580b50fce487c009887d0e8211ba009c2d90ef634746e1805d27221c9c2fa8712800f001c00684e52bdd001e00680a71cba008c2fa8e6905b2004c3bd8d1d1b8601d401a8007007a00ec42f8e5b1c9e1fac2f582310f4e4ae412f40139a3a370c39387e30025008e0538e5d001a0bcc68e8dc32906393c01d80750e5e1e9c6a98e68801b34746e18e550046399c00680a91cc2009c72882e90c1e0d4a013c0a91cc208f472a800d00d6009c05a8e5702421cf406384c309c6137c7278e651cbe39a411480852a8a0b8c8f481df04c9048672b80a91cc208f472a800d00d6009c0118e671a3a370c02e80b51ca6020c16d87810f0a47a40ab812101aa130c27192471cca077e1a7952d1c910486046812111e1055e7298083047a34746e1805d05d639a472c8cd119a904863038642818f02a47308e55001a01ac0118e67016a1cf470584df043902a60548e54801b008c7338659001a397405a8e610242394c04592a7018e3942090ce5d004e34746e18e610242397c94e87eb23d2055c1048e5105b63b940ef871b066e341472442098502048401182091ccd055e14081211cbe397473080231cce055c7288209912e190a0abc0271a3a370c94e87e5240e08b416d871b1cae39a4668815705d649ea0efc4c71a3a370c11e805d1cae100c72c8cd106760b743c28ee48243003405a808d254e39447308e5d018f09cc734400d9cba009c0118e671a3a370c66980c70dde048410686591cd239841398e51112e35fc0ef860d0c5e0a2472f84e11cca08247298d3d001a1a3a144c4a71cb611442928e6284e70b8c68e8dc3047a344a106c3090241077ec0d91df0599048601180271cce39a468e8dc30cb23984242823d2e36130c02e81df1ca204847278e57081a100c7268e59041a0794c0d8e53307a1cac16e41df9a3a370c1718e57081a100c7268e5903ca1c6c72f84e103bd04869459490818f334c09080c72e35048614c80270986334c73486f105720b047298e4f045634fa063c4091cad02a60118d8880eb12146a640278046399c013921680e7079c0f88e4d02ca3922013ce69004e39443008e5d0bea504c23040278046399c90b85f50046399ca4c8e53016a39a4174951900e6397468e8dc3112e082473284e10c81008e68e8dc311d2008c2fa80271ca20dec0398e5d0bee39a2039c2e91a3a370c1a98288804f36b4011c02311da008c03580690c421862011ce6911d2188468e8dc3016a04840118e510c32) (ReplayFast.packedGroup 6 0xa74c1c487f80be07bc923487d87420e9cbd8487580a610ac22a40dd81ba55ba436c38f017a02fc7bc9587022633a2432c1ff28a5072606e81c88e8b1a1477c41f383e61bd43a240bb99b602ec86e485f931642823fdc6830d1609ba3fcc2f104f90bfea8882ff29cd0a163658869107221ac34893112c7e0a123fac44b24ed1fae348885b0d8e20ec33395068fd34664416882f107221acaac9506851321ecb0b8825051215421bfc37f059d1f9641c86912a0e1914336884c8f9f10f488647cd8fea44323e5c5872ad91e962a38f5f2db11e8e3dc83408f2f161c3ba478b8b0e62d23c4c6230c8e1b1a3c3d24d2b011e161ba89508f070c241bf979c8f031b1c362866d2a2d1dee2d7984485bb0e9416e477584223e323b9c6ab07624974ab291a08ec75494995852e8ebf1adc8e547598d2618942d7864522a661123a7d2532f0502ee05d90f0818b0e8c0624741846e179c9c44731825a146238dd50f296221a2389c0d50b2633aa385c5930dfd184604a911f056918361d08577033e4ba2304c3a12fcd181e349869518a5163e324884c895b020c91b449ba2423b6a121c295048511d631a85ee86670c54199447186ce0da4178875484ff0bc413f446f8b5e077a236c4fb095212cc2a8919322e111a634a93d288c346b41a044358d4e1b1a218c6e306362172196c8090d2e0cb442e442f8d2e2184374883d0f66624c2ee440d8b5a18f2202d4c7279d0f0e44891a087830ec437d437fb13209721bdc4c710c90d7e18a8f7686bb471c44587c1103e5bfc1bf4353834606a4100856c869f023c14e8fee868f10d48ae42ff85e24cea17ecb6f08962da217cd48f05f2111455042f98896523a176c0ef01450b761b794a285830eb41de8c2c855b13642524289894e12b491d41db80aa01440ed428590b619b42ed42738746618a138c04f257909be21a847684db2e845d642658c921914596425f8d761ad431b423d8c665d2211dc38f1c5d08e637194ea84570a441cf82cc843b18d4a0380592685083634b912e84134dd47c5913b2a9d077e225842483af19b48914157874e075a0a8c0550096061a0a5c08d09c2519a090c39d0821032610096d6818f1a143468366818b0c2420740bb99b6122c71940b5a7ca60bc31d40b3825a24bc28c40af8c922252056c649012a4c62054c2ad25aa0cba053c4a30c75019e1d0806680eb606c89d861880e7039c8f2406bb0a2215c1438763032501a627a844b0a25019e9ed97192f865a5a02dc2070b3d008e148864080430e84a6c40138dc21a54abc400d8d161a0c1b2400b81ce163a003c3a5082500160ff90d88007014cbd5400180060cdc0028e51000237046db40038002000c00080071b82394a003c0131cb200147288d031c9234746e180c9000e035c00580b5047200347259269006a00ec72782b704b5004e00082e51cd100361c7946d286e44742bb8ce880130ddc3698182800b340400040039ab63952000c0011aea39a2000cd031c92000c02d800300e61cbc3d387270fc6340c72481e91c9600340028e510002008472a800b00120d5c1af80131cba008c72780671ca608e4a36943719da0b3a033c00701ae0be2011c007068e02fc05d80b90016334c11880231cb60f0c24d4013800e0d1c6818e4903e239940f48e4b19a60f049c286108013001c00180730e4e1e346818e4903d2392c00680051ca200040108e5501ae02fc68e8dc3001602d40098e530012363a009d46d044250e2004c22b0509000e00680051ca200046818e49000e035c68e8dc300ba478c001803b0e2e393c19b80668003340c724800701ae02fc68e8dc3001602d46698083010a020405780010012394c72f8e4b00de08e41c7946d0e4e50dc88e87510ac6052c67497ef262d00160068d031c92001c06b80bf1a3a370c00580b50026393c11480050e4e1cb43c691fb0ef209b419b8e5700d239541428e5300d60fc42028e4d03c621d48d781ad01020542035cd1d1b8602d40098e4f0452001c06b80bf001a001439391fb04da0cdc3c680691caa0a14729826f1a0639240359439123a07a47254013800e035c0348e5500260fc49418005800e035c68e8dc300de01cc0008004802701a472a800d1a0639240038d1d1b8601ac00281e31c9a0d1c039872723f601d40098e5c80eb001c6818e4903c639341a381f11cca07a472580c1017602e400580750f9e396a03ac059085200cc113826f0bea11d2039c0071a0639240f18e4d068e07c473280d71a3a370c84080771cb6352c98f8e5c800b01a472a8d031c92001c06b80c11a3a370c02e88330fce478cac587270f0a001403b826f08ca17d423c8e5c80d7340c724800701ae34746e18083010202bc7298e4b0eea1e22034c00d1a06392400380d71a3a370c07d8e4d03c61e2472b833708060084041808119f500866818e49000e03ec72681e301fe398406b80c11a3a370c02e883323c61c9c01e80771cb612149838e5c801b001c06b8d1d1b86340c7248e5903de00347a48e50801b003468e8dc3004200ec72780678462001c013c0bf04ed00866818e491cb207bc68e8dc300ba001c06b91e3001a340c7248e590042394419d88c6804310c4006cd031c9239640f7800701ae02ec68e8dc300160cdc0068e510042020c04280091ca6397c11c80271cb66004727814b23de)))) (q (q (ReplayFast.packedGroup 6 0x3c74c584127940e199436488d123de47c490b94c1245e4ff42a385752ea6140c299844f0d3a16ecb46868f0d7a0ddc35d91db274a30ac4b9896f18c231cc5078b731afa33fc10884670256049c698816502f623b40d08cbf19ce00cc68382272899281e50391f11b0a308a503c8d110e61f74438883123de485c917869d0a0616eca6085750a66113cba9968d0d1e4e946c28a0721eb4694b998e51875643d26c2c8d110ce204c90b94c10a0615d49178533089e47bcba9968d0cde1994bc98295006657240d0857d26d104fe46886b50a8e15d4281813f29821a747288d850d1e48e42b94d8591a215d4281852d29821a74215968d1b0a593291bc8d125ad48be91b88d1242e530472885750a0647bc917857307121902917c8d123de485ca608e51245d48e61c68700a46f618c90b522f8946348414a863ca43b112c61051a98a2a46a4b99521b844a4ec2389c4a10e25485e3708a9ea40b1714c0651f1a3e247bc90286870d063f94903c0c90c7548169d691eea3f70a04bc951f391a245fcbd78412a3e347bc1e58704a3df1b8c53d4e0b8336382a1e4c3c903b944ae370912a816303649a492870162524a8f6c38f034d410e2409042a3cf106c90e51df89ea11a28e8d0a32062472e30090baa393191489151c7848a10128d9c57d24710ff61fe86f0a35f04b49a951ad89ea19e28a9c57527ed45261d094d4a287152c2524b37875a2cdc8675137887a109289ac3a7058d448e370885aa23f13d436f949e8feb19143fa47218e4245c22e6c5cd293d446e32298849ee35f947b850f58afa1c12873c6b70db13dd67fe8fe90c0240227abcf571ee943961109724a1b30a541cc508180ae5b0a83fd3e327d141d62819116a0d71a3c1c89488a0c72a945648625159938fe68c8e3f21ce43d274dc6a30d4e29ca71bc497221d346674d8d191c6d3fe67f886d31ff1336e66d83310ce219dca2a50598d7a3fb2828c6350a8e5022827c5bf046217ba7fac3150f56490c42e82450b5a17ba7f6c3db0e013c768a693749d273a4c0d981b11e393a4e00081af1d253f5e0c791c89fa302249764fc785fa11145bd4f879d9606d47e54f6ba262196a772d47121c9159e14d8e98804f012c118913d017e0304a4180270ace4c1c7724f0988fe630273bd0ed21f611f4882435b9f823dac9bf8ebe823b0d6c784811c804f012c89e80bf290608c40138e77009644f405f948304624a42740c07f010a3a027bbc56509c25e5a74bcfd7096a3a5a32ac4cb05b219525e8c6a517a13d5e86a853b21993d2669085309e131a3c77cc50b0a1200ca772c04b04c216e4c0e4edb87e6479a73bc2311cda0982734c04b04c1399e1b986b929d9399602882609cc719141af4e618dbe1b8c60f4e5f88ca3a4272ec6452391396e11682db050d01be682936300dd39662e3828f0c79395e1cf82910595395634b812d1f8d06860d089e18a16048a4efc9df13c227ea729c5830afe318a728c5c50b8e3482727d115223655ca726c9b90c4626da725c1e703e23d5a013c0272279392612791509c675bac5314e2d8cbe5fb437f4e0b826a074a22cc04d08b13736177863c8c87171425186429b874b9432f4dc1aeb65c5a6dacdb503a536de0e981dd0aee3de2037c03901c201ba6dad547035536ce04182d30fcd2cce22595d103bd1fbe3228649166512468b887ef092136c67c5937505725e9a3bdc6250ef536b61d389b89b571aa42c191a088c311841fb4da38dc21b8c5a74da1830644f407b80f920fd367632289e69b2b1a449b74d91987e2ffa381c7031062363e2be973286bb0ec41ae4d8d81ea48523f5c6290c8a1faa6bbc3b11aed3626beb83f69b0b16ec3474d7f887a5e2a6bdc58306b916061d6831b222a4d3ca55886910e604143e087dd219e609c1fa808305a64bec2c088b6927b0b54075893d310535de1fb9253249535d613c949905d20b226b4c39f0746497c6b44a03805e007c0a149eb85023e2a1aec18f06b90bc606382f10e89277e4ef89e193d627845014d6fa2de35ba4f0c3bd13c135ae37183ad251935a69e682c89acf0eb4c1349eb87620eb44f54d5f84225e0a6adc68b08e1354e10894de9aa31a5434b8a569a9b275c1088b608e9f1d3c9e74b0d825a2c326a5d2e70ed535160d881c89a874444bc94d4186920f9a69fc1af2f052c36108943495e32bc45864d3d94162dbcc098c6e9a732d441d88b608b5306f425b85a89a6b046c6df435386a615ca699c68b06d934ae1de86fa97a31a9c3508bd09a4f5c2c3598be09a4b324c6514d21826e04fc0194d1d83c25fe268dc6ab2c1134662418e2c9a27038c03b4cd38dbe334a472c8e529cd30e60678c388ff719f43fd4203898e080a688c0f71a89343e2e098689a1b08dcc0741d586120752683c037309534160d797f29a070dbcc044ca78de6329a616c6c31859340603f8e76835707f40d54cfb81e64e2a2a6c6e30a99019603296748e6b1a5439a46798d2a19e267cc4e11b99117e1d0845e99eb1a449da4cdb8d2a571266ac6452be9334e34b96f899a31a5cb744c6b8c8e3e1a472c8e52de530e61e996cc985b1a8461c4bad87465e724c5c5772bbd252e31495a8925f316c2c38c6a923b0e74b4848f184ba0984119985e91db03bc9c548d58d221a5c5c7489781de564a064c5690191225602a91b29107) (q (ReplayFast.packedGroup 6 0x458e46895048e7b234439e511391a251a2872c8d128a541fe468945ea09b23448264e5591a24aaa71cc8d1271d36f646893829b37234499a4d8b91a24b226bec8d122fd035646880d4806723440194d6d91a2444a62bc29118ad25ae9dc82910d161a0c31f916301921bfa12fc6071ada097c0938c6f18ba13d45b7896b2b220e843248b15052259fc31e8bbb0b5a4f2a69ec4a722ed315e6ac86fe9077191c41d4c4f8afe1e1a41dc24f1ca917762ee980510811c4e225867884bf2a6c468860704be2a8409394af115208f4310864510b6173e41d880b1b160be487f437d85de1c0212fc25f18a6315c32281272b22313a12fcd3d0b9e114453d837d0c0e52bc38985491b36097c3228dbd1afa0a1458c8a0f012a3b726dec9812cbe028a6bec1271afa216c3108623101623946c5425f91a252bc1d193ab2ec25b3c91984f101e647ccb818bad2402097c31b8db9a6ea17046d7d14d0c3d366ea5787131eba049c6378c5d17761a9418d8d9b162a369e32495909b3752bc1d1830927565d84b6784f101e618848f982cb0d8a0eac14097c110d134f61be85cf044323441d28577295e1bc433d867d0e161c0437f863b2e6a15a4186822130a64394c1a98570cbd173e30385cf1a7a35b62258645024e216ca4f880b0cd253ac6b6471391a2034c06080d10e25362e0348c5e9b0b1c1437f86850d061af42b794390c7925ae6378c5d1c724d5a2e9d59118b9173e1be857708a229ec30385490b9e112c6cc86f1074e174c323812710b6527ca00883b09ea14441278b6a8ba7049c58c97cd1621173e6378c2718ba1a944b58649162a0e9c37895810cf6366443886ff096646ca2e6d35f0ae1172e35284f50636173c2e685cb0ba619e22e7c6a509ea1b1c3628869101210c42e791709afb049c42d86c71076199c0ef4d73a93e19a4a754d6d80d23182694c44b0fea199c33494dd084931b69ba863696d318844728c6696674534b14483785de09044b9982c86fb2ccc303837d18a619145f98e411ab20a0435a8701075620dc18a8b68906f049ca45437d9666181c41b837c97f703c40ec48378896191435a84c911521c047208621075635641408bfb1a5220dc636922b26362db2694c44b0c8a43fc5514bfb97ee2fec87f8c6d907e203c3a4437d899231b46328e411ab20a041be86af18b90df6720857d0d6a1c041d58bf909ee049c6b68d2906fa16b43e3863b104a5bea6b6c31516dd356631f92050c791326468951129ce081c35d85c126ea3e2cc35913b12e61294a2994172c5261b400f830b09921bb494d865e99c31974670865a9a53214c9a687c3092e0df4140863e98a317049ba986b227631442524d0b8c6e197262dc6231545314601896209667181c0938b3318ca3144322885b101601a462d4cab89ca12e2599caa10c8a32ac30381271666315c37487c91a163154a88937529ce3e2c2be849707560a04895867706f9342e093924e96672ccc5504ceb91a2196c32e94af19d618ec99a86830e0125ae4b58127109a21a436286210cba196c1798ce130ea2eea670c8d10d7a54e499a86fe99572fe45fb8bf31667112c3229616940f188447249738d0a3ddc37f496f8746105a440c6a30d8d213e990838930c51c361cf907e824f1b7c0938aa68ca723441d0819f26f2128cb484467889e547429942fd814a53d4bc6427f8dca46943ee8cf4824f23448f7827f024e485c8f894af11521824720987b0c4215f452a8a9b0cda26b417e812d1666309a1c3c3a12ab50bf6337812d235109fe468827f1e2e16ec09386650dbe5d2c31e93e50a924534a058dbd1b4e188426a94991ada0b8c300865718e6317c62a88510d8a487c43488811012106c8b8427f824e152413f812508a2366c142812708a2366c09386710cca534c17e428598ae112c637427f824e485c8f786e104fe1bbc22882850aba156c2a496811b5e366c20e93750c7e36f4991911109a2369c6b6849d255a2202142c27f23de5704a888127242e114437186e10dfe33ac2a486832826158c6858d9b1b7236f431e8da71a52135c888841b020e07b46b688812566065a13fc12723de0a142a48d0b19561bc49e3827f29ce0e147c5427f9b7a52bc90b85950b26049c8f786df2646369c26a8387003a00d4233863f1ae618f42b482df0d1611441cd8d290ca6366c1ed827f020e213c20d870d1ad9119e46884d500c61b8c370829307120e1406a8d291b16035c04081eb020e0b94c5b8742870f049c8f78dbd19560e1c34586830b8e4c9c38082631b360f6c13f8d5923ce35b21c3c8d11b7a1354031812723de0e8471c94af0c7a0a541498389070a114413180d51a52362c6cd8d5901ae02040f5810705ca010c17e841b049647da142d21723de1c1437f86850cf615bc1c386f08343234477c9807006504ae1d093f0824f485c2818575245e14cc093812b08aa485c2818575245e14cc095842b016904ae0939217245e4ff42a385030aea14cc8f7963b00a608ac0958b7318de2c641278ce1012a468c507412b824e2a8490b85030aea48bc299843d02560a145b885c103410a16372866d2a1e188ca8b41a1825647bc90b922f0a0615d4299843d0d3a1b9433686bb0d1e0c846998b3d3162445431095168257485c2818575245e14cc02991ef2c7608ac21e86e52dea0a140e58621162e) (ReplayFast.packedGroup 6 0x57725cec6e32c551846324861082430f1409049e1864a5b220cec19d13c1282e36f91d29413564455b49e3879e035242bc2110feb161c3c34795873e594a3a7c5831ede2c4a387c3132d050b061078aa4853f13dcb7791b0841f1c3c1078a6918be0a7c09f93cf10d2219c3e0874f0f2a0ef4c138b6b031e2edc1604795a79e21c44188867223221a40938bf92c562bcc1398bf72e3e4ffc1d5820b25091d3e9e7886713de44045b58a088b971914374429f98be29a49e7886722320a7c5dc86a717790a7e387820f14d2317c14f93cf10d21eac5f997d116910a7e9e788690d4e2814505829f024e58ac4de429faec218843fa420f8e1e04fc15a820f0b96317c9e78887053e21a443388730f822dac3ee98271412063c6af8c248b9704fc5e08b9d13c62ea4169c2110e9d0a7e5f1959713dd083e3878bbb0d4e04fc15a812717ea4f3c44396d110d2219c43984d70f821ed43ee8c5d0636215cc2894ad068a0d040f4822d05b60a7c2e5959505a60fd410794852c561e5414345cb8d22049c61085cb18450a7e9e788730fba221cb6884d710d2049c6298a0b184e3a3caca83f5053e083c2564c5d824e2fe45f986451d1d2fd6348813f024e2ffc6388c590b96318a5ddc13f17822eec5ce86a1177b191411c4bb7877a4f3c43487c116da1014afd931b048a3184589470f976e317c38793cf10ce44646958a9c977334ac62e470f8e1e2edc62f86a717f22ee45fa83ab17792fd694292549773082cb28858717e92ede387813f024e2f045dd93cf10d22ee41d5962b15ce4a1410586a12ca2161c5db4bb9827e2ee2630c28103a9317e09f8aa6987f160c4974bbda7322fd2387cc3f027e0ad45de8c5f0e1e4e64611470f835a0b4e18d91152202393c3a794ab10d221cc26b87c10fba6144bd6925d05a61c3a62fcc3f17f2191494b4bbd827e31c43228bbd18c530fe09f82b517732ee45e04bbd824e56425dcd399176d2dae1de9119245621542be8b6b304d2dc62c1922096df15f45b5c18d1be52da62c18f8c8e1f039c38747ffb036590a160d5a718c90ad615a8ba9056a0b045f142b59b220eb461f8bc084bf36bc9ba413f84be0ad48e7813e8b9f0b2c8a78e64827f0ad412f85cf0ffe151c09f93fc96231a4ca5a45cf856a173c3ffc2b504be399c12f82b50d6a2da43ff8b1096d3220415a4b118dfe1c041f280bf05d6370a440c6b50e0249a47204837906e1c023ffc59524b607fc6f942b58ba60ad43c4c39d07961c6e38087050d0e1a0c9038394856b1c6c63785d304be4a443c48b110dde2dcc9268bfd062a283c58c8647012a22046348503251631cc2d7964f0f361ffc63582b505020bcc31f865f092e5752440cf5d177e2ff4349854b11012c4638d8789141e31bc2e9825f1eba2efc5fe869330c631a4440c4c918e631842d786b10afe13ec8c347899622174a38dc5d31eba174c38d8b6b0796539c3c48aa1024e1a4442d886b2a1e2dc45b447898ba61c6c1e594e716d6097c09382730f1231944408c668f13174c38d83cb250a571c7ae94e716d6049c3c48b690d4e1b1c310924696d31a44093924f17791e261e592850416313c62e471b96de19142e98f5d18be2dbc2e9825f0e362da472481270d4e4a2c3c48b7096d3049c5dc8b3d15ce140c2ba96fc8e3752bc12f812704e62fdc5dc84350e362da2724c1272b7a2b5262fc5d31eba29ec5b78691024e317c8be818f1c9221e491598270756539cafb8b71824e2dc4b308b169c93049c59e8e4915cd45f612f85d322fa4a5e353812729d545f634e917d13c5317e2e983090a96317a945c6bb16671704599937496df2dbc945929184be174c139830918bf13246854b6f8ba6049c5b78f5d2b7a2eea588d4db04bd174e5528a8b1622174c5b5c6450c9225ac58a45d39622174c62f8b6a9103188c4404b6b84be00844d645d3824e174a588ca8b15421914550929114f6049c5b59151049e5644588529195424a4412f471b8d221c6a948d29118bf1a44093887b109a20c4434950f18be363ca884b6b824e56445b54c5f824e564462f5291b0de26b2945c64916294a1ea8a8556906f20dc6ac52779ada14ba934c2072d120f9289fc0bf227d1c1e35d87069d8f101c38045078a0e3b1c25584a71d813b1e84984b51d89141e76390ab095e4252282d27714a90f262bc93fd0a5e14d4283850508aa49a402983c8a5070f6c8ca527bae7e115293bc24f147d49a68408454a4ab2e7457995fb1691494e8d18368a49b2dcc1278b18a48f0e741e598b3248e35f438087050d06138431d52478826088c38292e50cc148e61e59239247b4e9438052398796001c10c93ad29ae2346341980a84bf097c54d460781e2028a2e7c6b52e0e52bc4b587011c820f7c468425f84be2a8430381270c8a52bc454885b047a18842e748d18b320304b8d8cde823b234408e4fd191a23f4277cc8d11df13d264688f48912b234444a4d2191a2348248ec8d1123937064688dc090cb2344432414b91a2052a11ec8d104794846468921080072344001522f91a2600266fc8d119bd485e4689756a41f2344c55520591a24f22900c8d12e9547ce468987aa3e3234495d51ef91a25a72180c8d10601479e4689734a3672344907445f91a2117a4b8c8d112e146a646897aa878f23441e351a391a25d6a8bfc8d12d19))) (q (ReplayFast.packedGroup 6 0x11146444b1f8c922c7a5cfcc3717ca0ec41da8b9ea49f12047e2524d8d2656ca882c47b2826034c12050eda35202d2865c02f0aea128c1a94c158dc21b8c60a50c58dc21b8c609505389c218fa78dd6bb0add34963718c1a9927324c692857f19393c6622490849e1717ac31b4e1f817a0fba70ece1d1c3e120424590ca9c3b431470e8485218538ee7488999090239f40008e3b03623c2a722d41327c938ee78c84811e3538d622493de891f123c71a84890916391271ace3b091a4412710c57908a11ffe9ba87ff1f15387e70f847d1c4137862c38aa69bbf606cbc94ddd9c6a37f249bcddf126e37746f05047a08e17e42fd90a8a08f40ac2fb9036a08712d476550419f165e4c31b4f7d8cb6310c31d4e35a05612148174e2ba29a4f923a6ce2b0e9a38d2729c63d0c7e023491b448fa1da438c2478e289c7f114405d4e15955e44045674e0587a6337a701ce031c0938268349067090238226ffce151bfd182e74d86c68223044420843478c160d1a701d04509024122700d7a5156537fe6ff8e02925f394c4974dff9bfe11f47004e159c2a122c24290409c2b410c8234899913238fa49bc48b09023df242fc85f126e414c70a5247a6463902922c63129c124de49b847d1c1d48a60699228a47342a481b85fb218119ce34a8861107a11242ed8673293d487622284909beb37dca258df4a42f15dc9f9520f827e2dd27d9c6a50d8d34fe7d98d3f2361481e32297a4a40b1b8c42d51f18dc610d28f7d2591bf947b6223921c940b284c50c846514090ece92c9367059d05261d981490685361e8fa97bd2e36462c6c393b09ea73d4c9f0827ca3c7192422285e8886711dc219852ca3a71a5cbbc50639296418a693c6a51a4d1fa631487e89107036444141d78cca075a21bc4e1086d0dee070837a9d0307fc8f6412b8aee04aa638c13f18e134d60408e8086b30d6469a4dc5821e3712155c6970555459616a91649d1b01748f14d838dbe528239ac4450e69075e37281d6869f0bcc1a74ce381ce360a21bc4371d192fa65f48ce2a39f62fc90751c18d2e580a8c3d68f2ffd45463719150a2fb56bc68051479e2e47c283fd68f23dd413e22296b50e923242291c68f24fa148cb9b40dd80fe03721eec3df07ba41fa7c4d4c327fe4b64a52418980ca29c2088c189022236fa783c18d03713a2e09291529ccb1a943538bcc8223062c08881889b37366c37f4e31876a293a712c6a70d462f626e9d2432bd62e8a5d2ce55056e19fa577caef1749370e783984f1d163e220f9c4d703e53636184923886970d2c1634c63825a52ea44ec0ef0595226644c8dd31c4a12247184725876a2a9a2f4cd730cde144a039d11510e61f7472784d72b2a5c440f3807280cb3994032427589f622720cec5b911d218842f6861704ea067208ec69b0bd204721f0c3e12a7106762268c6282a71c9468d413582a604d40ce4c638b72113c6314d7b9df63eb40d88fe6987f53fc13c461b8c424eca2f9c621268517be3248ad88b870844baa44718c9226f2216c64915a9047628e868e80cb047436185c3004a186c03286a10d9210b44388a8b106226b47b58a9c885b1a8431384eb1572161c8bb4365ad9e47021a5d2f30595019636185c3004a04741a58c3f02a601942388f6f06ca016493985e90c790d9631096a511d217b434485bf1e9101960a98621085a3dbc2f791d909365aa403293290bd901961b7869b11d2188434185bf00ca0d922f7c36f0be617bcb518b5b1ade1a2c341804d06cb0d940c584070cb930fe1b7869b0c4230fc6bd85ed0bde01646c6904f0a560d8cbf7982b1b86198a6bdc68b228d30fe310836f1ede30fc2f996a31ade01340c34c3f893636321a5c6210b8604741b78f6f0d861a6c2a4834b02a605540b28471187e14742f493251ede188420a8305061a196c31092112ec930fe36186210b8604741b78f6f0a920d2c0a984712d520594090815f0c3600942f691530d0616fc1b283ab1af630fc4434d7b8c4e2a144db8d7b158111c647486210be617bc227920486970dbc34d84712d520d2c34185ed0a4a14a402c904f06c65fbcc15974d030111c634d85f30bde1474345868308e10d961b28279060a1972827d04f2ec2096a8a3c683069544069ef8ab89b1b061c6c681849edf1884bb0434b86d20d2c1b34f6b8b0e5cca78ec2e93075186ebdd8aa68697413cbc4411d8d86170c01296452b9a01642dc86bf11d2188408e96a50c2e09d4631411d80b216e435f869b11d21884b558453085a1524214861b004e51148a3811d0696061a747c0c101a208925dbc125176d3996474862119c12ede5db914892db13d42c39245283e5b9c092814512d93926322884c98b7316c56540c7818e1d5262dc623159d086610c84108b87170c4a5c94b18b6252c5504241848218fa6e1c1850312012489c4db789e248cc07f84149b5f06049b285329b230d4c089857298e7161c55b4c6facb6296a633c0bd2d6d1e0e1d1878298cb1a74281868e98c71a746b6921698c31cc452c4c5f87c2035262ec3d707b20352629cd9b0cb527be10889ee984b186430b84e32e9d308e1638e6505952fe62c38b268b872fe435f86210b863c7430a4bf98c421afc7b5953c97eb006c04d8db6977b61742974bbb8d42160c8bb4bb9840e03525dbd60712c52ea619083c52a6a) (q (ReplayFast.packedGroup 6 0x456c3c492ca967b08e42f480cd2f1635fc68f49e9825a52f490c86c48bd32cf42f495cd0c365e2c21e8daf10d21b1433586a318c627a26d7c8090e62269a59ed5cd0bd22d1435189cb019a186cbc5843d1afe2cf456986490d8a21a43fe84eb317117a630d86a71b5e1b1443488090bd20334bc5843d1afe45c42f74adf8c922b7a6d7c6a70c361b1443488092f1610f4289866f2d2535fe1848bad19f6197a6a1c3cb253517a630d86a70d8a21a43d597d1101226c4b5a89ac892b17a4bd28b7e8473033411c8bad04e60c242dd92ba847308e430d95cd1d361b1443488710f561ff44188495147e268c51c84eb299616ac0da978b087a5f2425d44958c36573474d86c510d21ff424a89a714d219242758d7f3171125606682390c36573474d86c510d219243d595eb049a21c4418886f0fe61ff41f892d52f1610f4275975523321254c5c81e724d9048ea8984090816048a11cc0cd0c36293c3538238988b4cd432f4c17ad9e1a6c2dd978b30164cd429284f11be6544cbc980bf034600b414b42399a625e9411c8a630f1229425ebd7a52d262f463718a888efb0eac98d4657ad5e5792091cccd26d60602066c6c302460334bc582db07ce10f430d8bd10cae0ddc362886910121df42a4908a8efb2e7c8b8826c8caf033432b86c302465e2c16d85bb1e2e3cec22685030aea0ddcae692550d8231943be852917ae046c08f8df31e36319c0fd8dae97af3964019477d87ce422c390d0a3056b09b415a846515dd195e066978b02460b6cb3d86c307ce10f430d8bd10cae0ddc9f287212266503475f9089096e1b1a32bd7932f16048c36180cd05b60f9c32b859706ee422c85b826d0afe161c6228bd7182d195ebc581230a4a4cd4ad293f285ff1bbc16740cdaf16048c06682dbb152014c11540cd8b76033471582ff282d097e16d877c819b097c6a185bb24aa1bcc36183770a92400c81890a3217608a426a80cd05c6180499686569f0b4e9c7c2425f824616ec79d98a925660bfc12f52b3824616ec95985750d363a6c3788d85315e15f42729176a5ab049cb49420184020352959c1230b763cecc54978b089a5e4c1468f85a5664f92091d5cd024533fe8918ac482471b0c1bb978b02462d6c6b78cfe9bbf17a47004d318c9228da630cd1f22e231844d84d1f8c92290267fd16f27ca46a42a4804d0713062c0c381f702b1048e78b978b089a113c1c4812322fe32fe1d4986287135e2c227844d0b763c5c34d81230d1a1a1c8bf863b094a034ca44863c82471b0c091978b089e16ec78b869b0712377c6b6972a95cb4d9407a818487131b0c091978b06ee16ec34d934915c9048ebc5844f089a53d42dd86c306ee3c5c30d863d268a152c281857530c63a6c6c283a9071215f414a917f1a424ff4091816502d233347c286c719fe347c698806f197d3e1674d92d522ed3b263328f8482470a541c4812300652b961f3978b29ea3b248458ae5012a277a9a4c51d2e55377e6ef8242a1db5aac8765345a7ca4cd432f971b2a754cd689993e4939319244e4532b8c922baa994c6a10dbe1b1c98cc64526314c9ebd89792a63b18843ff53198c92291a03acf8b00ea4dd298bd79327ca0a5c069953aa61f1b2443487fd0d8e459c37189fb2bca2c0297fc0992aa9317e1f18c5e9e070294051801b1e054ae695c863ea5f7074c1c78700a5ef26e404a8a4a937f1aec6dc49bd937e2704b5a89bc84bf16ec35d825ea57b504c31f4c5785224af462b41a58cfe069297ac3d329cd4bc6353831b29514bb6140849726414bae05f830305de0d2a88dc6bb26ea4ae48af4a15a236284c27d8a14a5d31c0438286832ea14aae140918ea23713dc27a8a1c9933112c88d4bdd9b3a4aac5d146b18d622f3c3578bdc8d631ac43598c98a5cf025459452d78c7e18ec341837ca5a716ecbc993e52596128496952d589d611c2969c0bf09e2456a965d46316b60a5a964c15903052be637086e315f14b1e4e0910f13854b0617f8d0e86fb0df46aa428597ca0a120d3c0d1034d4afe34992ea9aab35543804f1597d608444fa4c89991200ca73ec6890b8a115429940019cfa3c5400052a799d620dc95392bd8d0618f295dc65f2fd618ea781c0bd03453b5631e863f0b8a129274ad8a9009e08aa6aad33b0dfd353e74a8ebd1b9e3aa47378f031da932e66a781271aaa121465c529bb0661c12644cef919110816102936b1be5029e322929a8117394c0459237014e00ca95cc55b0dfd4acec0684a50e0a03446eb5297a9824a5a956c66724994aae5e997d317994a9e32e865b2f6200c41564837906e1bfa952c31b075a52aa951c64716e14a762c18774a537192459a4ca38dbe1b8465152998d26621294bd23718c94a46bc187d70f8255dcbc94f65812a3d92934c39307da0e4c0ff83988e432e7c136872119954956a09863a97af0eb45eb524fb08e196a882c47f21091e8ea0987a322093c668438f19140940ee86b847f21993c2633287809bdb37b49278fc28a13067c2bb8509094615ca608c0d32b352e862fc85f7207510ee3428683087514464309401293e20f428847a38b8a18ea136c26d18211be635686f90f462232136c26d077a2e845f346f78dbe1bda73bcf091ced2c7e3228b1e9e133c24871848321b9486e06080d124353226251843a986f629c1634be5888e) (ReplayFast.packedGroup 6 0x19141028a8895bf26ecc098ab28953027c4e489c102460c240ea88f50502306c2548a310d96001c43483ab0f824c6a254d813191609cc650818f2eba4ea204fcadf1382075404f8309043e102494282ef07de5b3c32f41a5852262a416d8e950036454c9dc868b034a4fa204fd7a50c8a2b7c9258871106221a440f87c10f565e9409189c913822eb40ea8281051a2bf41b7809f2b5635fc57b915317ba61444fa84a918252bf60ea8281018a0eac98d8a8295ef2bdcc0989f530a2367257bcc0330a22f12579c6452c65027e04f93391c3e4a124e4c9c914c52b8e1b7812095bf270418488f495b302fc70f8412939327047b789c895af46f45dd49c9a40e2722509c309081127260918a5c938327044e48a1315ae0194b948a4c95af284c5314ad383ae4ab43634a139382048c50949c982462b2c4e081231391284e03293289393284c032924b10e220c44e48b149427019494f42dd878a0b724e4cbf9233127064e4931d138127f66948ab2931f53344c749eb9bf212047fe49e993d60aca4e4c1230d86418c4e0c12326522934565972914c512a65dd93ff095206bc9ec499fa3aa05cc29a4973a7364ffa003c21f000d24be51889e9172d103e1ce8d7d078e103a2b8c089011a15c2398c01d04f5186e30389810cc5182e3228b1f0c922b74c0989c48bdf0e84b3f4123ab9a033606685ef02465e2c2dd86bd0d360f84bc987010c761bfc1ed94211eee5a14a4445ef9b5e048a24ac3ab05e60b12091c0cd02461af424a869b1e2e5e2c2dd844f089a468c3478c651ada5e4c14a828f106d1496690915282475e4c30d8123092a5e2c0668f17089a113c8d185250e6230b436288690f8210f42f7886f0fe60a041478d6d00663484961818d2752400a2f7cc2d0d8a21cc3ee8867223221bc3f9860b0bde24bc1e0975916b124be5a4910d16a517be5a68b5d1abe274a292c4952f16048c30d89730a4a0ea4c3189c08a4b10f42878cbf2f26192461686c510e220c443787f3125e17bc4fe8c2d0d8a21a43e0828127521494509818f1391149661686c510e220c443787f310d21f043d585250bde27f44cf93a9142652040d797551635284eaa88a3c93fb2bcc8868afc8bdf10b48868ade8a4b14942f78b2b2aa22bda4e0cc2d0d8a21ac34897a519fd26f63708b30925f24bc5824973819a1254091978b268a3c5cbc5844d089e567401982952f2524be59589c1259e5cca292c649160912560668525092a048c36187310b765e2c35e869b16b60f843808f850c761bfc8b78d6f01163ddc2a4804d0d1e4c941a481868e630b6cbc545258a4a30b430d81230d8a219c88c886f0fe61254bc582db087a1cc44978973078232348868c5892e730148868bf2925f21cc3ee88690f821eac4b98c808e6330bc619910d18411496616861b0d8a21a440487c1092a048c30d978b05b610f428991710cee1cc4292892f23f65d024b9cb77142634fc600492f944a604c5c4473193e227a45a6452596ba27a44fe4495af16048c0668525092a0f6c39847bd9eee18ea398d2d3268917a64b9863a8b3f034c3de4525819a54e424ac61b185a1b1443488092f1610f424a85250c92377a292c9bd0e62290224ac4950c922b5c8b88ad888130e941b7928e87ff1a246ad4239a8665774a4c8238870f0dbc06242178af2006c0a08216847354c41b14205958a3f5c4dd4123ab9a081406685bb070e5e2c227843d2766186c34d86c31eba08e461683ff26ce629431d98a3092e10243628869103e167c29285290612048c9638649261d167e066978b1eba16ec102925507fe4d9c1b793350b2e42dc85190af1c2e12144974409af265e2c226844f073a0f1414a9187255d0ffebc58c45040b5e2c1c3844d1e2e033422791a30a0651142f485750b764ecc34d86c304724fcc2cf83ff081218ecc5184a106c608146be459f8b761b0cbc58387089a3c5c066844f2346140cc0582730472319435e85e90aea340c78d859f17d2305c32f460b96ea2e648868b888bd30e741e29433052a473a1c3c0cd0d8617a436182392f1635bc305916f2d5616ec34d86c3070e544c8769327009a602cbd79768870f5e2cb5585bb019a15ec1c393270c76158caee4387819a3d7430592d1078a0e1a2f4c23915a50e1e36183872f1610f430d85e895a716ecbc5869b175a23b40298951250a57641a4835124f9182e1b780cc8bd31b2c5eb886910123182066cb3d2f1616ec06685790bd206b430d86c32b9a08e4bc8802507420e9c9a2863d1b0a0a042be8ad31d361b14438883110d21f043d5854b0a1e267c571860a933f267c92193a92636010408381eb2aa52b8e3248ae295a72cec5698b3f0dc6369a59ed08b0d86033459e971d242d422e06685772d0a2cf22f4c6c3019a17a4b8e908b242f16ec31e828d2f1608e47c28024a11703342f48f3b874e485a715c5772f3117a671585e92f16033430d86c32b9a0e1c9a285791b0a15f435386c510e220c479d86490c15400e53f8a7b221a2a1279dd199147d38ae0668daf8d8600926a1c31b07052cf606686c3070f1a6cbc58239268a0e1c969460ba332049c30545e9819a1b0c11cd4db074a16ecbc5869b004a556c99a863b2756350cbb840cd8c36573411c85e92d421b1443480cd2f1635fc59e843d0b761ff4bd28ab32f2618ec24b84b909ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6862bb972103412d7642d950924992d364de8894895312a46d249bd80624eda22fc9bd08bd194e2bc819f0ca60504840915291a30f541e991e711a2337a59dc5c91662182e18486c3013e182c6854b318b92215a57ad72915e9215e12e809e86fb0df431e45538b06215c2a94b27831e529258acead0c023ba2582d0d10c0240fa57ccf8b3036343a4fec5af238126f614a907e925f093c57c48c5afb253e242bc1af27fd084e2e482128f0f161c50e470f8dc22b12305cf8b26ea0974148828d056e572c9d592332d9e4a144df83ee84ff1a9c387820484270814122827f04261914462862913f9084e1098645040a091491f931d14bd09fe10986291516084c10286212ec20972109c645040a091456942058246027c102827f00ca084c3058b5d0f0e1a94362887110621b1c371885721ea1af47f689f490af048c102809f042609fc30580650f0e1a9436386e12f4a24bc5188b2719411e1e09182050426027c13f860b00ca287c5ae91a507565e94a9c8c968c17019461d8fb32f4a1b8c624905917d509fe10281231802182c42b89bd0dbe1b845138ca1042209fc7288786937b048c1028e65042653aa42bc8570c16048c1028c011cca084ca7586df137a4d845828b15164e18849889581024a21a48a987fd087a2cc2593c6df040a048c1098bf9034a084459a878721ee2dbcb234b15824608141098c011cca53ac36f8b4d13792c165ee8c8b19ea44543ee8871106243d24dec123040a084c732885729d6279c5fa8dc70dc627d44b58d9690af048c04f820517ae3002305c123040a30041098a1f179a2e0cc09821118f6182c310885719221b84ab5967c90af048c1028a1f042656f43718c0d034a2c9c04a9677024a4ff48a994f50feb33740be8ce68c17048c1028a1f1cca084410986c510e220c4baa92d484870c9c12145e98d1217a2109c2130c92081404f81230c161fd442b832100ca048c4de88f5092a4eba42bcb0712d631223fac123013e081403283210fea492c43987dd0ba608140918b1510ae2c9a3facc3b160e4ebc2c3942e8c17048c1028213013e01945f987f5180a2cec3058b050d4a2d36362887110620844baa8c70960b08140918c0d192e1af4c0982110e0231ec1d58b4d1b12063c648460b8246027c102821300ca2fcc3fa860b07522c140534b3b80ca287c51886bd0e021bfc1d5857d16753016102812313ae311464047f5a496219c88c8c05184e30bc78a87f51819309e5a883b118c1301650f83c113e92fce4ff8c3b16c22fac35286c510d221c4404881f10624df4be98c31188215d46028c491b0a15f45f94c058b0e2fce8cc8c268427300404f8649040a048c6028213034a2c545938bf30422313c3c382650afa15d46c24213813e048c1028e65042631643644c81ab022e0a62cc87110e620c43ee90f518b1311643987dd10e220c46224c61a7322e0a109ce6513ce287c4fa95812b32463c1d6886710e6084c3da87dd2ec6489c1fa4c5995e24692622d0f5172d30be43488730f561f043ee8d3e982f55ac1fa4c05813e048c1028c011cca19246028bd70d9221a4433887110e6446441887dd182e604c5ee8c7b2cc643d46454c179cca1b9434889e7143e285cb31831309ea28c442e896b0b5a27d4955863c925f24bc6454c05840a048c58a8b1f15ba4d845934c01813e048c1028a9297f31b7c6924bf5a2ce28c25f9c0a72b2e2baa5f4c3210ba52f76c098bc497af2d0c6a686a72ca24d3caca857d07561c145cb4bc18d164ee25aec6910fae1f64764884c969b530435e806507c21c0438583ab07c6395406a865f01e60b24140975e96771a9438f95e122ed2c1635e8b4c937b416405345d3a75e470c47a443585e61c7a102c205086a416421a820500ca048c2e98b3b086a019432281a50f0210f4582812522a65ca4bd289bd1781174e5eb8434840b0814322843500ca174a102cb5d086a191403297a50f022c1421e812517ae454cb3d820497af19140328781089638022e9c09f02461b0c3c084470ba52d7621a806514a21b8c5ae4bc1ae525e948ee86c696ef112c52b4b5d8c8a5a4a5a6c69d30c620da59ec54b227526fe7c5981b137d2cae1409740886b048c04f8645086a18a454589fd8d8627f45348621154e1b7c348884d0fae55acb8844358c8a5e943c084471656049c21a4b2b813e048c3618b2a967719143c084472f4a483a383c57d07561c1a598cceb0cb6125c6554b2b8ba62f023c0c6910f02199c33294b48fd719143f584471e112c5632489c4960b365433286712b19090e2e3824295fb140c86544378d1210da4b6c6ab12d91e2e355878a95ef017c6e243c9874e0f220f9c2e503e515c61d38bf4834315c40d047cb8d561f2a436c86d1d0112a62408d98813f027c2548adf8c422996675865d06120c14186865b24220f5438087050d0e19ec6c585951fca4a9a4fec8e90c42239483144a9813e3d7404f84a903aa2eb409186c330364eacbb080f32616441c31b49c98d8618da254c09f1eba12a404f81230f1227f498c89c893fb027c0918789263229448f88a4e93935ca451d91f114712706189831514c912a604f8f5d0246027c3c49319150647c4538409f813e3dbc4e04205ae461b1a04fc09f13820e8c254820529b227f2102c09f095227244e0830903aa23d41408adf04e6) (ReplayFast.packedGroup 6 0x2a9228ec309030f4a14ae597ae81bf05442a18635004a18bca0981232f1654ec89980c126ca4e2c0c382db175a0ddc6658819211e409c8438e0d1d7e037c68a4187af1605442a18635004a54ec06093652f2616ec09181a70c5e1a6c48e9317047e2d6c0c386c10a45061ea9d80c12716034489994132e561474a9281871a9e3d0c32f4d7da5ee5dec5688ac30b063bd248ed78b02a2150c31a80252a7610ac0d3891d089e35bc2bd93f29adf0304069839d2bb5247606080d3123a576a0d3c635004a18bc34d81a90b765e2ca9d842b2f26034c06881a7222e1b0483541a98bce35bc0d3802f2e3a06a20d3c4a52772069a6b7d1d92242595c2524ced820a3b8a3b9c5870ee5150e32d84d90a4b13c407f865c80ef038403b425b952e2a1c1d88ad082a31c1427081512686196c32e953b0b2a451a0a8d7930a8608cc2f585bb16661c0435a870509c21af4343808d02a2197c12d83771c3e48cc3c4928528c5096e32f87010d6a5e4ca7386bd22221c14b67859924665d1c29285491dee3f220a8c233056e519489091d904b60874c06963b202616542a48fe502b20ddc0a845438b762ccc31087010d6a5e4ca7386bd22221c142709413011a1a6c2f881232a7650842b485950a8635f432c83772ef6206681790a12efa42d22a1c43d0e021ad4a7386bd22221c142be869f0cbe139470f923309e203cc2a18ced06ed150e5668aa514ea2aec232910b303e20642a14ceda222001c9429513052e00b4b5581591a9e14a46764d4f959a2a944dc8e5f157533b697b8d4e966724f42f891d526ce197a49ed2db25ba197a472ce0d210a4224832893d204d1e0694283a31139194eb229412842f018c04284cd0fcd08261149165311104ae31987fe80eb1724361812b0c42019431485c11f1601d41048c6505820e841c5865280eb04ac31088e911ca1a14343869f00ea019c32286c910d21a445e8884c80eb04ac310806500e904ae010812b30de1afc599412b827a3e2cc0d8ced167617249ba85790a6610f4c11930310ea10ac8d4812b2a76034c10b829126321e0210bcf8b042e36c414b412ba6ea1a742e08f8b303633b42bc853330464c0c43a8d6f0d3e1b14438883123520134361837702560b04841820b2ea935be30f868f227604ac1954ced8d0a36e243ece131c32153c6f4421d846608746f8887d22f633b46b780250bce4fcc1e5863b0aee47641569057094935be119887d22f650dc6f8821d1c0e007c02a80510256074c6b782ad18d935be9a5865e90fb37c410e82331ade15dc12e802527e61c1443e865f1b0a4b926b7c21d04ba00949f28d6f0e093dbe977865a9ebf123c97790549be308741198def004237c49a1825c9be345bc228922f19d6009210ec25d0c6a37bc0109343043a475a6f7d4650cb9366e6f7847f091a37c26c2d309017e518c0608d85033e0e3c7408705004a381c00f84a518d9361605f9463074203cc07e81d903a615dc02a8e0727ca47641564263a95e33ac32e865b01fe13641318d850c7a1a0c6cd87009b0b0b9c39e85951b0a1c142bb83df28c60812131cceb0cb6136432e80ff055a3b54018801f08720b9c39e829704c60f7c1028f1587421c6a595c62f0ffd008e9f4868b0045103633a8b2b08193c3e44883c09e131a549104ee9a6065122764c0bf017a0f92462c869103e2312761c635027d3ab61c6944e80231d443f1853b09a600444494e95807a01c4c4180e11f6d3a4e0fc81fb24b53a0e94497729bdf3f3c2438dee9d0345849724e51aa56129271ecf5f0a61387e05f933e9adb35b42984e018ff246526efc9991b1212147484dc99d8637242408ec09b8b3cc46ea84811e5d36be23b90a293d727ac7fd4da780ca0fa26d2d3cd24be0b2a6cad84720ae11e23e7c7cf2f15362e0008e9108fa36267498f911d263a0c7874d7f9c720b3a1a5d49904f2605405f834a87275264bc483928e9b1d3471e47878b061e1a3a6c74d090a122c86f45bf8b7e095c2f8489d913a0d2a32bc6492d6a111432b4d6f887260326adc0ad141d34961d889f89a431a6c35e87012f261bfc9f283e307b660b427085658aca1662593c12d164e464ca614d0f8c9213ac62c4afda822223a233c5030aea16ec6328afd08ce468a681c04b02d2494a67fc69714b933d667a827899cf28c46738b9699eb5ae43aa4ce7825a322a66fc6931c912ea614893af07f20eac44886fa847308e435f8ba899bb04b45584cbf964204b44e34b5d8c8e2d72580c6df0dc62c02655c3a72fcd328635486ab157132662c386ab0dbe56e49cd92208a231a4c2884bd18dbe2f42063c6b90d32031c1b143338dbe56e2047cc990666091416782c7011e0a040de93bd263532663d487b124561dbc98d81bd0502023c1654c898af20504840985484330e941e78218989f11246274c81a2a6050409c9237191131c62248c2698c31a4c64c47cd888e1f343bd4c458c8e3112090c321078a62740904c598dbe47e2627c4650d5e5c14c2d4bf386424eba2edcbf30bb53116127924c986313d43578678984f1aa4232858730b51446288866d0cde53742f04bf38cde2fcc41f4c0589d64f7a600c44b191d2fe619083db275d2fd635e8fed106d2d7636f824f0d262d72147c28f03412fce407961895cb2b940c34bd78ffe418a1bec6850d120df25b7c13b0065)) (q (ReplayFast.packedGroup 6 0x408c46e903705b2604481784b52052408c14c82a5053a3fa4810805924f2381a70cc8dd0e56341a709c2d9206d37fe26a902f1be312ac6e1d14d2059237681888dd0182370c98390289b871354817848b1bfa36c60768d89896a3a7a6c2c4a72059237626a902f01ae377481580f701da03d403184c708fa120c8118e9f1f6a40a481a807f11ba488c81b82d924e2078c6bec1691ec1237602684ab205a10ac46e84530a523c9a46ec4551b2617ac7f444d589aa40da089c1ad03623e5c08988dc99d312bc81444d581f237f40798e9f006e035c6748d8929e201c46c4902b09aa361481980ff20460b6407c8dfd00ba03cc74f807f01fa3ed406b87271afa20cc0f08f969b1333a481480f31b123a7a6c2c0fd1f6a079c0798e9f01f237f426b80ff204633a4814805d20fa1cac6c294f11b134534257902c9b0b341c6fe4d7d8e52488c3938ce9205203fc81182d901f237f402e80f31d3e01fc07e8fb501ae35f46718833204e078c7b084af205a15a4bf881ab035a220c1c7c38f204135f626a84d1205654a48164ce9a06211cc81584d501fe408c16c80f901e63a7c06b8ce900fe37f401b8e8c99d303f47da80bd017e079c0f281e103c640cc8138f971ec234dc064943b18ce15740af83db26d633a41204d7b8d6a390499d87008bbb093c2ee48199032490a6b7c19f0e1935760329574851f0e9c16782c701360a3a6add7430f524644915939725da4ea26a7ccf90c7d34fe345871b071618f268ac6970dc61ba43e49151048a083498d82f3050244d266dc69519b50a2e14582ca999718dc5324cbf8d5a0ef45b84c75843a3e2a5dcc6df2c6d2b8e34b94b08e7317ac22847258e4a29a2258ce3f027d0bd6761955c855f06cc083808100c6135416c87430eae450c0c942838e7212c4267808501b640643a18215048e0a0c17a82ae8fa313745dc441381064d02207c54b0b2d0f1665f8ae08727402483882a51d9908e611c9433052657741ce83c50726103c1868fd115c5103e32f91b308250b7617284d7252a1bd43e8423985ba0e4c1e284a104710e4e1ce9433052a0c849ba8393078a18ec1b7800c84730dbc11c41c186de0e749f985bb064262f4aee83c525a2104418681f50382103c31d84a104712efe109965c969309140914b19a77a4f0256ac5471535284610390e48d8f1ba4b0e86c6939b26f425241218d720dc409091b6926f1ab41a0973b10a916e62dc86310d6e185c7b380d322ba51ca48eca9d11cb5f7c1e04819848a027a2cec8190189149e31a97608a4721a412294c4893f0eac5f94237873a0a4418481d5184608dc9dc447180ca43ca216c5c126ea4534a18435d875610d4611434b8d0a18c436a41a98a8e4632054c0a90a86069e31a81231549061e3ee87b30f9234fa054c1510a8618d4012862f0c4202342f58187034e2dcc5ba86a10152049c21686c6834f150c31a8aa502a2150c310862f034e21a40c385eb0c6a009404681a908e202a612c8257073e4ebc1a5917f094602a20d4c5430f561a5c0c385e70bd60914093862f109a0cbc19a8311024a04b49d78d5d01be454c3248b0e830f29ec0c3824502a2150c31a862f0c42490c3d98873034e2a920c3c1510a8618d43108b7316ea5e9421695f9030e150c0a88b750c6a2dcc310802513a22d2492588730fba357c5ac40a98152037c2a181510c6a00940d4954b0bd6091431794130c421a6c24f88e5259a4b6cbc98281057a1bc491992850b3a48cc27283110af6148c293835d065e1ecc43981a78d8a492c0d3435dad2a0d72293c5271c761b2c43487ab0f820cbc4e789dd2e822732293c125185a5634b4a91768a47148c48e8e3b0a4e324c6bd491d93b628d44fc919d1401239606f95f90cbd148e6158c6918ee2dcc5078bfd031e4a821aecb6d16ea2d645a4835d13a1147663b8c2b07622ff224fc08d0152037c12c849f2345069e3518c7481bf02a421c82ad301a129406f80c101a6197c1b7830e81bf16ec31e80d302a2150c31a802505fa0d8ca9880df28c6048c6be40df9ade5342054c1510a8618d4012862f282618840d380df048a17ac2f385230a3a4764af882ad094a034c06084c3242a18f4140927328c601546b7839506222394054885f15ce2b54ada8b1a8153504c42f84712c5e192404a97a501522dd2472c379004a197ca3d891d11ca387248ec4710002370c6c48e911332620c07288bf0e4e18043ae84b51d123c4c96c8e9688e311c4bd28a1091cb37fc05d8e3b02d624dc19d89a68a3b150c31a88e50a3a0dda472c2990a86037c2f581510c5e504c06288e5242a5c74afc8e831239239606285430c6a0544012862f0d3602fc05e80c1094a00bc47298ad0d8254aa472c39f05224cda291c54301be17ac0a8862f282618d429180c1094a10e414c830b1032031447292db0f2a332c48ed085204e421c7069065007a0b54240981091cb18d40628299004a2394713971d1996421484484b51d7d239642f8bbf18ee30ac1da88e490330ddc11192848a47150c06f85e70bd609140a881a70c6a00943179413242a4bcc29191d9055a1294069863d050249cca3180551ade0e5418888190cbe0bcca3d891d1bbe26e240ccca31031247658c8b73141e0254054481990be2c645b986971ab5148e06f8543242a17ac31794130c6a14741bb8c4310be) (q (ReplayFast.packedGroup 6 0x3ed407480b51e4e03247cb81570102041c0f085770b32081c81390e9204251bc81b902305ca3b6a0a5c115205e131c19490290836018c0a5842b0afa00dc7da80e9016a3c9c02184971ac23594c4188bf0e4e1f8c3ae82030d5e03247cb8081020e07840d7874b03264b64384966709f60c542db9184885700dc7da8115205e07b62d1903282970ca4814847d032900de0f6902f032a40c401b84c7206210ac1949029083237f4c4187270ea21cac072805d0006224c81980c902963e5c168808103d21f9a215c0b51e4e041401b441982f640c2205c8930a761d6c3f6932e86530ca41dfce9f022a047a194c053000647fc9ae842b30de114a04ec01b06524fa404e41f78ad2404c017980c80ef02d479381f703fa01dc7da43bba56a01c20cad14d2055047e818902f032a047c1d7c00326c9047e81780b51e4e37f425a9029075e341c39384ab0eba40b4046914d20560eec81980c930663e5c2a58d05023e3ed21ddc5a3002200dc7da43afa05e37c46ee411f816a3c9c0d981070e4e1ca43ae9223023e064a0f6c4d92465047e05a8f270366000c0f681eb2066409c2709163209a047a1bdcf61026233a41a3cf6108e640acbf697808507000c98592e52f0904c60f180b51e4e041402f81b5007e02140018d611aca4db43a9920b22b247ac3bb8133026212bc2879029009a114c972841920660a0c38a432381ce4ada157c10511250a7629d82359afa40c20e7cd85205d0646253902e82e31964811411fa042220c811411b83d21d443ae883323fa064416883bb066e0de41f29026816b047c001903102ea046c05a8a0302be3d840b89131205653c454e853b03634b948194171823e000c08d933920523624817411f823e046c8148171205e06c46c44171823e05c40d8c1cf03a24c020b8c11b02e240a20d3d30b29e105c674f8003095e5b3c70f92112059047e81880b50a91046e81881751bfa02d40b88fb502be3d842a4811b2056114408f902f06f614ec81986352eed047e00192e50c6a40cc81a853b090e2a7208dc0b500ae4c1205ad0310a5240a405a902f000604f499c8d88816b02d48148115205a000c09e9339095e3a7a08ac003188502d600180572d9e387c90880b482034ad468340fb88e640aa04ccdfd0102358cbf7840b204e408c16b8fba812f52cc5a6403782ca3d82001c003006d00f62d1902e800703ec46e84d5205e04547da8113000640a404b8dfd1d2a00f4393875d01323e5c08084b52462046c74f410182023a7c00190290c5613541a3902e8133000c81484d5013203ec817811f20263612080c0032052135408a8fb5205e02f40808d848133000c81484d5205e36c404c8f97035a000c81480fb022a3ed408988dd09aa40bc6fe8e95007a12d439392311d3e1d7408dc0f120460fcc8b090270a960d640c9810d1ec10266001902901f604547da81130d161a1c34688dd09aa40bc06b80bf1ac6025c6fe805d1d2a12d43958e9f01e218ac04c902320d654a4810902d098a36ca04bc003055e40a2001c0fb022a3ed408984d5205e035c0018dfd01ee03b402690231d3e01fc818931f2056018c263811b034e05d479381d3007e0ebc04b87331c2620ca0d3c1151f6a000c6fe804d01da3a7c818811b11ba26b208dc1ad036206d47cb8f270a5248d2089c1e503c6409c1ac8f60820306d408940779a3a3e5a001c1151f6a046c7b081e300da017407d84d5205e035c98f902b098e0404078902300ee1cac6d99021047e069c0428081205a3e5c08f8002834f01b408a8fb5263e40ac08080f12046017408d8f6103c6135481784c700ee1cac2eb411b80da017408a8fb501f6237426a902f01ae02f41ac811b02b2409c19181a71e4e00e498f807120561c9c263810101e2000c811902d010a338a0d3c15f206104560d390290172030405f9113204602f471c8e9f01ea37f407d86870d1a237426a902f1ac6341c393878d095640b421583bf1f2e08d443b81b31e4e045402b8033112a08fc7f49443204108d607d80bf01720a64152829d1fd2408411a805922fe0a5a0d3c0c1017e02f471c81a6875f03ec34586870d1a02fc6b18299053a41ac810407791ba01da1a3c4a71b85044e0898f2681f703ec81842af81da069e1a38e9e81f7135481781a71d3e03ec0cac4b5205103ee0ca80f51f6a03dc81181a71d3e135481780fb205600dc06b80c1009a12ac816842b077e114c7cb852903c23c9c1579036832b00dc0d384d50172030405f80fb205604047da91130cbd040674f8dfd09aa23741058e1902021d843bb82f31a0e1c9c03f84d5205e131c03180d71ac245842a584ab096e40b42b48f970362078410a819510660ebcc3941a791ba03b40788dfd2046344c26a902f006e03ec0778fb50c5640a4078902301821c9c39787f70f4e069c81a8885204e016c3799037208e19520d3c05311ba18b481688750bd6069a316c497016918ae0768dfd2056237406b803d00e21cac26a902f01de3ed40789023098e018c253902d01923e5c04081e10baf002c81b40fb806e237426a902f0182358c98f902901f640d46ff8e9f01da03c46fe902326ee1cbc253884b205a504c2fa862b0c5a175c03282131fd2026463a434789aa12d481740fb868e4c8a01bc0bd017e030426a902f2066168c7da8e391d3e03d46fe803701f6) (ReplayFast.packedGroup 6 0x132c1d58725015233aa265c4c1182e2a2a260caa514aa027c12284c11542132c53d92430f5248ac26a806514d211ac55391fb30a1135652a9731293a2a9c7ae8a68899f1a4436344cb89822a845528a55013e0914348812703825c745348a3f0c92500a262c6f3004913065528a55013e09142e48b3b027e01945539731047229ea25bc065249507360e693b2896b31745f941b1afc606c2255c3110d1d12761f18e54885710ac32e4473af260874091446baf264f94140877d02a10a2e1cf83030515114e7a3915288575edcaf14429848a081220dcf330da63d2a195cc6530464c0c19544198c625914a3984290b724832209d1cd0a8e0dd457286850a6103960728a0e88172c5478043dda5ce288a1dfcda90902367a021c03f0086372a1ddcfdf1faa12046fb43af9c6e18ea1c7ccdf10d10deeb9f964886c34dc4aa1877a868f08e459d432989d61304a80877a85bf061c37442bb8c6a009214ec12d19b50a0e2228a9c846b1a0cb5f4203a4b2141a0fed5e30cb507ee8a6850681cb286c51180e5243907ce5078bfd16e6216463441edaf3e4eca0c7c18f1ab5078600d802f224257620e7d71b301507366f7979283635ed4bcd41a795fe2ce41d88b0a832b2b3455d8465154906465278a39049e29c20b8ce331595052ec1f8d468263365c1089626823f31341088a348237067c2bb93c7274a1a0400b870b2fb60f7497f865e822b1aac2c384f50dbe1a54adc91df18b221ec37b922103ca03a440d84cb05ca056c29f411395fa598a084c43d0be5040627b88c481f70844a8d86cb07561c0c43840e59446119450740e195a22a5cb848a8681b35c6c8fa873c816b44f400d8049013336fc0c2408781360b2a03bd76f1c3501c6942870527561374919405d8762369a01ec635115100de2bb8d6e805750a442087b3065e19c4217401193820cc2007c03d2ff648e2001c00f205e03ec001400f806e40b4a749031000610a48ae91db001e3ed40b2800309c640cc01e8dfd08e640bc0729037098617d405a8f27007200dc81680851ec207c4015801120460b64746402b807a37f40729037006e40b4042902105be2124a964011a06e000c2719033007a37f407285f500ba003c7da8037205a021400881f3204d0046068840726960ae415d95111b4a57fc6084003801e3ed400181652061000e05a8f271ec2041401b902d205613340018011205e00ac814803d29e2102c0d8403d801e10647da402b9ec20044817902b007a3a7c0078fb50056036405a8f27020a00dc81684cd010a000c9728283206604040f8848701c2482201ecf61002240bc0078fb51ac6499467d4011806e40b40078fb5000612ac2538e9f2052014c476935d112e06b40e68f9700220394015c4191bf900460f4902b006e40b4008920b042e40dc16c82df20460aec810401183d2139405a8f27020a00dc816902b099a018c0078fb5010a224c819903103f605ec6fe8ddd007201c404c811b0e4d003e043803d001e00ac01b902d002240a405a8f270086021c0f380fb2056065410b921f0e56111403897f500ee37f207dc0032615003e05a8f27002240a40218087006e40b40078f97020e06bc2a780ab815604ca007d6cf011203ec00880031bfa069c00740fba06200dc81692591d3e05a41bd40aba2123412015c00301f600ac6fe8077308640aa03bc29d010d00ae008902900561234070402b802201b416880b52052021c1058003015640ac26d91310056035403b8180815702ac01b902d099e117445f904701c101de01b902d03fa5ff403b40fb815602d479380112052010c01b902d01f63d840848dfd022640aca7883ba82270b4400184db226200ac9a3902705ca40da084c23501f700dc81680b51e4e4db407d8dfd0262042207dd1590e5a02ac008902924fe038608a90348023082c05a801123aa0602008c037205a021c26781e7010a02d479391d51bfa00e407081131f2e00442a581ab1d1a40dc17282df071e409a008c473205600448ea8dfd01f640d408a8037205a10848ea8dfd01c2017404384cf03ce02143094115a06e0b640b840fb890e03ea089cdfd016a3c9c01b902d010e153c0374011a062044c7cb8089002207f408a800f806e40b404384cf016a3c9c001805d0072038403887270fc61f7c00782d101aa136c81584212fea15fc24e4011810e02d47938f61023e37f401c80e100e21c9c00880fa823f0d1c54e4113a062021c01b902d016a3c9c083854f1a3a34146fe8761241605a47b0889301f5021e819814b010e044c08f81091bb904664428ce30f41044e819800325c9042692c8e9e810f40cc00192e5016a3c9c81981cf1bfa00e407080710e5606440a5902b023e3a7c02980871ec2078c0f64087a066064408f8e9f00a6021c54e814b205600dc81684cd084202d479381cf1bfa00e407080710e4e1f8c23586af0e56018c0428d631ac235940f681e1022607947cb9027023250ec1b0903724fa17f401982270e12042408592e12fb907b601b902d099a018c04285d7204640dc209946f2041073e1d78190832b036c07091ef1d3d064600192e5205200dc0e7414b806e40b4001931f2052064427184f0806f00dc1df411582d237f201bc0371f6a0454817814b09c207b20a5c195029637f4b5382991c4e06b40238115205e131c031842b006e)))) (q (q (ReplayFast.packedGroup 6 0x2d7401e8a431362062c1d1830912a20ef4105808e882711d455e41118c42044451c8b5d14ed100602c9312822329b40888a768317290c11b8a7e82c30e94b714145a1fa43bc2408e46813b1b7431a809d0132439c36e9141236e051414c825d02c22f7c65281710626191c6a4919a82c318845ae8ac6828b1b6434f90e722822b3c5248ab90223161c4a880c504160eacb73409d8dba439c04e863517250276873809d236e2d148a08b990c8a1a4c64c878b073a2d4a04ed0e71709026604c90e714be027404c90e72282044405a81448223027408890e701322aba088c1110132439c09680b5093228320a2ca33025a3232088c099024a439c088816118f904468738099170a04b405a8a208133044404c8aa9013b04940b04099824a0584088914115661b6434190e7236e3d4c00180990c0218ec8a690a28133051404c84110416161ca118d1a8133051408881250b12100436c81ad236e104c0c2818b082e0264a1d80f7013a3332209c8d90d06088c203980b078d10068a091b72452100492b8587217d10068a091b7285a06120a2c4130222049452b8313073a29f41de908f080206140a297e08b1302d4088812502c226ba088c589025a04448a080b513751626088914114c5044636e86210222162431a8a9d170611245c186df0c8a4a622c4c12d022226c405ad1b7016904462c480a8816b0e9410f96e30222105c07b80b48b1311146134413824a16240b0c6dd0c6a1b643428531304614bc37791b708260e240b080988b131b7431a91b70b122f145da90e7178e11d45e14589a36e29b42c491b7093229a22c4d141236e29da2c2cb43025a279a04cd1b70132104229fc69319fd14a62bf8a2c8a0f1ad4a714505a48e217a277c7b33125124ebe781af236112462d78c44891318d40e644198cd60eee03286c4841b1a5c10691510dd20bcc12287c92efe0b1a089c6472cd257b201ec475015100ee35c91bb007a5b84b5e80a90c42044c20c83bb11f22acc56784f52c32112435785af08ca2034c2d8491107a1fcc42285850b1213bc2ef84930c0a180c01d82e31d190eee05486b925060eec27a8c4f150a1b8cb0d4419807a044cb708acb083215f47204419955a02a456384650d5e0be4c2d411381525b8408980a9093202a4b7083bb88ea2aba089cac7155a0be4613403d8c6a5af42a381130c6a4d0ca03843d048a00f453b8ab314c650148b842359b360eea089c1132bfa1062089c6352d7a151c31a823502261a5c35585870dbe587c40485050a0e13d48b8843d0bda16b434185bd10ba1b5c7b7831302fe02a4539955709123462283ca6b076a2a32282c6350d56161caf9956c8227293c529854714ae044c05442358c6a0dd42a386d72ec208d226ac811101e20243b8887b105a16a2265c3a10af2067c38696c4844b3a4c11244c1aac2490a191c1e50645021e1d380868933111460244758c4a1f320abc68302ad0c961928ea6886b11d401240438c92579201cc039008507a60f4983687ff3a6c35843c983fe3ab21a5c6e31fe90bd601d8e8c858316ec73e419d8d7e06720a9c6df02a50a3e0bf899e82af19f41ff4149854a0a9cb3c41479d021bfa054c0a90292151c0a382f5154d051e54e8435015205242a393c3027a0a3c1a58aa30d5e29549fe8a9f2dca2a2c2bc814714f61a5c1d88b71123a516c324820b031a055c51f428f815205242a38435027a4ff454f96e5151629540a38a7b153a1a5c09f8aa107922a9c51f86ab07624a8a0a4ca9d024e2a6c27a84cb15362a7427a8a55028e29ec18a8697086a02a4093828f154e3784355814915160f0444582bb1fe9052635584f5074a0dd410f8411082e0eac6c1896d0b5a03dc9b392150be1051e1608aa7153a130426a86fb111a1ee4445881f0f56295453483131bc21aac21a88cf0a0a2a2cb6e95691f1a532c0a493ed22e60104073820b024a051c16a822912c62a7c27d849929f114161608aa7153a130426a86fb111620246f086ab086a02a4b728a9b1e1245c4259956c89ab0b0421a83a101520eac39296e31515130652a82c1154e2a746f086ab0d2e10d426a8a9f22920eac9108649098228fa26ac0a906e62a7421a812709f60084a0e8a9b0997586c55044c18c8a5c745504435886a1a5c52a443585822a746f08435151626b40938d530152130453484cb2bfa2a82265c4c114d210d454589ad04220b045538a9d11ca29ec1908647175228fa260ca9d135a0b045538435151637843ba4435953a0b0455389ad14aa10d454d812d0152049c6f091df283e509c1d5880906ea20b42d385a50416139420883a32bd24c6221ac4350152143c56a443581521d7c55183750dba18d455085af0c422a741608aa7236e29a43568a550d2e049c6f08645244249341d580c50a090b0609f828f8152234c8f940a9954a02a412281231542141455280a9048a048c5508645027e2a9c10284c115161a4416084b710ce21cc43591190fba10d453d8dd124ba448c2be82f3051e2a7a21acaa501520914091813f154e130416084b710e61f745f48a8a85832a940548245024604fc55386a109822a2c39282c12fc623d483184348153295455281270152625455084cf0c9228fcb8e8a7b24865cc43d48aa708d748ac23540a9954a18840328a692bd61eac3eb8bd70c422a9403284c11516) (q (ReplayFast.packedGroup 6 0x25ec22584bf10023e4a30dc081010a01fc9ec858310462094400888f097e112c4a98ff727d20c8449646138102264c4bf85830025181e7c78081010a265c4c28695272e464443c86452e3a26722fdc3a72fce61bc04080850bf6253c4cb8985272e209c3e48fbd124117ee1d397e71f1e61bc25d850b12f61a5443c8645132615aebc982bf280d142e040808527b2209c3e4850b12763ef4487450b810202149ec88270f92020c9fa89412e4e24fa25dc081010648ac25d8957132e4fd44a244bba4564644040808501064f642ab93d1129d12e6040893512fe5bdc4c94499838e116a205ceab1dfe180477343cf9ace242a1ced129272d0e569cb881d278108867de891e801b003411088f6860b5abc25d42eda7d63ef2110c03d0a8e088448c898712ce25ec1769877128a3ef43e1880b2d690bb601e854712f6259c4c38499132d088601e854706ea0204042822105da25e414193d685db0dd401e8547014a209c3e48fbd05da61dc1ce881f105a0204182898512e6516a182c57f09f60dd401e8547014a209c3e48fbd05da61dc1ce87711042205c040807f27825bc447791bf115625dcb7696e28443029441088171016245c489891509f615fcb0c895d0442246a176c0a51042205c4058941128624fc27b857f2c3225744a48221a48a23ba052c081010a4e5c8878978801b08841ca800d0d320294af397c705da22ec457849911550bb62bb8575115902961ce9863014a1a5c176898506ea25e44b28c991a1e1914480971d12fd0bb6040807f025a4f043b5880b0a32509c14140a59242245448b84991225028e477807f079e0c1475185f71d5d003634c97c70972003449582ed2de21b5c05188ef0f461a0cc64827d014a1284477808100fe020c1e783051cea3a749208db70cb50bb649586992f8e00f4040807f01061b443ff987911de1e8c30d80a5079e0c1473a8e9d0ad60bb21e7c8ef00fe102a182c07f0bf217ec77540a5810a01fc98a8ea4801b12e434c803d0da61b34be3808100fe003405180a505da39e4344856b0c750bb6a44830527c1029603f80831d61028e17686070c26028a006d7c7010201fc041800d1d623c0c7cc400daf8e3f6400680cf079e5cb4a44400d9fb2020403f80a52ae20034b9681a3291239e44c0915a814b020403f982d22f6142c00e81a3014a39e225cc6992f8e00f41d182732ec21b4c4a880c503f24bac1f7803b11bd0e5625c88b90c5603c60cf8577074a01f4040808500fe544c4c586811a463364270839501e203cc32f462b8c56266c48f808500fe020c4a68fbd0f8a1e744008c6b120e09cc9fc89828c5712e471588b88973247c11089a10dbe020403f86970972241c31586e910f645a43b88803130606ec3168e8a8c57192448344b98442268436f84b904e6260a25cc08100fe4f048b4876724563ef44a686452e3a266a110c08100fe12e448f862b129a3ef43e287c710021dbc11088b9278206ec4c1812522a618b434e857522be241a316c43d010a010a315c39d07962634315923d117118ae48f808100fe618c4c1812d2b5a4f0225cc6990d6a12e4be388a10c5623ec7ae890b0c5a4eb4486462d810201fc041831b07061f1c3b781b904161e12315c6992f8e228435a8085239a245c48a8657122512e625c889b0d6a020403f91cd30ee18ac7de87c70ede4f0446b462b8d6a4734040807f128204b49e091970d6a4eb44a08623a84e250a25cc6992f8d083e10981cb0d3a15e489680690396083c25c8ae6841f084c59d85c9041e1fa409f8b03163601d41da8b170c4655d2107c57d0426172431584b9041e1d3c58d462b8b9212e409f41cb839634a431480a88397072c25cc6290fd5072e0e580690b9204fc1078b0f0c565f8c62a41cb967601a43168bab184219148f686a709d6072c3648c3310d21ff4c3884b88c5b2cec2e4864523da34a40e58629041e2c0cbf18c2880474e7c887818d092e008a315c645042601a4348950f2b8648fc434887310d6112c12287c10fba18ac5918bcb074e574c60480372246321a315c6232f49098e2c3919880d318b4131862b00d2084c032972913b901a6316806904c618c432a86b110d22e740108c1c8d63560464d465580ea01a2318d6050c5a01a413186470d22248ca87886910d62e745ab863122462e42318c3a10a0614240cf8067191245fa265c4cb22a501a632396f504c618b45c48b7f2b0221a440480688c5b191c8b342638c5a0a64318862104c518c636588690b921f9409f462d9eba2cea315c62b048a06b4102462b835a084c032864715a5184e8f084148413180410443cd879a278a1eac3d5061238122fed3a31141173e2e782c68be704dc0c145ed861222744a845d7876a3f322dec3090f0116e654b8211137116a654b89b915a21b7caeb4589a0d2421c1f98fc48a5333f437844238a6a013493b4413ae16349c64e43c78b0e14a21cac3c707290ef635786b314e5062e4c795ec82234054808847d202d02d62f580590f06097204ec42323b6123a01ec37500790266167804b11e100f601e8a590dba18d401e809d015211d452e408fa1464c8c85b403d8dba18d401e8aa1016a1a5c8a091b7011e2b2c55b8d0f148d00f636c86dd016a027404c869f228246dc01e8110811f0e8c0628951046e07e497583ee807b02a420986350c42) (ReplayFast.packedGroup 6 0x24840dd80c9002600344508221121d06ee0dd800d010201fc1598305064a24ec1cf986312a64f040968d4a864b0acc064832504434e8c10887710ede20d43ed83f707560882192c30505660664064800d12c24e8c3b5918129965f44092966d13090c160cc83050376253c1cf800d12c20acc9d198630ed62614405812d284e2642182c0c903761a641828575278e399c4924305856606ec0068305127625049d1812d0ed6202c31143058566032434c800d073e4f1c1828927125a4e8c096876b1016509c49842b38376004c452839f30c60aca182d6810aba5702159c013010a01fc45688af11565ad422284eb060906ee00986e30376228434b8fbd0f861f248c082b3115a1ba4192840b914657ac4578245101613d466891710b5a174421e85f111650c967de87c310160324009808101060dcc9c988af22e21764a0e88b28567004c0dd88a105da0494b3680c8837706640dd80c90102020c9d1876724563ef41c083ab12424e8c3b888350443363c92d41bb8192004c006808100fe229c4878fbd0f8e1dbc9e081bb2cde254a0ccc00d0026088445381c7010201fcc318953033224ec4878b191f790666110800d038e618c4a98013114e1b7c040807f2e3a256c322819884431b7c064808101060acc9d187670ee248ac9fa839d04420c944a4422185665c74110439d8d26172a192c699278e2f0414893e90ac618fa159c2b300265c7445980852fc623bc83d88aa8567004c15941c780260e7c0e38221056722940d588af0f923c3a110c08101064e8c3b38771245620d49fa8f6b1285071e0648013001a020403f88a7121e24ec4aa8fbd0f8e1f243b7889127821bec69589531cce102a0d5c013001a020404188a527ea229a0ccd169121d0326006895f002622e404093a30ece46440cc80c91329066600988b9001a257c9d1819913361d9c9158221129a1db4400879d002622e4042807f01065c742dd89070c920acca8180428333004c45c800d12be4e8c3b3922b044225343b688010ede1dac042807f0d26191443d84bf0dbe19b4338844b1342260c82c85030aea247c4b58bbf2c9d0326931898c802723dc006808503320324285801312061924010897b0e6a259a009c0c90332008400986e10102021447d89150c920e72009c0c90026066401088d70d2e1b8403e8081010a4e5c412887b0c9219148f9890480270664465850b035623847c780c9010202140108013037e242449089850d2e1924a9b41bf876a020404293d924925c7a009c081127223f449685830c92004a0d5c50b01921a6435c8321037e12640d581c72a560c920e3c08500fe071c1b98ec4838f032426f83a1038d137e040808509be06ac34c80c906421ae4a9584990a1606fc192c6390a1a58d20d5c0c90332020403f801b03360c9434483731cf24a4c0d5432583360c9224cc4e3019106fe064850b06e60c841d083990bde1ae434c808500fe020c82d8eb12a5633e40df905f055a1262285c6090191138e1d085792601137e1b98fa68193232c06484df111623241e088de89bf020404187c127ea2322064c0c911f112ce1b9905e8933335c82e440b924e0ec449241c7838e4c0211dcea10c023b420e2c4d925c506ae32f915b24dd032672086b50e0206ac0cc80c9038a020c0408f9f0c7a020404185c10b8e23bca098f9b0c025e247ca41c5ad321ad434c9195040e1594c1640c98356032472041ab83321a640d581c5232a0664040808501063e741778240838b0714bc741aba32a1ad403f808501063ad469a8699305a0bbc0ff823b1bad06662718e41081612640d58d3500fe02140418eb5033212cc769976b10c912ce04281ab00fe12647788cab0332138c2fd8eec881732ac0cc84990356138c720807f010a034c69a95891da6021403f8eed0bf63bc20d5c4e3033232ac24c869900fe12cc06980d12d32137c1f5850b0a7206aca278de30c721a3c35c86b70c2623bc888861b081512ce259850b893234042718199074e390428592610595142e03f849901063ae42718e411d6e066465585fb1d6512ce27181991956126403f8e4109661ae435b83e711de504c8888539081606ac285453989c639040cc8cab0932020403f8e871d1217ec73d450b8c36184a259c4e31c8206646558499074e1a6403f913b2a761294728802f0c0e06ac7bc86130ad6186c6798e711dce3b7c29c8085097620ac2d2847d0a16265c259912a8a17536428589668c3715ac03f85fb1dd614ec739461380fe3b5c7688e6b0a7626442c189868c0f138c720819919561264040807f1d0e3a242fd8e7b1a8239e22fdc6f50ad615fc4cb44e39956138c10391950b2d138e655819909325b5c8a586991a6a4474a278e2f005a1a3c2cc807f010a034c27185c10bf623ba0ccc49900fe02140cc808305223ad21e4c57908b506661488cab093234040cc86130f2a0f2430396991821184e03f808306e63ac2303c6991ca2395c35c86b52e2517ee77082791d4915ae4aa89910762250a24cccab093215acc378081010617ec30389451cba2462303c081010a58922fdc0810106250472e89148ad7126404080850ad625244c9891b1f7a1f1cc37882509734e5c4bf44998932046e1d3811b18ad126624c83a730de5f9c2fd86072e3a184c322895b27d20c8425c46138c261a4c042807f0c36))) (q (ReplayFast.packedGroup 6 0x34348820505fa241415989930c920e842bb819f109a32a437840a180461eac00688fb2bd60cbc20c88fc81072434af5892480ff1f043d58081010619ac1c1832f121901f601187c10ed2003403e80810106037c03f8069026a02840df83bb0cd21a7c33581bb08ce0e0c4a240a18ed2037c011800d00fe01a409a8123048a1eac3cc80ef014223bc35195eb07760ac2050c76901be03bc006807f00d204d4ae680a12c8904d600993a311650476352899081bf037c011800d023a56044c4411d801a543c03a88ee81bf11cc00640a5801a083c176407f80264e8c44f40238046037c03f80a50ed203be47d8013001a01a42fe97951235008e06f807f103e1da4009800d0bfa00dc48b80231231037e03f80de81471f047de88c880ff1f047de88c9014a207c3d587990356028c03f8245066a0cbc092867722a603c404080850aae240a03fc0a303560034052886b103e1eac3cc869100fe020c09182050af25614077813518d6472448140ef874201f48a9819f0a12050409c917f21b200ca051c1ab001a02943fe808500fe10f405081230146191425f40a38ffa021403f89050c9212fa050c43d0f561e6403e82451a1a016419a832f2bd604941888221038e113415880a3014257c4077857907421834b62845f10da18f2051c00d00ca17ac042807f1dde3bf4765914d1cda028c1aa811c856303c447e4221801a1eac19786752bd61e6441c807f010631ac2ef806511f9071e07889048377207c04080850aad06ae052839f30c6004c43987dd035609145e085d283571eacb8e886b103e0cbcaf58677026a003434898950c8a01948918932826b020404285571325037e3e080130102020c48693f51ace0e04490890b075654e2052c8730fba1ff43cc800d010a01fc04180df0356029409a8123120a192415895e1097904d60428081103e4e5c3e087ab0f321da4009807f048a03c448188fb2bd63ef49e0833511fa23fc5db889e814b0214040881f03564e5c3e08135048a029209ac00d024608144c98037056502963e087ab014a04d4af58fbd126a5c7449241358f82004c041891b1216433cb8e890c814b04d440f87c1002601f404080831236029434d85bb04b2095cb8e8ef9121a4fd449083830d7a12aa09ac1ab010a020440f93970f821eac3b4807f1f7a4f041978311026a264c1598037116504d612c82572e3a071c4528135011506ae3e08799001a25fc091824501e2240448a8fbd2e3a2502078c07f0106633206fc7fd05fa235a064c01307e20a443ca80370375004e009800d01be12dc06488f881bf004c0069115118d03267ae88ca8027232c43480df03561f04078869d04e615d400995130565004e3e0879900fe020c064801281e31f043b480f104420c144a08fbd12290c163fe82fd810a01fc9fc4221868e0032078c08100fe246c159897f278203c445941ab90d2207c0068081010a06ac0e38239167612e44c941ab8d3a21a440f81ab048a1eac040808505fa08e47ae8221128a4f644a742fd801a2cec176c9352bd6246a159c91b1f7a25220e3c81f0f82020404280a505663ef40e342b3903e1f044a08fbd014906ae04f800c81bf06ac0e0971d0b7618f49f2800d0d860acc17e81230f121a6ca8982953036448491796450ca60bb4920856301bd0bb6040807f1cfe45f474442b38f1200920d5c69b10d2207c3b48081010a01fc0df82b3121a0bb41d18f5d129e4f644a297c730c606aa176c00d024623fc3cc807f01060914c6642b390d206fc34d8f5d0443003443487c11f7a1b8c40f876910d61a44040808500fe020c49093d912325f1c45081b90702082c1d592852ece23ea0d5c1ab1281071e9cb8944814b020404280a4837f1f040408083037e242c6a1890c837f1f047de87ab001a24945a495ea83574f0445240a5922a4e5c48c4013801a0d1c47f8fbd11f50036009800d1195004e05280131179032663588c0802706ac9d18013118e1dac8c080c9048a57ac46040c98ed6460400988c70356032446097d12bda235c82888e680270324afe80131182093c4734013918202940df825d019206ac0528013010a01fc73383732dc235247ff8e99282621d438e89eb12ca20ec55041bfabfa03220d5c013113506662bf910f09f61abc2329672814b004c0428199035602940df88b1114222bc8878821104e46043e48fbd114a416445195eb048a06920dfc1ab0192066400681bf0442255a0dfc00d119606ac0648081010a4e8c10887670ede46443ed93bf0aa902960cc8013001a0204042807f014a246448788a1122a13dc1089286814b06fc0d58199001a0acc82c80a5025a071c1768944856706fc0cc800d056602964bd8953014a20749d142b3810201fc9e081c70ed624cc8c097d0838f0204042807f072906fe34b81ab0332004c0408085116222b437093971042209c41291810f9221ec7de88a520b2102a0ddcc111da906ae0cc80c9002600340408085010606ec45388bb1162071c9ec8583037e209c45187c903560c841488d4f096506ee00681990102021403f81bb132e2584108928709f626420ddc199010202147c7800d03764e8c3b3919127b2246425d877103323e3c34b86e90c8a5c744c941bb833200340408085121e255c34b93d9104e20943e4887b1f7a24ec14886452f26256a0ccc1990376) (q (ReplayFast.packedGroup 6 0x197c9359201016a536c2938acd00e20eac072824527ca125c0f98abb03322b0a072cbad19f65e2a05ac309016a363419e80e5000d0cf693592011b1a07343108635039d039601c8402816b1a6c2bd915e807349ac9008f5d0d36457c18483f1053209cc79d93ab09ca16ec0e693e5301623441c286210c6a158c599923301e60ffc5d680b5080e00e419e80e50d8a45dc43888310b56079c2f28e851d7a4b7c6e740e581ca2b32203d26b04e6073490086350c42073c9d5926b061223440798bad048a073431a92011eba0ffcad1926b1eba09cc90081cd0c6a0ffc31086c510d2202452c942714ad100e93586c3024648047ae8adf048a0c2432f84e507fe101c2019176880f1b0c1ff86c510d21eac9218a8122f229fa201ca590afe296a07dc6bd00ca03ea1ead86f00250f462dd829128164c82159d5731fee135c1da83130fba1ecc39183f507ee57ac8b980e703ce0aca1e7c24f06e6352408e43c397422c121ddc37313c10e561d0845e823b093c08e42979692490a11fc5432ec908ce0f282d706461de411041fd83fa197210ed1f50cb9073e0548ab115765dec0ca921c80fb151c36a40138b765e4c009807d0f12073c2f8927328c658ec61c41cf8b7601f43c48b331eba004ca6d93e52f261a6c227815122f600b411f8dbf28da073cbd48df30dfa4a5a0e7c407080660ac295818080fb004c0e78d21268a5e4c9f2815128720bbc2ba8df300fa4cea0e7c01327ca10e4bc985bb0be2073c939963b0949004ebc985bb002608742f84013a7ca10e4b9b8012843b087424d8013870a4f94bc985bb00261e2414b85f1046645ec0a842979e2e47cc1c280130f120734bc992011e160a5c32f8b5b264d0a5e70f96ab052d0e1678b91f30a91004e6908f1723e60ddcbc992012222000c9f29413070a004c5664385af263c5c9008d2122224f94a0985bb0d861bcc1bb8f350006428c85d860105c6193c428872b070a5edc6c343858b7641b459992251c2d0d56317854326e90d3e1a6886900ca1a4442697a50e1d0d3603286ca86730ce4601434784ba0812077c0ef0ce50ce657a8b4a86532a1c54180691475046626786650ce2484a006c00d02310c96006930c82b700340ad4115801a045217ac00d05e901ce0068072860b003443f400b801a002a17ec00d15ed0bb600691f68567003419c42b1801a22da157c00d1bb10a96006952c8543003438b4277801a482205bc00d016d08f60068714844b00343a34221801a1d0a10ac00d0fcd00560068014840700343884201801a480a0e3c00d23c902e605c9364837f3e947d184811bd1032e06582788377304402d41418a8e00f208ec647085d044eb328b8c81e303c4089811d18de050208ec6b50d32539c31996f105d60474a99834d2daa5ae413b4141958203c452286470de6037c0a08a5b0b5e06aca148a6f10821ecc92190591501044e37980df022603c463781bb248e172412e81c7037e40520e3c0f10b921bcc454825d18de037c08981bb248e1b4c7fe81bf88ca2ad20ddcac1022718cc08995111a6e19820d5c647049e533caf54113819e044c35a919507c60f7c6aa41138de6037cb06814101e231bc7ae8a4514b62b040898a6e8283189456041398da6217a08ec6b52a2218cc61240f181e23a4c3c280f10d6a0472078d19501e252bc09c40f186e60f4407841398de6037c11e9247232a049c35a85c90d32141c06980c107aa196c6bd80f1278e0e7c369814130de08940d581bb027249649c580ba837705cc29580ba827306ecc118ee9076604e20ddcd8b222e14c20d5ca1d08ea28a20a0c39f096215ec92c817302f224f497d82cc8133496404c41399b7e060a09ad2e51c8103c60788127a32a39041038d3681e31ad4078811d819e1c0462b83e31aa903c6a57865f1caa5a64bf486f301be172422896f1248e080c42f40ef889219b437285da81bf2b1406d813f12d247cc63440db81b62db409f8bf702460914921846b0f51036e62b812716261924ac88a9c81933fbc1a782a11fe101e6064807901f249648a6973880f3429c85c800d019201e407c90b3098e018c07a8fcb01ee41bc06b92591d9605a40ba8f731e72078c06d90190e6620cc16c90c081b741bc7658299054a418493990068193003492c8ecb227a485402490071e72032485e80ef214e134c06f87370eee42e40b4817b1ee6392c7e58f87020a14ec06d8d9320320854904906f05320fc4168830e81df44f400f80ef22b9032606497ed216503be9b2909b24b23b2c06490b309b212bc85640dfa41642e40b482af1ee503269b2909b24b2410a052d8971cd1028e9f2855b0de1028666e8a60810b164c88940838d721b6a040c4dd040101fe322832880fb1a6c378979327ca0e140a84023a75e0a441d583f90785004e8e590a2801b0034009886900460eec35288de8047231c0098869222a0032009c07d00460034009807f17f212dc08e83ba80ff01fc122807d00260034102803718ae0322009c7c10026020404180a3079e2432041c0230f8200341dd86a5122e3ef44a1407f8046003403f807d0f56021403e80230f5600345fc84b707765854490407f80fe1f043d580130102020c6b38fbd121501fe03f83ba810b5c74052407d8f3201f407880a080fb01f446b8245001a048c0428081103e4e5c12287fd0f82) (ReplayFast.packedGroup 6 0x35345a18b610d4e4d3c3839650816b0c9c86c408580e204640e5833d295e036c0a886210e0202146aa82ef1f163894362887110621bfc10394570169021606d86ff0e02081ca57970707420b142bb819f0e160354042865f1b7a03cc0ec40858aee02145fd42c58232046c06d970700e2072c19e80db0dfe15f4a5781510c421c041d5869118a23894362887110d620c42d284e50cbe0bcc1628b0718821b84bb341198232036c37f857d20b20f1ca578151069a21c441886c30b4a13940e7986b0c6d046606d86ff0afa41641e3870107c652bc1f0834d10e220c4434880900ca1a4412084e101aa0d4408c884d0ad21b8c332866f067245d428a85a504160494272965f03a50d4682c83c701b61c041f183ab0dfe0f841a688711062019458f824109c201c41e3857d0b3215a42d285a709ca082c32f82f324de0b140e98645024a2fac5b094b9187504661a6886900ca1a4442681191b4624bc86242558b6e16d412a801486531884675407982fe01e208cc691109a04646d1425faec62cdc12f918e81b70d4403880db0d3e1b2443487ab0d7a2a3419481cb067a2f14af5824518f6207c34182050c7a18ec1408497231e443c60193a519050ca61a880db0d7a072c19e8b7a81b71af41a881cb075e0f2c06d833d00e213d435e95b7179a30ecc098dc7143e4e9419443cb8d7a01c434f86830c7a0cf41408b8b16862d84364918f10e221cc5a888310fba4e9487a89d681b70d4435e81cb075e1a7c1e598130d9221a43d58809067a036c1e893a50652374a1e8c2051e42279a06dd04f01b50ca612282050d7a1a0c31e82810d3e1b2443486b50cf6556c1d38329231e4cac57143cb8d7a01c4b4386bd00e219ec3d588090a2a04b419e8c4113fe15dc9d2912d2c4e374a1d7c33d09ee01c434f86c910d2202440f85130a2a0f4434183cb075e2e0a1e5c4f7025a0f2a1e8cc3b0afe34f488743cb8d7a1a0c31d84970aae1544887857d179a1604825870506265c021b0c68327710d461a886b514c10d461a88361078f004c05181cc86c30d444b5801286a30d4435a8ac886a30d4418986b50d762b342d7869f15762ac427a8361150e1b8c38943618d6a2ac455d83130d6a1aec56685af0d3e1bcc2258361235a318c4dc86e1274a037a1a8c6b50d7a29d209cc139113106560ca86bb26623b1ca8892f506a10e1637096ca81933fbc06485671d7506565328385032a18da1c2c6b5275a3d748ca8e41295e0f4ca3083519b7a197a0cac039002501c60388039002601c642b976113923d74a8892f50d7601c462840b58afa46f42d24071816a15f40388adf032a3d7459d8e650d8a21c441897d4832b01c442b40b580e21b0ca888cca80e301c4009408f87e20ddc05a802507aa023c79d8d950a920654851408f804a0f545618abb0a9206542bf808e816b29d44dc80b515a20cf600980a312d6073205ac0b50ee90a368a28daa847f18d4146823e85970f1c3c38a24851b5c7424441f381460f420ccc17f1a05054632e870118a61bfa051d71d03e6066401c869b05965e4c9f28151056e0a34ae5865f2d9e13c46eb80a322c10b2e31a80390332091431782bb05962b3419e835117fa2fbc4fc8c1f0b8620b441787ab102e0cbc33b8c0f2eea46fa1a8d2430f6220c41a88c2b189a59048cc4351a4861ec44188351146a170c63b4351a33a0a04820433d857618d4165803913b62d945aa8b9b042223945c342cb80720aec3178199048a18841658a512cb221cc3ee88711062219c88c833d16b22d9cbc39198867b0cf45ba8d5f13a10cf62e189dd0782274a165d65910e220c443487ab24860b2c5f18be704c62fc2165c2cb153a2ffc4f793ee859746642e189f10b0e27ea0f9c1990bce0af431e41d58b2a56fa0e7d539093a197a0ccc6350c5e188409181d50332073ca9c862f0c6a048c5668621007207cc51a8c4d18ee32741a885c283e700e431a8123067a0f2c0f9838504220b2a1e5c0390c6a048c1ff83cb2e3a14721ffc1230c6a00e461e83b12e3a303a1e5c6350c5e048c56686210b0e46641a8c82f0fe21f3a19ec123141e280451184eb0f965e2c16d8d24839f00e431a81230756073c0f9833d146a0d44511433d807218d409183ab039e07cc1c2821106790e166268c3d06a313ac3e5433d807218d409183ab039e07cc165c3f70fb620c4baa41f39856283c63b8a9d04224a020e7c1cf03320f6cbc586bd1e2e4f9423398330dfd073e3178635024618840e741998c6a00e41bb819881c316e40704199824618d43178621033207561d39791039d066609186350c5e5e2cbbd80390b72476c0cc8365032a3f120ccc195214102d62c38aba80730c2432f8309163a48cc4a8803900e21a6c919928506a20d2472893e480735d849d581f304b207542df8039057601c41d1926b0d361bc405a80c5250a05f40b78198816b4eac05a803905224f948f08c4283e74eacbc581d580720aec2f58cfb175906666b6857a81cb49645d640b580720c241d181d505965d8415d92cd0cbd01c69d596cf016a25449d58f3b0d360e8c378807125d600e493585bb2e3a5d1c9f283ef01ca157c12c8dc0816b4eac07e8c4327c901c6062836f1e7616f4942830924d6149c2ce821b0b76602c14680d480731a6c8af807125d201c41e5803880e301c41e584030612))))) (q (q (q (ReplayFast.packedGroup 6 0x1c401281ae870f2b0c42b8387046e304a1c3cb8b158601c456291c7013d0e0e32286df257e13bc1ce4371ac2219d495f836d888e02a21a7c4c5035d0ca632394ee860f112405442c390e61f7443487c12f06497416197408603005c9e341af860208fc1838b8b01e20ca45a08ac5035e27543cb8b8086530c0411f8307171603c45628e672dc22de45c68b8118e202a2183c301060e0c9e11f8abe860f0c04183803b9cce00ec55a43078c8a26cc18081af01e22b1436f86970dd21f7418342c5858a0c9a183c0f1158a58f453741af835e2a42180c1af15222b0c1808307065209fc56283cb069a219c88c834f144e01a44e18bf3283228721a7c34d10e61f744388831042246941d58bf327de32440348b2486530f2c1a688730fba21c441889f30422302c87a93ef15890c1e180833d158a0c1c4f98211279e21c441893ef18150c1e19e8ac511aa02a49e7887110625c742e189c31a1e2872180c30113aa2e3c108830707960d34032887110e635dc41887dd21ea2b12183c379078e2b146bb929100ca2d02180c315060e091492187ab0fae0c0492187b310e60de41a683cb078e10145624301945608446af87ad158a0eac1d683010e010c1e1028ac286031af45ea42ed8c8a0d3a0d7c1af06520bb4561834d10d201c456286df0602161c01c8cdf19210c060d7832905da2b0c0388ac51aba0eac1c341af86520bb45618239035e5b4c10241af85da2b0c1808a4506520bb4561834d10e220c443487c100e22b1403284711826289c648834f062a4714b9893ef035e0a8c1c1430195b601a45c542ed86520dc40a080a906da05045558329024202a417680f1158a0dc4224830701662a02176c32902420cfc17683bf297204b418043bf847e304a194c3bf06520f2e1098abe877f0efc194c32915850efe1df832911aa01c45628205048a00e46e389e5075e2ba21dfc329171e084c5c588d500722b6c0388ac513aa0ebe05486df0c9213aca7e81092f490ca6054814106ea0ca41b6cb8116f208fcb788b8b171a03c42248c2715890ca611f8329067e32445e991af144d0cfe0a0823f19050ca60a08aab01e22b141ba80a908920c1c631831314dd0c1e50e8c272de228a2180c23f144d0bb611f8c90854b005c378427f840a25ac12e40a7866e084c1028245014e2d84af587b310e6560461d40a7814e08141a394af12d609fc31081510cba1a0cbd9427f814e0d1c19b820512d60914109949d1a9a56645a840a7814e0a9419b8213040a09142fa8b9718b65272053c2a504fe0bb43108205014e3e2c15b865c814f0814122833704260a941808a3104fe0bb459a80a7060e1e6c8c095eb172d0c1e04a89e8860309fc3108337054a2be4176c8e90c420cdc1098a2f194a0ca40a8865d0cb6125c34182f301fe136431e8c950e7a0a043df8c1907be1c142ca8c9f0422521a13fc27f066e0a941098b97137e2e4a152c2a50c421b0c83183370ffd0a9617683b50d4e1b141f4957510ce21cc3da87dd07ea0b6426b83b529ee079c112c0e70ca21f4c4148225054a018419f42ed8d8617d417682f31a150bb61da86a70e3e17d44a542e981ce086e0f381c683bb112c95f41778d2e2982074c45105f241ca00bc17701d203e496d8177002e1bac34d86ed24b244f4167804905d205fc0bc821b1aae33bc0ee8d3a85d3005c37682cf02ee1bac34d8d811a8e14a4672817b1a5e07760ee9890843705dc0bf81731a1105de34d869d02ee02a43bf821b08a212a210dc77f015205dc074869b0cf61a74228836d256236e4c2341778efe33220a5c485015103a600b865e80db03f48b14045ac7229d200bc06d0d361a6400b863720c6635a00bc3010c4201b4054869b0cfa19ec34c869d0cb2005c12e814b0c3e11748a6821b199e331c65b8cbb198a1344c1f806105c608a406d8171199232f4350816b02fa05dc30e8cb1196a32bc20e8045020a03a40f182ec84371a6c12e869901ee4d9c92c913d003e457461a971b10ae60fa0a5c69b0602005c32c82e90c1e086c07b8d11061e215c1b7814a84371a6c03680a90d3a331c661847d30f901b618394af0d3619f433d806d0cb244c4c2384db0062005c30b82e924a2578c42b821a80db1a7434c80a9075e01b434d84510a92123a1d7c307229a1a6c34c8c6c860f02a434d869d060e0ebc2289582875f0c1c054869b0d3a121469643078cb202a434d869d08a201b418383be86db36642468dba860f0c1c3c78cc2860f11fc2438cc0860319f41b6961284371bb41b7814b060e0c041e6821b08210d46225851082971a6c34c825d02950ce60ba817b24b233320c3c1870739020e2a38082864f2134374888b0565008e1908022858b1a4c37487b3109a222c3db86a90b5e053cab994cb076a4fb47fb928d1772042c326864b033714dc158409b81360c849f493b9033648da103d14d0c7617043fd41a18afa06820e5c6972bda4604891413f867a009208cc0eb038d036e361833d0232036ca57863702a104661aa813f0232072c03287ea839704641a688730fba21c4418808500e2081c0e589d721ea2d82103c071010a2a3487a8a16839704641a688690f56021409f9527025a072c4e28bf913ea10a492141cb869a21a440491e282330214109811903962f142c295268397046404284291b8d046603880850426) (ReplayFast.packedGroup 6 0xaa627580a882930aa4a35876b0ede46043ed833502920fea1e8c96300750f2e34b8878851313dc14443bf9b5a0a4a1c3ce1f04f10e0684c90930a9e3e8a1bec23f08a102ee05d80a886f743948ca436b87aa009200bc01724f50d7600b85ce869f005c1bd433f802e44b2195c0171ae10c9e00b8754863f005c5fa431d802e33d204bc017012d0b8e00b97c6858b005c88d42b3802e20da137c01704dd0ab600b91568527005caad4275802e0ff2133c0172649099600b889484c7005cc15425f802e3c72116c01730d9085600b982c8403005ca4441ed802e499208bc017022d07a600b951283c3005c93e41cd802e457a0d7c017229d053600b868e821b2e6c18a8c1e819b3c3414890530969012e03985bb019a048c025873930c24f92025c01700e6048c2dd86c3019a036c01280a92686591405191d91c8a06bc31e857b2da605349399513009604320d7c0732c8a048c2dd80cd01b64d0c0518e4503c21b0c012849b0a924d0c054904127ca49cc250804b01765b3c91992c8821b0ddc42f40cd80e61b0c054810d00260094066862f0b76048c72281af2a3a5ee20d7c0172be217ac8ec85bb0c5e004c8a9863d2da649cc149804b029a02ec42f837702fa544c36085970a361d348358ddf0595053615693e4819b01cc5958073021a03342dd81ed2719043603980a32e3a0732078d25d05365d0205bc03b0d22472200ac267002901ce107805d81e201cc61d80f100e62ebc35380a90d92219c409886f0fe621a440f80a700ba04f405b803b0996454c5f5843d16d631240868201188d04362e086bb065502de2bf84fb221e46fc24b9375188d01ce05b807300ba04345d1802104fd043605480f100e602dc1bc810d0c42189c9608bd8821b017403980b71686043418a81912935043673286c930de21cc3ee8871106243d44f340b781e202a405386a7035a06bc10a83ad0d92463c952959910d2219c439805f03c61f043da87dd304e5d8c1fa810d05aa08b472d80e70f221e4c256920b0eae07a40a680b708c609d210ac1af01e20174053986f00422bea0d7c6a701e2029c039805d01520a6409e86c910d221bc3e087f300424a2c96b837d1f5610f443a81af181a3064100c627221906be1d6959912ea609a039c0f100ba01cc0538201172e005c2bc86a7035e371c99e886910ce21cc02087c10f6a1f7412f93e7183508060398215035e219c43991190f6a0802039c0a917b601cc5e6422f802e4f9a039d58110e220c4131405d81e202a402e80a713ce2f745a1405d81b606b40398a8d12b22ebc5b08c49062606bc99e886910ce04a409787ab0f8220243da805d15e22facb4f88872da252b4171822f03e2099202ec1af10d2202402e91e3160d099613287490b2211041924265a3c601aa039c0db00e62d0c5cb8215a22a219c88c9663170501ce06d8073035e21a44338873101244643da8215178a478c57542159012036c1008c8b23c62cd2100d33d1b8e010418986a7068a1f7436f95951c9e0ed444394ad05665c448b984d705b2079c2ff826901ce085417e93ca80e7036c14c83a704022bc40d7886910ce21cc3d587c122321ed43ee8dd307ea091417982c705024c6c5d1894718360accb4f888704d601ca100c29901b606bc434886710e644643da87dd00ba2f144be8c8b06264fb415997112ae656547fb917303e209ac32581ff81ce071a02ec809006e01720d7d3cf195903c630588568157005c1d2830915ae556c01d405d86d600ea02dc05b03fe15ba01dc03b152201740d783a5015202ac0a096e318f20eac19f84eb0f9603c456240ab81521114287805d035e0e9410f8375082e02ac228830904ba2afc6378ffa810b217c054403b94b6021402e80f1158a00ec0ef86450109077e36f8697058900ee02e803b14dd064e04d822a82270c4c1da87ac81bf0ec410640ab847e0172042c32700bb005c0d78ac300ba2b1404283d530de02ac06f8bf517a5037e02e80df1586044c31386a30d8a21a441c877a822706bc02e8ac515860214c3780df022618a403a8b2f2e522e32089c0ab035e01745628ac3010a61bc1ea8387171631045e98b2d193e0d34a73886910e60eac1ed87ab0f821f741fa950d182502ae0d78ac300ba2b1404283d5295e064c08980ab140e327a089c193035e01745628ac3010a61bc06f862900ea044ca4e8b8c83270174561833701be189c10780ab802e06bc02e8ac5158602142bc83870de20e84353986f0a1e0f540d68b8b18822cb46098315293a0eb4978958d049a436c9e28105015501760d786f300ba009455f405d9586083c0d7805d15860d3443486f30dbe1a4401282651099017600b805d26aa06ba02ec34f158601941c3820100ba0d3c561834d10d21b7c0c981df15e62d3a0efce59035e0e9c56180650d420a441ae8bf2832706bc1d38ac300ca304c72c829117e61254611405d869e2b0c1a688730fba219c88c886f108a21a43e087ab00ca0cdc35081af035a0c746bb925d00ba374407381e705e60b6426b8193050244d4122924303bd0c765618065070e08066208d291519064e1d89741070219d418f831d03261d943ab882904020884328839d80c618120efc34f15860d3443487c1107201941c38b8b16be2de420681de870f0e7456183871676284c0d7439d95862cc41c3c3871586)) (q (ReplayFast.packedGroup 6 0xa441d581f3000e0914184804b0c8a0772184c6df0ce2115c11982dd0f5a00dc08f41dd9f1611fc02585af048a077423592be83bb3e2c23f804b0b5e091497c8007066a0c240ee8a8c866b16bc23392be86133e2c23f85af048a0f2c92686e9223236ac9dc803b0d1600dc1fc8e4c858b584411942738076114c20384131b0508de54695d701f5088e322804a800f5d8411193ab1c3e5b3c1848409000e00e419a86372fc613241f742238612197c70f96cf00ce0e8c01c82a50af60c2411b97610c6e0b149ba95cb242248cc4b7836f15b103961d1803900e20392033d86f00ce00e41d1830906de03144a897610bda088c31b91630b82602a033c3090cbe019cc378273074600e411b92eb2d9e0fbc2648cca80cf0314942817d02de088cc378273061200e42de865d303618dc0338bad271614c434286890c3e4c2c9d540678072019c9ba43c18782337c445434b8d5236ac1a5888a85570844155404b80962b2219ac04b06690efe02583be821b012c0864177809605da022c04b0089023e025808e81c3012c07040a180960282209c04b0825121e02585b8890b012c2d443dd80960f720d3c04b034d0f1602583c4823f012c08f447f80962b32239c04b307d096e025825a88e3012cbbd446b80963002233c04b31410a16025828488bf012c64244578096328a229c04b192511360258c148873012c5f244298096398220ec04b0fdd10660258dac8823012c22b440b80965db2203c04b2c5910160258c7e8807012c5e743ff8096303a1fec04b170d0fa60258bee87c7012c4dc43db8096271a1e3c04b16c90ebe0258b54872f012c5a3438f80962df21aac04b17650d360258bc8868f012c568431f809623ca176c04b16410b960258b0a85c7012c59c42dd80963132169c04b183d0b0e0258c9c856f012c5f042978096323a13fc04b15fd09660258ba684af012c603423380962e6a110c04b15d9084e0258a00841f012c4fc420580962a1a0f4c04b1469076e0258b2883b3012c55d41d780962b820e0c04b1495068602589da8333012c530418980962a5a091c04b14e904260258a228203012c55840fb8096286a06dc6250151035604a80a9088e01fa013c027033102de281803a81570c840a640a78b0e2a3a052d81b04f61fe4c32409f81ce08ca038d25925ba0292034ca1f025a31ea033c9bd056e5e9a032cf5f0151017662f81d501a9012e034833d00ce298c054806900ba0de43618025009626ec19b8065069a0704091886f10e221cc54c824506aa2af442288310fba526c8d28acf185a5ccc33a846505ba180a033c06900ce5c7402e406780ce4f3c434880900e200ec3a4939d094e2eea038d3cf10d601a409180710dbe0174348809f2ece268a04fc577033e076a033c6df0d2202a49e7886b013e00ec03397671481019e05480710de60174348804b0a060c8403389a31a1e26c204fd3cf10e220c42c1919880e31a8437986df00d21a448b38123048a012c1a6886910e21eac40f80711062604cad1832f1a3e19dc04f85530075027e0348123048a012c02e806523b215d4281845303d21cfc10e8f1b0a86213a038c58f146d01a6034809f15961b7c0389319141101c6038823700b901c6034809f15961a8403889b500ba2a4c053821114e20194bd293c5093e4c6204fc07104fe0172038c06900ba027c56580db00e229749888125099600ec37095bd03125a4a04fc05d074201a49e78871106202ac01d8577033e31cc44385a7016e0eac1058a93072e076493a809e816f02ac01d93cf10ce446402e8069110e3fdc1d5914914e102ae9e788711062219c88c8869103e202402e806911c60de42c18bbb1bce4ffc44384e909da079417282210eae3e240108aac80bb03ec034805d01b62b2c0558a83080a09149e78315013e0b0c549405d80d203ec54186e300ba2824038d86f2631017603480fb00e20d3402e407180d203ec4da80ab150601c45658869185e1eac40c8a9280e303ec03480ab150601c405380b714e103ee05581d700960d3443487ab052e26a40808a8900e203ec53c41018156075c025834d10d21eac14b89a910e220c405486910dbe163c2e18a3b007229e2055c6c3015604041b58a51134a0404348810914c606841d78a368343269401c82d314a504261e3810180d22972055c06914ba036c53193cf10d604244d28a5714a22f44348885b02464f3c43391190c9228dc055825704b216ec0808a53007606846e8410994a201a452e80db14c6036c5e88a5702124f3c43987dd1abe294c01c8d3082135a4c0848d7283b70e840ed92fc83af1b0c09f40b7840a148c1a64069841e01941a6886900d209140eb8cde80d302dc0348205074e0a4a09ec2e3007501d62b6803a80e737cc01d4069842601a4a57820f00ca01cc41c813d01b61af41f0831f00ea140c1208201282618f42d685c7226e3202039c5c910d20d340394069827a083c034834d16020e3a109c213069a21a441c8065040a0914322836d0bc504f609e85c9068d04f609e82ed01b61724107806900ca2c8c58f97a4816f0d3443580b6827b083c1a6886b027a132c05b42ed8d220bb41098065069a21a4102824503ae3922176c22f0aee00ec107850f01b6152c17641f983f241346bf43d592521fd467842ab82920aacb3c43d3835e098219ac1ad077d) (q (ReplayFast.packedGroup 6 0x8fc12e805d0102399c52040818102004c31083ce8117017400990591cce29f202ec013015200d402e83a72fce00ec27b86e12d81017682c8081002602a411f862103e603bc02e808b15061a5419b86e315c6529c42d88151016291c094812f048e2b1c4718ab70d5e13d423291bf0a8245c4676844122b208f2045c08101521884077807e80bb020400980a9047e416431080ef04ba07cc03f80a922a230641b992472d8e3032009c05d0116004c20e808f0dc60812047c0810116004c0f9847f0c42012c2d784732499022e01a986f0202017401a81ad077e113404080a3009607cc23f862118c1017601a811b006a00841d081f308fe02043109059067a012c20e8293007601741c7834d03960bb202ec03b0dc23182022c03501021884022805d078e022c0108a8d011e0b9482c833d06aa012c225818a811f00d408d808b808a01740f9847f006a020431083e90dc6022c051986f00963184546408b8102011402e83e9078e07cc23f862105ca004c02585af0c8e177202ec7890115011601a804500ba3634045cf5d0245017601a804530de2a341d38293010208fc22d8e2101521114275812727f5011635a823f03e6097402283e120b23d74b13805d232a0eac37f82410f46022c5f58b6124861ea4915931b050210dc19383731ee9022e02283e120b23d7402e8241092e41ec054405d808a4164040823f0c4207ccb138b63188e2c245f6864706da0d7a022c23f0102097405486b5006a07cc09180a507421e2401097070e3634fca7296270dfe11449238097152900d601a804500fe0174054407f833208fc52e405d806a0114061847514b100d6061808b006a017411f8a93147a03544d5405d81160622022c05d03e601fc047803500ba01fc045841d08e60ddc12e8d49008901fe061805d006a02040f9823f0152491c07989a7147201fc53840f381524c6434b862101e6291c4da8211012a13ac0818ab708ca0f544c090f082071b4c2a3912508a20be46bc40f38b5e06ac12c40c380ba00d4040862103e611fc11f8a4914e62b1c52f80a9088e062a058ca4914e62b1c5578a5f0892062a04bcf750da6025c4f68110812f27ac36981451c06180480a408b80ba1e24091407f888e025403f407787c202040f986d3018d017601a83e10d7a41647ae86ff04820ea4152855b056500d60f9819500ba0a9404b984702a21bfc01a86890f7900d60ca905902a21bfc0588deb00ba0a9403b8097295e02043808e8101520f843e880f309ba48cc0ee86591cb2028c14c8d912c9618e408b814d01160d2401a81bf29e637b46e48e0905b23512058c05d054a054438094af032a025c37f84dd24660774058863b1eee05341338349030102c602e82a500ee0af40ca8097295e02040a886ff0e023a0426e923307c21f440ee9059014607cc344863906a615cc00d936b05820c9cc11810301e6020432c833707760a142a48193208a38a476e80b11ef501de0ca805d054a025ca57808102a21bfc3808e810a9602a41f087d101e6137491981dd0cb24164051862103e618f4164863f0c861a241229483255207dc3a085331c7601dc31b409782a21bfca57865f039e0ae4829405d832a41640a886ff319e1bbc1f094af0102028c31081f3039a152c3859863018601742ac81cf1c5a48cc0799847015211441678245290618dc7a880971c7601de03b89f713b228bc6598e6280ef11440548373037e01dc6f6806f1b89073604080a303e618dc0ca8e670af506564b5812282a31af41b08122828f3f143698fda826b08d405440818102048ca578ce081b339dc054405d8d7a1c2c1f0805c81870c2c35e870b18be075472a409d813a02a2040c65b12d604d41ef80bd019e030c32e81510e0a1a1c040839b1fca036209ac1352e0e1a0cc6441358cba33ac07f92108247051c09a88810245051e091803d0a8e04d409186b5028e03941594147824608fc22880a903e61ad401e81352c161b4c0a38504827304e405d413582461ad438586ff0e02165409a863d0c760dec177855b1eee3b240e68200826b048c35a86ff0b2a1c04454870b0d1204d41bd82151d920c2c0ca803d0da625ba09ac1230d6a1bfc2ca87012572098c32f8273026a0734764426384c6515a139c123047e097435a92b90c7e02a438081f30cbe04d40e28ec904ea032412cca43149211d4523422d862a0c4c12c4123867a012c5ca8645045a11cc0038199040a048c0c48d6b075a3454243422d809619145ca822d23024814102422d8332490c10241f38d76539ca8893750b823ddc8a6822c83bb387c4f641938152114421c8f5b1fe63fac6fd88631f6103361b6804a81373e2c23f4037852225ac0c98f8b08fe0e7c0ee8f0d07b20c841cc971d031a012c2d780371cae08ac1858e5529220914066863f257a125c250803b08a6155445a88210c423d8a01bc037073e618c01b896b05220774786809b034a5c741cf83d707b2001cb2a41dd806e25ac00397150376077401092f30349077601b896b000e3044148839f051608ac934868b071a19046f9971d1399064eb8e8222806f5c74025896b0c8a00dc0a7c6df068d00de00383ab032600dc0a74193a5f212120a7c2911f1611fc0ee971d009616bc1cf82c7060652dc1d58007032649a422f92f906220c8413982b70826053c11941dd92d6) (ReplayFast.packedGroup 6 0x83c01b83ff05a60fa412b821100f10a2e3cb834c85130ffc084840505862c34547407980f2022a142c12d055509d6b5984028107020c43e814b04e742947d2854f213d099e2bf8ab884c7098c707814b2121098e0c981451c2107ce0f98f2e84b3045408442478826101c89341c7838e0a5a121c3130d5a1182120d085029a421a0fac1f5306108f6239915483bb004c4dd81dd13ce175c4ff41dd934e07744d542359462279cab489fe8457589c0b8819102622da210ac2a92475082611580ef0dc215e497c821500260a242bc92f9042a00940778257151a0a5c1d89221194e48843348208842b004c10a422b8c8a04fc0254215833e03ba104d87122550096009802501e5080637086970dd255ec1c241118896012a019c031006503ce02580f30332093c323802106a20402046c08d007500ce01982951ca503ce01b81c0816b0e84a64857901e602dc01d80b5191204444b84037806e1e52041c083215507de27a851683e737540a68f30838f08cc09681e8814302841f1419d8c2a11fa041d0b10a9e3ea203ec14106c900e6310808300721adc03e4177943e27d4518877313fd024e07480748107020c0bb804b002606241a384e5087a06640498383035a15e42398419054905de272843d000e004c1a386df29b605da041c039033a2caa01cc0830072038600983468073020c0709063038e00e40c441c7a0c604fc36f84e5087a05de0e0819931960f8a070c3f1010611fc35486f30dbe166c2728621087a418c09f96cf1c3e05dc1f194fd03821f54b8e8c3f04b603841f583c28127191418f869307e21bcc36f83e3090a121ca7e83b9076e53ec66f91a701261f5c2c581c707f507764d281d58c8a077a041c083039f188400981cf01b62ae4567858702822a543ba87a5136d073e11f80131596073c0a08a92839f2adc2c387750f4a26d2041c083047e072a041c6210105073605b80e90a5d072e53980db14e106fe26c9142833f160c2bf82c28153118c0544195887e02a20c9c47d015105ee24180a882a3139c054414d890202a20a2c48b015104ee22180a88273123405441278a961432091c54b223900ee2b9803a8237128401d4111894600ea081c561007503ce0cf803a81df15dc01d40e98aea00ea072c23f260502ae00980aa81ab08fc1b540c9802610d2061c013057502c602f8324815708fc012409781c60bd2047c7590151022e047808b078e004c119864500965c7404b8211075e23941fe40978446004c01281a0811f001c045c64903ad01e609695ba806b0f6c10882e4801f03e4272801323aa00d402280790b42003c32c913925b6496400e8019003e0124045803d011e59c429a8f4906ca1bbc27892e52d9e1a34a9290751822505478889df1eae26c2047c4e523aa00d402280790b42003c32c92db227200740459259047e023c054809708ca0be486e4097958e2924557844922d9023e01a804500f2003c0548621047e02c411f8621011e2adc3108013157a1b7c630408f847e29045358aad0b5e06ac52b408ba4b21b4c2a3827b015208fc00980030116023c5678ac71c6a2aba047c0a908ca0be4848408b9572290c5548ab707261124300909081032ae45218ab70922296203bc465015101765659601156d003e01a807900ee003c02e80450daa1a0c215400f8b4203e40bf913d0e62003a03cd18d02fe5bc203bc0451492004c567823f158e191c3498ab909ca316202ec03d02fe1b5c34180f91ef901160229761008f03e490a804724b208aa023c045006a475411f80f9002644f400f80492262197468880471c7a0172023c61907ce01e40bf8047208e2bba02ecd110c320f9c02d80a92076431a023c0a900f205fc8829086808b00d411f80130c66196489c92db24b2039400e801900920bfc6ba830108b6011421191d50b42016c1f3804680b702a415a8b9f1db22bc2023d25905f203a4864900b2072430c1048ece808b44e400d86d30a8e16848ea8047067260940d180cf0089011e1f380a913be3c644da404587ce03e4b6792110346173419c82cb13be423201ac4e500261ae4b5e86330cb244e401a92db24b20074733837301ca0bfc16482cf1aea1b64180845b02d2055cc6287451ad2167cac7805b0c760ce401d8a150596125c9ee40358092011c11f825d0d720cdc00986330cb216841b986d902d205ec0ab8035019e0b441789359015601140b8805d1e6e0d8c20a94992c4e032451d83b106b501760b481571b9901167fc8ffd1e463d647d7900509a6041429d82b0806b0dcc35c86d902d2055c00e827906d21d1419082010c79004e01a8045002608fc98c4035802602a411f803503e60e9cc3797e708a2049c9238139002601748ca80c1006a44f409d819517f20dcc2b8817b22810176009803508b60e9c11f805d00e2496404c82cd061646545088e4080bb07cc0099247006a61bc11f80a9074e5f9c09384510271011602e812312d6004c35a81232e0e00d41d081f31c0208fc02283f104ba52bc78a86ff1a7e090c30485e9029a35642e2943900ee197c937918b1c162dbc0e94077824e004a02ec3e1002602a435a823f006a07cc045837900ba0e9cc3797e708a20dcc0939141248e0c7442f817b02d201dc4f0925902ea5a6a02ec05d002608fc0408e671559020602e80130102399c52b40818026)))) (q (q (ReplayFast.packedGroup 6 0xee070882d1ed500d6044808c801b004c1a38035001a1b7c04d804b0d2619141b680c9006e1ba405592bf0f9210341ff40358026022c025864501e600d4025809b0d2606640558d1507fd0036025800d0baa1a4c05581d8806b00ec066803501e6032201dc0cd006a03cc01d4035819a088c009804b00ce10a40d380cf006a093c08682c4819b004c033803704b500d6009809b015a088c025869301550036009806701ba00dc12d80cd0026066401a819f0dc20034025822307962c4488c88130cce4684a4682c281bb107401a86e101b900d6025800701d202dc01a803701e610741b680df22aa03c4064c04b06da107434982a90191037e033841d0026012c00386df0cda19c4119811f01e2593c154882f0b5500d601a841d002610a406ec04b06da08f201ac01300ce03740cc820504b600d206ec013085208140cc83a70096191404d801301be0d1a050c645014102be8a68078806b004c214809b00961a4c05781e90c8a00d2057c0130852026c025818701f61064322820c815b0b0c1d883fe80871aac9c08f6a801b0034021986f000d02ae1548c588087012c009800d01e610a40cc804301560b4c00383ff049e191c2bc845d0d265bf40a9842f0d0a1a242fb8621033902ae0cc80430096093c32391508137019c0c4404380ce003407980130852012c172827f03b60f04171400d801a019c00980370852012c349804305ba19140338a8f0b0e0852021c00d0026066401b84290096010c0f48419041e191406f4043801a06640218013006e10a40258187068d010e0068037040900d637487c910b64604249928c801b040420e8067009600ec00682e5076e0ee403386930dbe1ba43ee82e503ae010c1b6809b006a0fea04dc0630d26026ca7d922d099a037204dc063098e0462021c6df06e1003601d86df020210740258693000e0034084886110b621e43ce91812322068412780ab065e010cad0859106320c5c2578201111231aa021c24f07050036025836d00761b7c080841d00c6012c349804310c253f441e84c7001a3d94140817b21fe026a021c03b0dbe040420e804b012a018c34980670dd253f405787dd0ee2131c21081b9037a07ac083804304a2092410180ad07f60622056c2d701d6085a021c69329fa02b430892bf01d616cc870403b8202107403380130096001c16e81e905c603c404a80cd008611fc2d78cd5257e17843cf84970dc220fc1f980e9016e00ea080c0fb01c103c600982e301e2012a01dc76f1e0e00ea021c09526ea3e2c24b8281100a010a07dc0fb083a076436f804b0d26001cacf80e9016e5bf40cc40fb8dbe1074033804b0d260b94aeb83da81e3093c11940cf80ce08cc1e383b1075d019e009806681931b7c62c83dd29f5030e70b9097029a428a033c00700ce022a055c0e9016e5b7a050c36d2531024e009808b833207041a381d908e21a5c3248c5880f302dc0494025819e46e2003c0a1011604f406180a1004a02ac045836f045a004c21492f9000e01e442d9181065e091423980c90b5a091a061c08b0156030c1b783968187028401283af0116004c11992f900f232fc09e40a1811602ac050836f002601e407880c3020103c60fb827507f9030e0a791de815704040ec84f50116004c1a386df25f201e42348c99074a0282045c1990312022c05580c325f201e4371887924562b8c3eb83150026454407d829701e20bb207dc07922a24be4371887b101e21e49158ae30fae0c540099171058603c40ed408b83124be4009807901f608240458429022a095a07dc1890186004c088807901f60a740f4911f021103ee14b80fb05161012088c0c3002601e40808337053a09640f440ab83124be403c81110156004c01b8429022b2134445811505a502ae03c8189002600dc21480ab074e096c10640ab822202ac0c44111802600dc214818925f201e414b82570816044411b40c38312030c080411180260a5c1d880791a29030e09f843d0222030c9a1408b8742022a08ac11507fd04fe009813f0202066411081c7029e0aac1f141c7a5f2004c03c81c70dbe213444582128443004c17183c5006a56ec0ed4213850a04240f48115acc604520fbc6df058504fe97c801300f200dc0cc8429027e0a5c12b82df01f502ae03c8199294e004c01b8429033201e4055413f802600dc214819900f20814a5380ab838e04b41d884190419022e9f980f280f301e420e864900260b8c17686e50dce022c05583db078a04fc0ed9353284e161c11084d5047200d209fc0790c92107404580ab078a0bb413f94b903b501e60098007006e04fc0fb818f00f107de1498223048a0a5410981ad0026001c01b80a32686022c21e8315065e1ec43d5880f0fae0a240fb8d5f052d07de09681f6852b084c0d68007151a022c20894b9151d084e003813f052a063c1094295852a0a4e1498222852b004c122829503d21914025808b0b765ac214ac13f031f03bc19f413f800e00dc09f86450096028c9a1843d00260b4c2c1825707fe11b48d5413f802604fc14b86450096022c051818f26864ecc20c81e9087a09141049793053e0a0415f81252abe4e4a09fc13f006e102c322804b0116028c0d893b308fe09148cf8daa827f04fc045429381464eca09fc223164e0a4c1d8813f04250a4e27b86e701460d2c0d8847e80f3) (q (ReplayFast.packedGroup 6 0xaa4ab685a5075620b43ca8cdf1a7101ee15485870dbe1694416853f18b219142c78adc80e35ddc00340658352001a011caa9004601740028a8d0f2e29aa02ec0131565008e002800715522a346a88013047e2acc3558211066623942c38b1f004629f202cc007047e2ab2029c00507562a345d88bf314d500160038375000e00140098abd0dbe015c55c823f011e2ada002c00700a6015c009805d000a2abc55986df047e01645568a4101b61242002c007000a01c411f806480e301c435980570026001402e88071022204c3d997d1137626dc2c380772f9501c603880570026001402e805300f629ac53b8a73134e0ef42c3807723064df203dc007047e001c040892b0c42004c0908bd100ae001402e807b09ea01944038813011632842c380890a7a047403b8ac6811726ecba18a888113204c88c805700ba016465085871a3628ec524942b23a501ee00380571256188402e812100262f44029807a8103001c4958621000a0174090801317a2014c02b87b1101e00dc032807b955e2acc556805909222902032c06500b901c60038053000a01744d88aa914da048453f82830165019e01b8ab6809b3fec21e8df9009a0514c23900080cb45c49be83071369006e0408ab701b62ae2007c00f000d000600d801f03464bbc0008e91029a2662026cffd1ff605346fc404788a20be484a403d88f60212002c00700ca08fc02984512de2004c1d2821f082e19640028121014a04f41038007081e000c023808b009a051c85085a3214900160038065074a087c20b865902c208fc01e86cd00a61144b78800504324c0409e8067011227840918071010a09bc1ac807a81173f0c84a85a3213102261ab943f04de021203dc9e1024601c40c0808503a207ea038d2592e89019e00383a5043e105c18681612de200f423c83cd010a05d4a5f4005800e01941d2821f082e19640b082eb047e014c22896f1002600f41f7922908f2021492c81750009019600383a5043e105c36b8683061a3df202ec007047e001c02e805306ea296452b8a5d22e2203441e96f114be036c237405d80a62ddc7e3405992a2031410583ab2849015eb78800680a70504003404f800e08fc0e781ca809b103c0c9860104ce42c2023d09d216a064c854400d801a0e02021d1db308e42140a290888033431c866814d1c45005e1be8006801b21f40a682728013001c00686d50d0a01340048019047e1b7435b8579007a493c981801704c2010c1b28046809b001c00686d50d721adc343955d01d215e4377803d009a493c10e8017282a010ca1d983106ca17ca026c007001a1b5435c803d2aba0f9c11f825d01d215e411586b7081e1a7c80d8267263214fc741900f01b6017200bc007001e630c06c400d800e1bbc733804f047e003436c86850012006422a852b304626f41d98388801b001c733823f009e18842bc86cf001a002400c801708020692006c007231a399c2bc803d0d1a147c290826f009a02ec006836500a50136003851f01d2004c207823f1cce15e4377803d001e05e4038809905e6015c547804d17122cfc94e89d280af15fc77290f90326440a026c0070026103c11f918d007a013480d8ee500ae08d41088fe303263f7202bc6970bb21a3427986e1225e0e141d594771d05014ea928182809f188400380e90026103c2bc803d1cce463411f825d009a08ac80d404d8b060222025d18d000d011e003823f00320024733804719f6629433182db0d9e005a023c0071cce002400c86ef186e03a4009840f047e14ac01e82cf008e1b3c32c8455002e07841c58391009d011e00386ef059e399c11f80190a56608c9b3818300865b3c0ac40198a5a14c4aa080090032001c01b82710dde00f4023918d06fe03fc32c86d500ca611c621843a807726d45498a71159651f452e40198a5a14c4aa080190096001c36c86b90d6e1a1c0749141081e00f401d921502da02f40609715026e60c423c9549000e450401e87211f99012e00c85310a5a03a40b980bb167a010c3a0863a8033001c29880190dba1b5435b804982e6027200cc0070a5a1bbcaa0800900321a0c35b86b90d9e17c401d807b013100ee003803d0176486c23c4019800e14c436c817301760064156826e8033001c29886d902e634cc05d4009800e2ef400f80090a62012401d918d08ed00260038bbd0af2006c295805300b2013417f800900fa5b3c32c86d50d724b22004c007231a001c02c8bbd00a60bfc02680430032006c2bc80e9089e14ac179804b0db2188437782cd05ce00f48ed825f0026103c73380570012082c74781f903ea019c046858301150236207808901173d3c7d681b31df5022637082670afe028464b4067800e103c01e8067139627644e789dd13a6161c81e4067800e00f420786e113560fec03387d719be28c2033c69707f626c43eb8f57109a0ed46ce4057800e004c207803d02c6345ca1d804f9e220772025c0070d721b3c1c44043800e1b5435b809c8077001c00f805700aa013c05d82ff0cb246340324037847e001a006c51f2d9e02ea003c09301c2066401b800d000e028c06a93b30362091423f80430076042410782a907621f2a021c0670126038401b80a707d20aa426085a48077024c07086f3033200dc01d80ad07fe0844b97403b81c2066403b803b0f560cbc2c386770085) (ReplayFast.packedGroup 6 0x1a2400f85c9000626f407d94b3004e022ca078477010a00140aa801d2e5a373406e401d803a0e1c04240118006172412e89bd003e03eca59802702c6022ca078477010a19641e980511cae00140b2815f02aa003400081210022006e08a814109e100462c48075060e2812006c05104ba0e9c04382911b690016001801f137a03eca59802702c619647a8825d02ae00340c080fd002204340d783d300360d8c0a0806d010e001200dc2792932021c09a401180060bc4a418744801b000c0ab80fb04ca01543a2400380220034001801f287605940af816900260f4406c813d1c1a3e84796806f1f81003600f8013081e000ca1d816502be05a40458057003600dc0e9800d005e0212006c1c5002e0032017c8750105006e23b8479005e03440ac400380ae003c0088013006e14fc04486df000600c498c803d00860be44268ffb1116064408c96630035010e009802101b204f4021809e807b00dc055801e806300dc0d6829930de0cfc22882f91c1e00c40e880468063383c0d68de5030207b476040038022003c01b8031000606b412e89bd053261bc19f92a905f203bc7078f6d007a4ccc023cde51d8100f6707801320ce0b5407182fb0f4e197c70f96cf25de06fc067809f2122424c2668304806309f413d80d31c3e00c4981803c801f003c15480468023007c0458037014e0294009808900760c1c28c88110fba1ecc04c94bb24ce0044a658311048a06442e980f08133296404c941e814f015c05280a7015204b452c80cd0f2e024a054c9b1136e26d404ac6b300ee0c1c04a985a814f627c52740438086383204fc2411c19016e004852e803f012c04f81090cb2011c02d80f726ce44f484b801f032636ba04fc09f00b6011cc2380c3016a03ec08b8f531c3e005cb6791d100121d8c0678f7114e5027e007865e80eb421483383f31f85016e03a805b23b6428a03ad097028a385a02dc14b1c2d00fe01680f50afe04da019d14d264601d2016d0d31c46052c8664029806202fc06080d7017600cc07c80f701da004c01b804b0cc611ec0ba811104fa00a40b98167005a11640bb803f014e027a016c033005205cc00480e50a6900a601b80b50d0a00a400493030a5900a6019804b018203e405d802d017a05d40ac818500260444018847b006e116402d802d006600740a180d5022200c4014801d0729029e0538f051cde3dfc0bf8f68814f017c05390251e523aa40bd9048814f0794170833b014e3d140a8815a814f0cec17081e50326131c0c38305055e056c39c91e900ee3c94c458f2a813f051c7df8f1f1eaa3ee426382d703de041419d82a0807f00cc07c80bb1fc200cc07680f91de600cc07c80a7003a02ec0da803f21e236840548063013d00fe01f81b503ca00cc07b80f9044e5aac7c19887020a02c490581950eee0c8c83b405b80b605da0c3d0e31e82437483c8fd31dba05fe031817b898e06d404f4177a19a434c0c990c681ab05cc08b403381aa00b4014801d0065035606a817581f6041c05a40d5817a004c02580bf01aa0304018847b01ca05d20b6c62102da052c0a34175827a006205dc0310182457401b80ba81eb440c721814b21f102ee07e80f5260602ea011c023143105c616c8096800b001467b403b800a00ea022c0050455001e0228006828f051c00340e581ca001a02dc00500b505b66fa800682c75af40034161800a05da098c0050261054e00282b4829f00140fe4149885a001a0a0c0050b3d04ae0958006827f0014b89413d800a3a0a063c0c7000d04e60028c10826f00141364135800a44fa091cff9000d048600289aa823f0014944411d800a353208cc0052c4d045e8a08006822b0014bb54111800a5c52086d635000d042636e8006820f0dcc00341018daa001a07fc6cf000d03ee35c800681e71adc00340f1800a299a075c0051525038600288cc81bf001454640dd800a0faa06cc00507cd035600283e4819f00141f640cd800a294a065c005061d03260028a94818b1b4c00340b58db2001a059c005147902be0028c4a815b001453c4055800e08c402a8f3d01961ae408b40a7800e029c20d8f4c814f011c05380371e9602ae0458450814f3cfc09c8ddb02fe3d2a052c023135d028e00281ba813700145474099800a38c45294047800e08fc02340958b0e024e0098088808f001c8578547008d023e00381350c421b4c0a38df5029a3f0a046d31f015d022e2a3800681130224559808d1376022c37080b517a1022e003808d13760224559807d016e5b6203ec00701122acc2a38abd0afe103c03e8a4d14c642dc1b98a7706260ca4045408d800e01f40448ab3157a151c0468125039a103c2bf823f02e2097480d408d800a2a64531807d149a08440a4966b012a51aa03ec007000a2a640448ab3157a02344dd82110a8e002453182a90b5620b43d5807d039a04940db91b1031a1c34544407d800e103c2bf8fe700fa440a046c00701120f245594089800e298c046823f01122b2a046cabd1376023427a8037011e08bc5e8408fac362b2a046c007011a26ec07786e109ee586c045408d800a02345318a9904222af48da937c811b2af40028a9914c615fc07789bb05521cea045c23f15950226322844b0539020600491db086501ee032801314c501960328a59000e08fc03d8ca1000e00142c3823f0dbe))) (q (ReplayFast.packedGroup 6 0x2e2d785c90c420ed419b86a90de6002c02483430636009e4618a5100ce28da005c06100c6211a002c5af0002192c32686770c420ed4354800506861eec024884500c20e72002c05f00a214dc52c40018c96193435486df0d2e0c4c00585af007a00043108005076a011c0308042800b0c4c35486df0d2e002c2d7800510ba1edc1a28cd30f8627f43d487e1007a172419b864d0de602cc0708067023e02b41a0834330a2490c8d882690c020414140828704a618fc3c88497040604ec21340058002005c01e800b062617d4279805501be002404d852f0a5a13ec27e84ff024a009c21e91db006a542c09286210b5e172419b86a90de6177c129824b00ee007ca6598670f5e1ea4101884524561e443028e5b30a2046403380ac800301a400286010bf2002c2d783130d2e1aa42fa86df00d61bd419d800110ba20542a2809a8003015c279809b09f603a40198f81004e00040e6406b80d20c4c354806d0f6e222c1a1809b00d614dc8d0406b80d2002c036888b0d520c4c04d85af0d2e1b7c4fe8cd30f52532c197812500d6176442d406b8dbe21542c8867900d6037a036c00b00d21aa418986df0d2e16bc42e87ab2996049402b809b09f601ae04581cc80d30014030803d001616bc18986970c96193435486df076a010e02493ed00a201343eb885d0a6e010a002c00b0626193403483b522e6090c3db87b90f561f64af5800507e901a600583130dbe01a406f809b060e16bc61840698016036c2d783130d2e1aa42fa86df013601dc302884310ba13cc27d80e90066022c87d405781be015627a809a807b002caf68647049e1ebc41e80db2851002e02b8037076a015418986970c96193435486df007a0de403585ff04d201a49f6806d2302214caf594cb049a002cab483f50fae1da429b81f1021e0bf4bd0827701621d843a984f90a02065c8f5813301224e82005c0550d521934325806b00da4604af5824d00c217fc134806927da1b7c189869710a6043ca6582f700163e340f8853704ed002e0f182fd001501b6354864d0c9601542ff806927da0ed418986970dbe1f6444683f707ea3fdc0f382f710b60a9c19787a90e3214dc087827680d30ed434b86df00d101ae1da83130d2e1b7c8b980698f6e1ee43d587d92bd60fd4153884c807b0cdc37980d9076a015418982990c96193435485f504ba2a0c034917327da17fc300806d007a01ac14092bd201901b61da83130d2e1b7c3e187c90f82460442988910fae532c0858ff707ee066c1fa406b876a2a0c34b8337007a0a6c151987280d31edc3dc87ab0f821f6459b95ea80cf1e549dc839f0522019c09c86890d161a0c5d2835c80cf23d43ca93b9052204fc345867e80ab015402bc03701d5015602a8066809b0fdc02683f480ab0ed4325864d0d5200dc471804927da161c028cf8d009a55a2021c31301360ed4325864d0d52010c02885f90682236c024405181361aa41da80430b5e0c4c34b864b0c9a1b7c023806104d201249f68055122255a41fa825303e21f5c41c87ab10ba0cc4085805080ab192c04d86a9076a010c326804700c201249f6804d1f1a07c418983f70fae1eac19886df0d2e16bc42e810b022620e4129826900a302c420f8424809b078c0ff40498e461ee444887d923420fdc17483f4808f16bc18983b50d52090c1a0893703ce1eec3dc88450fb218141fa806303fd010e2d783132bda06ac3d485f92b9d00f653880eb219e2a0a000c16b000100c60248000805f0a3c000402782ba000200fc173000100760bc8000803703fc0004017818a0002008c16f0001003e000817d009500360b68fe0800f041c00040058b5e00142c5824f06261ab4003806100c60d143dd884501b61812003c0e7043600162d783b506261ab434b96dd1fee24dc8c48d831f1a092c12782530009000e2d783b506261ab4129824f04961a5c1228d97000655a47fb89372312360c7c68005911609ac0f180e70f56532c17e9858800716bc1da800500060fd2002c3130d5a1a5c36f87d70fb221743dc93ed0a6e26c2001c3b506261ab419b86970de60bcc47a80d91352000cab986f92e12222c13581e70f561f04218854d00d6042ca65400380020bcc16c8e59039209ec32f865d000e611c062801919f608ea000c01300ae00dc00f808b002e000c00f800f02c6001432c98470002022c0268011001a03f4633808f05f24264833909d09ae079c0b8400d800a00342784011803e003c04582f91c1d0036001801f001e0004045800502c6005c02684dd0986196427282f901123854707909920ce4274326858d012d001600180fb000a00348ed826f26460d6401b801f01160be4be28088801b007c00780850116005a002c01f001e022c002800d08f2005c042400d8006034c0a080c6800b000c00f800f011603ec190826f06d20d9c04296ab2f11000601b801f0116000c07d940f04ba26f4a598477004e02140b186590036014472b80110006007c4de80fb2966009c045940f08ee02141318163000a057c0f98165011e006c028865902aa003408e800119ce01a4090816107e61f2a00dc01f000626f407d8f5101160f4c96281270035004600f808b000603ec2e4940f137a52cc7a88477004e02140088127003a4b1400dd72d00360974180839f020645aa00ec5c900221a2412e93b90022) (q (ReplayFast.packedGroup 5 0x4c06f83070292002406f8001220202ba000c0110006005400c8093006e00040038a70800300dc47180eb00020a64ab996db11161eacbe894cb136a0104094818f04aa13dc00b40118126000c00a86970d52000401b80eb148e001c53880112ace5b6c1538a0a8033002402c80038012000c06f801900021aa437980150d2e191400d970f1416077c029401b81b6191401540198006002402e40038026022436f80030b9217d400381cb18c1000e2d785c90bea005406d83070316025404980010136290c00b96db09ee003c0c7812d0005005e0008cd32e1900560048013006e295c52e80890dbe296427a961a802303ac1da8a70801f0ed4a6587a90f5644643da87d72ae63fdc9f683f507ee000426b82d903e20892006c22900290026006800901e60042004c0170012022c00f805a80130064006800f006e004c01080090602001c045804f008a097480e40098116002200cc01900360034292401b801a006a00cc019023601e200dc08b013900660068070802f0034342801181160402006c0170012003400f8019017214d2006c017001200dc0038621001e004c025830101020974010801b0022007405b852d004e028cc638c67004a003401680cb0262048c65c83f3024a001c01d807b016612440644027ac9601e200ec25d002e004c003840f008a406c2c180888037003c0108017001200dc180825d0096004c00381cd081e011480d8267002e004c80f80010111003e009800e8033022c004801f084614d40149364801f001c09e8019001e082c06c808b003a00440e686e1081e020401f803309ca2ae4146807c8033022c004801902021a14079852f0062006408080f301020024342852d01b200e486b815321f5006600480d9003204f400d840f1f9a009c01781832d9e1d8a013c0270031006e00480d9039a023400f802d318e0a9403996cf0385006600d800901b214b429a868d016e007c2078019026e15fc72190eb028a0534881832b21f100667e6832b003100ce207857f21a9009e00d8037069d00160958001158e001400080c903aa297a005ca5f0192292432381de800b00040958a72800300dc0028001000e188436f80a114e1001600380010bea29b4c3c924f00e2161c45a4001800a00040664005866e00040028299076a00dc005862114ba296432385871fee222c41c90ff060e019452b400b8bea61e40a7865d05ce0bac31f9413078500161da8001000a1974179956907ea1f5c3ec87b9006e0ed419b86a90de601fc34985af004e296418d980308610016000807f076a000419b864b0c9a1aa437985c90d2616bc002800b00be01343eb8431004d) (ReplayFast.packedGroup 2 0x3702920004004809300022b1c00380050022000c18386df000e00540008a7311d60c4c00786ad2ace55ccb6d97a3001604bc09482d51116063c00684f70b620cb2008c0030026001c0a48010801300245574011801200040118015011226dc539812d001d000e154800901d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38183 : (runProg 6 (evenMask 217) (s38183,get4 s38183 0) p38183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h44 h48 h64 h76 h84 h90 h100 h102 h107 h112 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38183 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7526 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4989,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R Z5542 u107 107),Z1635,Z1635⟩,⟨Z2632,Z6811,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,Z7725,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5107 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1822,(R Z5760 u107 107),Z1822,Z1822⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z386,Z4215,(R Z7831 u119 119),Z386⟩,⟨Z1210,Z5234,Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z6134,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7036 u119 119),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4570,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1471 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2403 48),(R (R Z6554 u28 28) u44 44),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3498,Z7276,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7568 u28 28),(R u65 Z25 65)⟩,⟨Z798,(R Z5024 u107 107),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5588 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6851,Z2666,Z2666⟩⟩,⟨⟨(R Z296 u102 102),(R Z4059 u90 90),(R Z7749 u28 28),(R Z296 u102 102)⟩,⟨Z1082,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z5827,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3019 57),Z6962,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4311 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2169,Z6262,Z2169,Z2169⟩,⟨Z3337,(R Z7081 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z644,Z4731,Z644,Z644⟩,⟨(R u126 Z1536 126),(R Z5422 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2453 u107 107),(R Z6626 u119 119),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3545,(R Z7353 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z7605,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R Z5063 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,Z5626,Z1714,Z1714⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6877 u119 119),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7768 u28 28) u119 119),(R u71 Z322 71)⟩,⟨Z1113,(R (R Z5167 u20 20) u84 84),Z1113,Z1113⟩,⟨(R (R u38 Z1950 38) u46 46),Z5998,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z3069 u107 107),(R Z6993 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z484,Z4383,Z484,Z484⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u44 44),(R Z6346 u119 119),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3385,(R Z7148 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z682,(R Z4928 u107 107),Z682,Z682⟩,⟨Z1578,(R Z5453 u100 100),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u119 119),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7444 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7650 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1768,(R (R Z5678 u100 100) u107 107),Z1768,Z1768⟩,⟨(R (R u120 (R Z2929 u119 119) 120) u128 128),Z6896,(R (R u120 (R Z2929 u119 119) 120) u128 128),(R (R u120 (R Z2929 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4159 u20 20) u84 84),Z7801,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6047,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7016,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4467,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1386,(R Z5346 u90 90),Z1386,Z1386⟩,⟨Z2328,(R Z6409 u28 28),Z2328,Z2328⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),Z4953,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,Z5508,Z1597,Z1597⟩,⟨Z2585,Z6757,Z2585,Z2585⟩,⟨Z3627,(R Z7479 u44 44),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R (R Z7530 u28 28) u119 119),(R u1 Z12 1)⟩,⟨Z754,(R Z4994 u100 100),Z754,Z754⟩,⟨Z1643,Z5550,Z1643,Z1643⟩,⟨Z2643,(R Z6829 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R Z7736 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5114 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1830,Z5777,Z1830,Z1830⟩,⟨(R u121 Z2961 121),(R Z6931 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4251,(R Z7852 u119 119),(R u1 Z395 1)⟩,⟨(R u120 Z1223 120),Z5242,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2126 121),(R Z6154 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z597 76),(R Z4599 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1481,(R (R Z5389 u90 90) u107 107),Z1481,Z1481⟩,⟨(R u48 Z2408 48),(R Z6586 u44 44),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z5031,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5593 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6859 u44 44),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),(R Z4074 u100 100),(R (R Z7753 u28 28) u119 119),(R u7 Z304 7)⟩,⟨Z1092,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1092,Z1092⟩,⟨(R u38 Z1927 38),Z5891,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z3029 57),(R Z6967 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z450,(R Z4322 u100 100),Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5283 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z6279 u44 44),Z2177,Z2177⟩,⟨Z3352,(R Z7103 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z650,(R (R Z4907 u20 20) u84 84),Z650,Z650⟩,⟨(R Z1547 u90 90),(R Z5431 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6646,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3563,(R Z7357 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R Z7614 u44 44),(R u65 Z63 65)⟩,⟨Z871,(R (R Z5068 u20 20) u84 84),Z871,Z871⟩,⟨Z1726,Z5642,Z1726,Z1726⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6884,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4135 u20 20) u84 84),(R Z7775 u119 119),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R (R Z5181 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),(R Z6014 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨Z1368,(R (R Z5328 u90 90) u100 100),Z1368,Z1368⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6363 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3412,Z7156,Z3412,Z3412⟩⟩,⟨⟨Z689,Z4936,Z689,Z689⟩,⟨Z1582,Z5471,Z1582,Z1582⟩,⟨Z2560,(R Z6721 u28 28),Z2560,Z2560⟩,⟨Z3596,(R (R Z7449 u28 28) u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7690 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R (R (R Z5090 u20 20) u84 84) u100 100),Z932,Z932⟩,⟨Z1787,(R Z5685 u100 100),Z1787,Z1787⟩,⟨(R u57 Z2940 57),(R Z6900 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4168 u20 20) u84 84),(R Z7811 u119 119),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5214,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6070,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7020,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4484 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,(R (R Z5353 u90 90) u100 100),Z1391,Z1391⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨Z3452,(R Z7244 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),Z4961,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1602,Z5513,Z1602,Z1602⟩,⟨Z2596,(R Z6769 u28 28),Z2596,Z2596⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R Z7542 u44 44),(R u1 Z16 1)⟩,⟨(R u48 Z774 48),(R Z5001 u100 100),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1655 u128 128),(R Z5558 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2655,(R Z6841 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z261,Z3886,(R Z7741 u28 28),Z261⟩,⟨(R u117 Z1058 117),(R (R Z5119 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1839 u44 44),(R Z5790 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6939,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4266 u90 90) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5249 u100 100) u107 107),Z1235,Z1235⟩,⟨Z2145,(R Z6166 u119 119),Z2145,Z2145⟩,⟨Z3321,(R Z7064 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4619 u107 107),Z620,Z620⟩,⟨Z1490,(R Z5396 u90 90),Z1490,Z1490⟩,⟨Z2413,Z6606,Z2413,Z2413⟩,⟨Z3521,Z7302,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R (R Z7593 u28 28) u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5046,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5611,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,Z6864,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z314 7),Z4091,(R Z7760 u28 28),(R u7 Z314 7)⟩,⟨(R Z1100 u30 30),(R (R Z5155 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1934 38),Z5962,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z3033 57),(R Z6972 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4335 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5291,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2186,(R Z6311 u28 28),Z2186,Z2186⟩,⟨Z3359,(R Z7130 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z654,(R (R (R Z4912 u20 20) u84 84) u107 107),Z654,Z654⟩,⟨Z1557,Z5438,Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z6666,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,Z7403,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R (R Z7629 u44 44) u119 119),(R u65 Z67 65)⟩,⟨Z883,(R (R (R Z5074 u20 20) u84 84) u90 90),Z883,Z883⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5664 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6888,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7780,(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5192 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6029,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,Z7002,Z3107,Z3107⟩⟩,⟨⟨Z519,(R Z4422 u100 100),Z519,Z519⟩,⟨Z1374,(R Z5334 u90 90),Z1374,Z1374⟩,⟨(R Z2316 u46 46),Z6378,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3422,Z7183,Z3422,Z3422⟩⟩,⟨⟨Z696,(R (R Z4940 u90 90) u100 100),Z696,Z696⟩,⟨Z1586,(R Z5480 u107 107),Z1586,Z1586⟩,⟨Z2567,Z6732,Z2567,Z2567⟩,⟨Z3612,Z7463,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3863,(R (R Z7696 u28 28) u119 119),(R Z163 u12 12)⟩,⟨(R Z942 u20 20),(R (R Z5096 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1803,(R Z5697 u100 100),Z1803,Z1803⟩,⟨(R u57 Z2944 57),Z6914,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4172 u20 20) u84 84),(R Z7823 u44 44),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5222,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6087 u44 44),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7026 u119 119),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4506 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1427,(R (R Z5358 u90 90) u100 100),Z1427,Z1427⟩,⟨(R Z2345 u125 125),(R Z6478 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,(R (R Z7253 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4970 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5520,Z1606,Z1606⟩,⟨(R Z2611 u118 118),Z6786,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3654,(R Z7512 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,Z7559,(R u65 Z20 65)⟩,⟨Z787,Z5016,Z787,Z787⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨(R Z2662 u119 119),(R Z6845 u28 28),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z287,(R (R Z4050 u20 20) u84 84),(R Z7745 u28 28),Z287⟩,⟨Z1076,(R (R Z5126 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u38 Z1873 38),(R Z5809 u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4283 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5256 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6218 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩,⟨⟨Z628,Z4674,Z628,Z628⟩,⟨(R Z1498 u125 125),(R Z5411 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6614 u44 44),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3528,(R Z7333 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z7597,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5058 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5617 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2764 117),Z6869,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,(R (R Z7764 u28 28) u44 44),(R u71 Z318 71)⟩,⟨Z1104,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1104,Z1104⟩,⟨(R (R u38 Z1945 38) u46 46),Z5975,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u121 Z3048 121),(R Z6981 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4367,Z473,Z473⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨Z3376,(R Z7135 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4919 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1563,(R Z5446 u100 100),Z1563,Z1563⟩,⟨(R u121 Z2535 121),(R Z6691 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R Z7419 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7636,(R u65 Z71 65)⟩,⟨Z909,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z909,Z909⟩,⟨(R Z1763 u102 102),(R Z5671 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2923 120),Z6892,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4152 u20 20) u84 84),(R Z7795 u119 119),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6038,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u128 128),Z7009,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4445,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R (R Z5340 u90 90) u100 100),Z1379,Z1379⟩,⟨Z2322,(R Z6387 u44 44),Z2322,Z2322⟩,⟨Z3428,(R Z7205 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z702,(R Z4947 u90 90),Z702,Z702⟩,⟨Z1591,Z5494,Z1591,Z1591⟩,⟨Z2579,Z6741,Z2579,Z2579⟩,⟨Z3616,Z7469,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3873,(R Z7708 u44 44),(R u76 Z178 76)⟩,⟨(R Z966 u84 84),(R (R Z5102 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5753 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2948 57),(R Z6922 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4187 u20 20) u84 84),(R Z7827 u44 44),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z5227,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2091 57),Z6106,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3233 u64 64),(R Z7030 u119 119),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4555 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1447,(R Z5374 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2393 126),(R Z6539 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z7267,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),Z4977,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5526 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2620,(R Z6796 u28 28),Z2620,Z2620⟩,⟨Z3663,(R Z7518 u44 44),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R Z7527 u28 28) u44 44),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4990,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5545,Z1637,Z1637⟩,⟨Z2634,Z6813,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R Z7727 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1024,(R (R Z5109 u20 20) u84 84),Z1024,Z1024⟩,⟨Z1824,Z5762,Z1824,Z1824⟩,⟨(R u121 Z2955 121),Z6927,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4223,(R Z7843 u44 44),Z387⟩,⟨(R u120 Z1212 120),(R Z5235 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2115 121),Z6138,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7048,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4583,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1472 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2404 48),(R Z6562 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3500,(R Z7283 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R Z5027 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1674 1),(R (R Z5589 u100 100) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2668,(R Z6852 u44 44),Z2668,Z2668⟩⟩,⟨⟨(R Z297 u102 102),Z4063,(R (R Z7750 u28 28) u44 44),(R Z297 u102 102)⟩,⟨Z1083,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1083,Z1083⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3020 57),Z6964,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4312 u90 90),Z436,Z436⟩,⟨(R u121 Z1276 121),Z5276,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6270,Z2171,Z2171⟩,⟨Z3339,(R Z7085 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z646,(R (R Z4904 u20 20) u84 84),Z646,Z646⟩,⟨(R u126 Z1541 126),Z5425,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2463 48),Z6634,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3546,(R Z7354 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,Z7607,(R u1 Z44 1)⟩,⟨Z859,(R (R (R Z5064 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨Z1715,Z5630,Z1715,Z1715⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),(R Z6878 u44 44),(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7769,(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5170 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨Z3071,(R Z6994 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),(R Z4387 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R Z5321 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2214 u44 44),Z6350,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3386,Z7153,Z3386,Z3386⟩⟩,⟨⟨Z684,Z4929,Z684,Z684⟩,⟨Z1579,(R Z5464 u107 107),Z1579,Z1579⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z7445 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7668,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1770,(R (R Z5679 u100 100) u107 107),Z1770,Z1770⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),(R Z6897 u44 44),(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4165 u20 20) u84 84),(R Z7808 u44 44),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5208,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6050,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7017,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4474 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1388,(R Z5347 u90 90),Z1388,Z1388⟩,⟨Z2330,(R Z6410 u28 28),Z2330,Z2330⟩,⟨Z3446,Z7222,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,(R Z5509 u100 100),Z1598,Z1598⟩,⟨Z2586,Z6759,Z2586,Z2586⟩,⟨Z3642,Z7480,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7531,(R u1 Z13 1)⟩,⟨Z758,(R Z4996 u100 100),Z758,Z758⟩,⟨Z1646,(R Z5551 u107 107),Z1646,Z1646⟩,⟨Z2647,Z6834,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R (R Z7737 u28 28) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1051,Z1051⟩,⟨Z1831,Z5778,Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6933,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4255 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),Z5245,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z6155 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z598 76),(R Z4602 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1484,(R Z5391 u90 90),Z1484,Z1484⟩,⟨(R u48 Z2409 48),(R Z6587 u44 44),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,(R Z7297 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5596 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6860,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4075 u100 100),(R Z7754 u28 28),(R u7 Z305 7)⟩,⟨Z1095,(R (R Z5149 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u38 Z1928 38),(R Z5939 u44 44),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3030 57),Z6968,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z457,Z4330,Z457,Z457⟩,⟨(R Z1282 u90 90),(R Z5284 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z6286,Z2180,Z2180⟩,⟨Z3353,(R Z7124 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z651,(R (R Z4908 u20 20) u84 84),Z651,Z651⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6650 u119 119),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3564,Z7378,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7615,(R u65 Z64 65)⟩,⟨Z873,(R (R Z5071 u20 20) u84 84),Z873,Z873⟩,⟨(R u38 Z1729 38),Z5646,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2842,Z6885,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4139 u20 20) u84 84),Z7777,(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),(R (R Z5182 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z6018,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6999 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4402,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1369,(R Z5330 u90 90),Z1369,Z1369⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨Z3413,(R Z7163 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z692,(R Z4937 u90 90),Z692,Z692⟩,⟨Z1583,Z5472,Z1583,Z1583⟩,⟨Z2561,Z6723,Z2561,Z2561⟩,⟨Z3609,(R Z7451 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7692 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R (R Z5092 u20 20) u84 84),Z935,Z935⟩,⟨Z1788,(R Z5686 u100 100),Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z6908,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4169 u20 20) u84 84),(R Z7812 u44 44),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 (R u38 Z2041 38) 48),Z6074,(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨(R u126 Z3205 126),(R Z7021 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4492 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1392,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1392,Z1392⟩,⟨Z2339,(R Z6434 u44 44),Z2339,Z2339⟩,⟨Z3454,(R Z7248 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),Z4965,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,Z5515,Z1603,Z1603⟩,⟨Z2602,Z6774,Z2602,Z2602⟩,⟨Z3649,Z7493,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7547,(R u1 Z17 1)⟩,⟨(R u48 Z778 48),(R Z5012 u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1656 u128 128),Z5560,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2659,(R Z6842 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u38 Z262 38),Z3899,(R Z7742 u28 28),(R u38 Z262 38)⟩,⟨(R u117 Z1064 117),(R (R Z5121 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1842 u44 44),(R Z5794 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6941,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4267 u90 90) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5250 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6178,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3322,(R Z7067 u119 119),Z3322,Z3322⟩⟩,⟨⟨Z621,Z4627,Z621,Z621⟩,⟨(R Z1495 u125 125),(R Z5403 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2441,Z6609,Z2441,Z2441⟩,⟨Z3522,(R Z7303 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5050,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5612,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2697 120),(R Z6865 u44 44),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4099,(R Z7761 u28 28),(R u7 Z315 7)⟩,⟨(R Z1101 u30 30),(R (R Z5156 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1936 38),Z5966,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3034 57),Z6973,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4339,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1312 u28 28),Z5301,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2187,Z6314,Z2187,Z2187⟩,⟨Z3372,(R Z7132 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R Z4913 u20 20) u84 84),Z657,Z657⟩,⟨Z1559,Z5441,Z1559,Z1559⟩,⟨(R u57 Z2516 57),(R Z6674 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,Z7406,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7630,(R u65 Z68 65)⟩,⟨Z884,(R (R (R Z5075 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5666 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6889,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7787 u44 44),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5193 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6030,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3117,Z7003,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z522 76),Z4431,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1375,(R Z5335 u90 90),Z1375,Z1375⟩,⟨(R Z2318 u46 46),Z6382,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3424,Z7197,Z3424,Z3424⟩⟩,⟨⟨Z699,(R (R Z4943 u90 90) u107 107),Z699,Z699⟩,⟨Z1588,Z5482,Z1588,Z1588⟩,⟨Z2572,Z6733,Z2572,Z2572⟩,⟨Z3613,(R Z7464 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,Z7697,(R Z164 u20 20)⟩,⟨Z943,(R (R Z5097 u20 20) u84 84),Z943,Z943⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5700 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),(R Z6916 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4181 u20 20) u84 84),Z7824,(R u71 Z364 71)⟩,⟨Z1182,(R Z5223 u100 100),Z1182,Z1182⟩,⟨Z2083,Z6089,Z2083,Z2083⟩,⟨Z3211,(R Z7027 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z586 76),(R Z4507 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),(R (R Z5361 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2346 u125 125),(R Z6479 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,(R Z7255 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z4971,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5522 u100 100),Z1614,Z1614⟩,⟨(R Z2612 u118 118),Z6788,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3656,Z7514,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7561 u44 44),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),Z5019,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z6847 u28 28) u119 119),Z2663,Z2663⟩⟩,⟨⟨Z290,(R (R Z4051 u20 20) u84 84),(R Z7746 u28 28),Z290⟩,⟨Z1077,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1077,Z1077⟩,⟨(R u38 Z1876 38),(R Z5810 u107 107),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6954,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5257 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2163,Z6226,Z2163,Z2163⟩,⟨Z3326,Z7075,Z3326,Z3326⟩⟩,⟨⟨Z631,Z4687,Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z5417 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6615 u44 44),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3530,Z7336,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,Z7598,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5059 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5619 u107 107),Z1706,Z1706⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R Z6874 u44 44),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4119,(R (R (R Z7765 u28 28) u44 44) u119 119),(R u71 Z319 71)⟩,⟨Z1105,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨(R (R u38 Z1946 38) u46 46),Z5978,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u121 Z3055 121),(R Z6982 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4371,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R Z5313 u90 90),Z1358,Z1358⟩,⟨Z2207,(R Z6334 u44 44),Z2207,Z2207⟩,⟨Z3378,(R (R Z7136 u28 28) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4920 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,(R Z5448 u100 100),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6694 u44 44),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3577,(R Z7424 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7646 u28 28),Z88⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5672 u100 100) u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),Z6893,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4153 u20 20) u84 84) u107 107),Z7798,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5200 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6042,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3121,Z7011,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z573 76),Z4447,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,(R Z5342 u90 90),Z1381,Z1381⟩,⟨Z2323,Z6390,Z2323,Z2323⟩,⟨Z3430,Z7207,Z3430,Z3430⟩⟩,⟨⟨Z703,(R Z4950 u90 90),Z703,Z703⟩,⟨Z1592,Z5498,Z1592,Z1592⟩,⟨Z2581,Z6743,Z2581,Z2581⟩,⟨Z3618,(R Z7470 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3874,Z7713,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5755 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2949 121),Z6923,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4191 u90 90),(R Z7828 u44 44),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5229,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3234 u64 64),(R Z7031 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4559,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1461,(R Z5376 u90 90),Z1461,Z1461⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6542 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3489,(R Z7268 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z740 71),Z4978,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5527 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6798,Z2623,Z2623⟩,⟨Z3670,(R Z7523 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R Z7528 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4992 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,Z5546,Z1638,Z1638⟩,⟨Z2637,(R Z6814 u44 44),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R Z7733 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R Z5110 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1825,Z5766,Z1825,Z1825⟩,⟨(R u121 Z2956 121),(R Z6928 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R Z7844 u44 44),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R Z5238 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2117 121),Z6146,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7049 u44 44),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),Z4587,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1475,(R (R Z5385 u90 90) u107 107),Z1475,Z1475⟩,⟨(R u48 Z2406 48),Z6570,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,Z7285,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7584 u44 44),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),(R Z5028 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1675 1),(R Z5590 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2669,Z6856,Z2669,Z2669⟩⟩,⟨⟨(R Z298 u102 102),Z4067,(R Z7751 u28 28),(R Z298 u102 102)⟩,⟨Z1088,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1088,Z1088⟩,⟨(R Z1919 u102 102),Z5856,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3021 57),Z6965,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,Z4315,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5277 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6274,Z2173,Z2173⟩,⟨Z3341,(R Z7091 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z647,(R (R (R Z4905 u20 20) u84 84) u90 90),Z647,Z647⟩,⟨(R u126 Z1542 126),Z5426,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6638 u44 44),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3547,(R Z7355 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R Z7608 u44 44),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5065 u20 20) u84 84),Z864,Z864⟩,⟨(R u38 Z1723 38),Z5631,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6879 u44 44),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4130 u20 20) u84 84),Z7771,(R u71 Z325 71)⟩,⟨Z1116,(R (R Z5171 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6006,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6995 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z493,Z4391,Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5322 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨Z3388,(R Z7154 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z686,Z4931,Z686,Z686⟩,⟨Z1580,Z5467,Z1580,Z1580⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6715,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R Z7446 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7688 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5088 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,(R Z5681 u100 100),Z1773,Z1773⟩,⟨(R u57 Z2938 57),Z6898,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4166 u20 20) u84 84),Z7809,(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5209,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z6062 u28 28),Z2030,Z2030⟩,⟨(R u62 Z3181 62),(R Z7018 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4475 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1389,(R Z5350 u90 90),Z1389,Z1389⟩,⟨Z2332,(R Z6411 u28 28),Z2332,Z2332⟩,⟨Z3447,(R Z7223 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),Z4958,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z5511,Z1600,Z1600⟩,⟨Z2589,(R Z6760 u44 44),Z2589,Z2589⟩,⟨Z3644,Z7481,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z7532,(R u1 Z14 1)⟩,⟨(R u48 Z768 48),(R Z4997 u100 100),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1649,(R Z5553 u107 107),Z1649,Z1649⟩,⟨Z2648,(R Z6839 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R Z7738 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5117 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1834,Z5782,Z1834,Z1834⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4259 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),Z5246,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2131 u107 107),Z6158,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3319,Z7061,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4615 u107 107),Z599,Z599⟩,⟨Z1485,(R Z5392 u90 90),Z1485,Z1485⟩,⟨(R u48 Z2411 48),Z6594,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3517,Z7299,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z5035,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5597 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6861,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4083,(R Z7757 u28 28),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R (R Z5151 u20 20) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1930 38),Z5954,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z3031 57),Z6969,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4331,Z459,Z459⟩,⟨Z1296,Z5286,Z1296,Z1296⟩,⟨Z2183,Z6294,Z2183,Z2183⟩,⟨Z3355,(R Z7128 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z652,(R (R (R Z4909 u20 20) u84 84) u100 100),Z652,Z652⟩,⟨Z1554,(R Z5434 u107 107),Z1554,Z1554⟩,⟨Z2507,Z6654,Z2507,Z2507⟩,⟨Z3566,(R Z7392 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R Z7623 u44 44),(R u65 Z65 65)⟩,⟨Z881,(R (R Z5072 u20 20) u84 84),Z881,Z881⟩,⟨Z1746,Z5652,Z1746,Z1746⟩,⟨Z2843,Z6886,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4140 u20 20) u84 84),(R Z7778 u44 44),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R (R Z5185 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z6022,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,(R (R Z7000 u28 28) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R Z515 u12 12),Z4415,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,(R (R Z5331 u90 90) u107 107),Z1372,Z1372⟩,⟨Z2308,Z6370,Z2308,Z2308⟩,⟨Z3415,Z7165,Z3415,Z3415⟩⟩,⟨⟨Z693,(R Z4938 u90 90),Z693,Z693⟩,⟨Z1584,(R Z5475 u107 107),Z1584,Z1584⟩,⟨Z2563,Z6726,Z2563,Z2563⟩,⟨Z3610,(R Z7457 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R (R Z7693 u28 28) u44 44),Z141⟩,⟨(R Z938 u20 20),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,(R Z5693 u100 100),Z1790,Z1790⟩,⟨(R u57 Z2942 57),Z6912,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4170 u20 20) u84 84),(R Z7813 u44 44),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6082,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u126 Z3206 126),Z7024,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4494 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1393,(R (R Z5355 u90 90) u100 100),Z1393,Z1393⟩,⟨(R Z2342 u125 125),(R Z6435 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3455,(R Z7249 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),Z4966,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1604,Z5516,Z1604,Z1604⟩,⟨(R Z2607 u118 118),(R Z6783 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3651,(R Z7497 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7548 u44 44),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),Z5013,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1657 u128 128),Z5564,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2660 u119 119),(R Z6843 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z3903 u20 20) u84 84),(R Z7743 u28 28),(R u38 Z267 38)⟩,⟨(R u117 Z1067 117),(R (R Z5122 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1844 u44 44),(R Z5802 u107 107),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6942 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5252 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6194 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨Z623,Z4643,Z623,Z623⟩,⟨(R Z1496 u125 125),(R Z5406 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2443,Z6610,Z2443,Z2443⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7595 u28 28),Z35⟩,⟨(R u65 Z845 65),Z5056,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2703 120),Z6866,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4102,(R (R Z7762 u28 28) u119 119),(R u7 Z316 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1937 38),Z5970,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3045 121),Z6976,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4347,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5302,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2188,Z6318,Z2188,Z2188⟩,⟨Z3373,(R (R Z7133 u28 28) u44 44),Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R Z4915 u20 20) u84 84),Z663,Z663⟩,⟨Z1560,(R Z5444 u100 100),Z1560,Z1560⟩,⟨(R u57 Z2521 57),Z6678,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R Z7413 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R Z7631 u119 119),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5667 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2850 u56 56),Z6890,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4150 u20 20) u84 84),(R Z7791 u44 44),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6031,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u128 128),(R Z7005 u44 44),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4435 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,(R Z5338 u90 90),Z1376,Z1376⟩,⟨(R Z2319 u46 46),Z6383,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3425,(R Z7198 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z700,(R Z4944 u90 90),Z700,Z700⟩,⟨Z1589,Z5486,Z1589,Z1589⟩,⟨Z2573,(R Z6738 u28 28),Z2573,Z2573⟩,⟨Z3614,Z7466,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3866,Z7698,(R (R Z165 u12 12) u20 20)⟩,⟨Z958,(R (R Z5100 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1814 u100 100),(R Z5701 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2946 57),Z6919,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4182 u20 20) u84 84),Z7825,(R u71 Z365 71)⟩,⟨Z1184,Z5225,Z1184,Z1184⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z7028,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z587 76),(R Z4510 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1439 76),(R (R Z5362 u90 90) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),(R Z6534 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R Z7261 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),Z4973,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5523 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6789 u44 44),Z2613,Z2613⟩,⟨Z3658,Z7515,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7562 u44 44),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z5021 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1666 1),Z5580,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u119 119),Z6848,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z294,Z4054,(R (R Z7747 u28 28) u119 119),Z294⟩,⟨Z1079,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z1079,Z1079⟩,⟨(R Z1897 u53 53),(R Z5816 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6959,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),Z5269,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2164,Z6234,Z2164,Z2164⟩,⟨Z3328,Z7077,Z3328,Z3328⟩⟩,⟨⟨Z632,Z4691,Z632,Z632⟩,⟨(R u126 Z1530 126),(R Z5419 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2451 u112 112),Z6618,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,Z7602,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z5060 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5623 u107 107),Z1712,Z1712⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6875,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4123 u20 20) u84 84),(R Z7766 u28 28),(R u71 Z320 71)⟩,⟨Z1107,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1107,Z1107⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5990 u28 28),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u121 Z3057 121),(R Z6988 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4374 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1361,(R (R Z5315 u90 90) u100 100),Z1361,Z1361⟩,⟨(R Z2210 u44 44),Z6338,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,Z7145,Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4925 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1566,(R Z5449 u100 100),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R (R Z6699 u44 44) u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7434 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7647 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R (R Z5674 u100 100) u107 107),Z1765,Z1765⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z6894,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7799 u44 44),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5202 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6043,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3123 u128 128),(R Z7012 u44 44),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4450,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1384,(R (R Z5343 u90 90) u107 107),Z1384,Z1384⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨Z3441,Z7210,Z3441,Z3441⟩⟩,⟨⟨Z704,(R Z4951 u90 90),Z704,Z704⟩,⟨Z1594,Z5501,Z1594,Z1594⟩,⟨Z2582,(R Z6744 u44 44),Z2582,Z2582⟩,⟨Z3619,Z7471,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7714 u44 44),Z194⟩,⟨(R Z968 u84 84),(R (R Z5105 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,(R Z5756 u107 107),Z1819,Z1819⟩,⟨(R u121 Z2951 121),Z6924,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4195,(R (R Z7829 u44 44) u119 119),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),Z5230,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2097 57),(R Z6130 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3256,(R Z7032 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z591 76),Z4565,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1469 u30 30),(R Z5380 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R Z6543 u28 28),Z2401,Z2401⟩,⟨Z3491,Z7273,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z742 71),(R Z4982 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z5530 u100 100),Z1633,Z1633⟩,⟨Z2625,(R Z6808 u28 28),Z2625,Z2625⟩,⟨Z3672,(R Z7524 u28 28),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7529 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z4993 u100 100) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z5549,Z1640,Z1640⟩,⟨Z2642,Z6821,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R Z7734 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5113 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1828,Z5767,Z1828,Z1828⟩,⟨(R u121 Z2957 121),Z6929,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R (R Z7845 u44 44) u119 119),(R u1 Z392 1)⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6150,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7055,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4591 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1476,(R (R Z5388 u90 90) u107 107),Z1476,Z1476⟩,⟨(R u48 Z2407 48),Z6582,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,(R Z7288 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨Z811,Z5030,Z811,Z811⟩,⟨Z1680,(R Z5592 u100 100),Z1680,Z1680⟩,⟨Z2674,Z6858,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z302 7),Z4071,(R Z7752 u28 28),(R u7 Z302 7)⟩,⟨Z1089,(R (R (R Z5137 u20 20) u84 84) u100 100),Z1089,Z1089⟩,⟨(R u38 Z1925 38),Z5868,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3022 57),Z6966,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,Z4319,Z446,Z446⟩,⟨(R u121 Z1279 121),(R Z5279 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,(R Z6278 u44 44),Z2175,Z2175⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z649,(R (R Z4906 u20 20) u84 84),Z649,Z649⟩,⟨(R u126 Z1546 126),Z5429,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6639 u44 44),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3550,(R Z7356 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,Z7613,(R u65 Z62 65)⟩,⟨Z869,(R (R Z5067 u20 20) u84 84),Z869,Z869⟩,⟨(R u38 Z1724 38),Z5638,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 Z2790 62),(R (R Z6880 u44 44) u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4131 u20 20) u84 84),(R Z7772 u44 44),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R (R Z5178 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),Z6010,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z509,Z4397,Z509,Z509⟩,⟨(R Z1366 u28 28),(R Z5325 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2284 76),(R Z6362 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3390,Z7155,Z3390,Z3390⟩⟩,⟨⟨Z687,Z4935,Z687,Z687⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6716,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,(R Z7448 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R Z7689 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R (R Z5089 u20 20) u84 84),Z928,Z928⟩,⟨Z1779,(R Z5682 u100 100),Z1779,Z1779⟩,⟨(R u57 Z2939 57),Z6899,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4167 u20 20) u84 84),Z7810,(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5210 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z2031 38),(R Z6063 u28 28),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u62 Z3188 62),Z7019,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4483 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,(R Z5351 u90 90),Z1390,Z1390⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3451,Z7243,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),Z4960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1601,(R Z5512 u107 107),Z1601,Z1601⟩,⟨Z2590,Z6764,Z2590,Z2590⟩,⟨Z3645,(R Z7483 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7537,(R u1 Z15 1)⟩,⟨Z772,(R Z5000 u100 100),Z772,Z772⟩,⟨(R Z1654 u128 128),(R Z5557 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2649,(R Z6840 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z247,Z3885,(R (R Z7740 u28 28) u119 119),Z247⟩,⟨(R u117 Z1056 117),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1837,Z5788,Z1837,Z1837⟩,⟨(R (R u121 Z2964 121) u125 125),Z6938,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4263 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),(R Z5248 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z3320,Z7063,Z3320,Z3320⟩⟩,⟨⟨Z609,(R Z4618 u107 107),Z609,Z609⟩,⟨Z1487,(R Z5395 u90 90),Z1487,Z1487⟩,⟨Z2412,Z6602,Z2412,Z2412⟩,⟨Z3519,Z7300,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z5042,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5608 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2693 120),(R Z6862 u119 119),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4087 u107 107),(R (R Z7759 u28 28) u44 44),(R u7 Z308 7)⟩,⟨(R Z1098 u30 30),(R (R Z5152 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1931 38),Z5958,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3032 57),(R Z6970 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,(R Z4334 u107 107),Z460,Z460⟩,⟨(R (R Z1310 u28 28) u30 30),Z5287,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2185,(R Z6310 u28 28),Z2185,Z2185⟩,⟨Z3357,(R Z7129 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z653,(R (R Z4911 u20 20) u84 84),Z653,Z653⟩,⟨Z1555,Z5437,Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R Z6659 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7401 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,Z7625,(R u65 Z66 65)⟩,⟨Z882,(R (R (R Z5073 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨Z1758,(R (R Z5663 u100 100) u107 107),Z1758,Z1758⟩,⟨(R (R Z2847 u53 53) u56 56),Z6887,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4141 u20 20) u84 84) u100 100),Z7779,(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),(R (R Z5186 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),(R Z6026 u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,Z7001,Z3106,Z3106⟩⟩,⟨⟨(R Z518 u12 12),Z4419,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1373,(R Z5332 u90 90),Z1373,Z1373⟩,⟨Z2310,Z6375,Z2310,Z2310⟩,⟨Z3418,(R Z7167 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z695,(R Z4939 u90 90),Z695,Z695⟩,⟨Z1585,(R Z5479 u107 107),Z1585,Z1585⟩,⟨Z2566,(R Z6727 u44 44),Z2566,Z2566⟩,⟨Z3611,Z7461,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3862,(R Z7695 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5094 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R Z5696 u100 100),Z1791,Z1791⟩,⟨(R u57 Z2943 57),(R Z6913 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4171 u20 20) u84 84),(R (R Z7814 u44 44) u119 119),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5221,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2048 48),(R Z6086 u44 44),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z3209 126),Z7025,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4505 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),(R (R Z5357 u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2344 u125 125),(R Z6446 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,(R Z7252 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z4967 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1605,Z5519,Z1605,Z1605⟩,⟨(R Z2608 u118 118),Z6785,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3653,(R Z7502 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7557 u44 44),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),Z5015,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1658 u128 128),Z5565,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2661 u119 119),(R (R Z6844 u28 28) u44 44),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z268,(R Z3939 u107 107),(R (R Z7744 u28 28) u44 44),Z268⟩,⟨Z1070,(R (R Z5125 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1871,(R Z5806 u107 107),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6945 u119 119),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4279 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5253 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),Z6202,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3324,(R Z7072 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z625,Z4647,Z625,Z625⟩,⟨(R Z1497 u125 125),(R Z5407 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6611,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3525,(R Z7322 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R (R Z7596 u28 28) u119 119),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5616,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6867,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z317 7),Z4114,(R (R Z7763 u28 28) u44 44),(R u7 Z317 7)⟩,⟨Z1103,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1103,Z1103⟩,⟨(R u38 Z1940 38),Z5974,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z3046 121),Z6979,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4350,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨Z2202,Z6326,Z2202,Z2202⟩,⟨Z3375,(R Z7134 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4916 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1562,(R (R Z5445 u100 100) u107 107),Z1562,Z1562⟩,⟨(R u57 Z2522 57),(R Z6686 u119 119),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7418,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R Z7633 u28 28),(R u65 Z70 65)⟩,⟨Z897,(R (R (R Z5078 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨(R Z1762 u100 100),(R Z5670 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2851 u53 53),(R Z6891 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z334,(R (R Z4151 u20 20) u84 84),(R Z7792 u44 44),Z334⟩,⟨(R u7 Z1137 7),(R Z5198 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6034,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u128 128),Z7006,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z531,Z4439,Z531,Z531⟩,⟨Z1378,(R Z5339 u90 90),Z1378,Z1378⟩,⟨(R Z2320 u46 46),(R Z6386 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3427,Z7200,Z3427,Z3427⟩⟩,⟨⟨Z701,(R Z4946 u90 90),Z701,Z701⟩,⟨Z1590,Z5487,Z1590,Z1590⟩,⟨Z2576,Z6740,Z2576,Z2576⟩,⟨Z3615,(R Z7467 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3868,Z7707,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z964 u84 84),(R (R Z5101 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5707 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4183 u20 20) u84 84),(R Z7826 u119 119),(R u71 Z366 71)⟩,⟨Z1196,(R Z5226 u107 107),Z1196,Z1196⟩,⟨(R u57 Z2089 57),(R Z6098 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),Z7029,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4511 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5373 u90 90) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),(R Z6538 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,Z7265,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),Z4974,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5524 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6791,Z2619,Z2619⟩,⟨Z3661,Z7517,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z7563 u44 44) u119 119),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R Z5023 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1668 1),Z5586,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2665 u119 119),Z6849,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z295 u102 102),Z4055,(R Z7748 u28 28),(R Z295 u102 102)⟩,⟨Z1080,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1080,Z1080⟩,⟨(R u117 Z1909 117),Z5823,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4307 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),Z5271,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2167,(R Z6255 u28 28),Z2167,Z2167⟩,⟨Z3333,(R Z7078 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z635,Z4706,Z635,Z635⟩,⟨(R u126 Z1535 126),Z5421,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6622,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3534,(R Z7342 u119 119),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,Z7603,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1713 38),(R Z5624 u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6876,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7767 u28 28) u119 119),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5166 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5991 u28 28),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z3059 121),(R Z6992 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4375 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1362 u28 28),(R (R Z5318 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2212 u44 44),Z6342,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩,⟨⟨Z680,Z4927,Z680,Z680⟩,⟨Z1574,(R Z5452 u100 100),Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z6702,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7440 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7649 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1767,(R (R Z5675 u100 100) u107 107),Z1767,Z1767⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),Z6895,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7800,(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5203 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7013,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4463,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1385,(R Z5344 u90 90),Z1385,Z1385⟩,⟨Z2326,(R Z6398 u119 119),Z2326,Z2326⟩,⟨Z3443,(R Z7211 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z705,Z4952,Z705,Z705⟩,⟨Z1595,Z5502,Z1595,Z1595⟩,⟨Z2584,Z6756,Z2584,Z2584⟩,⟨Z3620,Z7472,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R Z7723 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R (R Z5106 u20 20) u84 84) u107 107),Z969,Z969⟩,⟨Z1821,(R Z5759 u107 107),Z1821,Z1821⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4199,Z7830,(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5233,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2099 57),(R Z6131 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7035 u119 119),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4567,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1470 u30 30),(R Z5381 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2402 48),(R Z6550 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R Z7274 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z745 71),Z4985,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R Z5531 u100 100),Z1634,Z1634⟩,⟨Z2626,Z6810,Z2626,Z2626⟩,⟨Z3674,(R Z7525 u28 28),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38183 ok38183)
