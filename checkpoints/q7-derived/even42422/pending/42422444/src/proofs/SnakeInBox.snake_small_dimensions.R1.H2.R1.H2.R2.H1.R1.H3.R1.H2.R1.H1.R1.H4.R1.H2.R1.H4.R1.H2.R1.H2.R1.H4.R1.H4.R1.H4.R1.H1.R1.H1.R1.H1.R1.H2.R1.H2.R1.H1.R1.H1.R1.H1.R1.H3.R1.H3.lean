import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 792724797103849504) (lf 57349)) (node (lf 55528894275589) (lf 14227767336) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 900825483422728244) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 1103496271069052996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 3318163) (lf 7674728331454972461094) (lf 614411)) (node (lf 103915728511147) (lf 119860995244116) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301381) (lf 1035927978309894198) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 828759097586614280) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 1138740) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 864776897073512476) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 7674584201973245181964) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305586188) (lf 105557411708935) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935485086) (lf 1035937872303685672) (lf 105565935485086) (lf 105565935485086)) (node (lf 990912328639266970) (lf 81372115107860) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 7674638249566820237332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3408193) (lf 118759604551712) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 12214255668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1035944469373550644) (lf 14564335817) (lf 14564335817)) (node (lf 7047274597) (lf 5682227753418909384712) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552966797) (lf 3457383) (lf 7674728336952530599984) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 16643981412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 1008918473160097850) (lf 6375989323) (lf 6375989323)) (node (lf 7047094321) (lf 8560172030501967134728) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801122309) (lf 16643981323) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091751) (lf 981870489130188828) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1117004865827799116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854497302812360920) (lf 7453340366678639755276) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228128799) (lf 105562445217856) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 123153758814248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825364451407) (lf 765696606900404250) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 8781587009179482718228) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 828753601907441700) (lf 4630683653)) (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 954863182198292534) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 7674512142180183867400) (lf 8121032745) (lf 8121032745))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 972891881070067792) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 7822194192156302082076) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 126450683117626) (lf 5436448841) (lf 5436448841)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091))) (node (node (lf 1252030385236402182) (lf 3489988619) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12886417590) (lf 1116987273641295912) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769429) (lf 1117012562812010586) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 7969687075554907602964) (lf 1941725) (lf 1941725))) (node (node (lf 53328528793629) (lf 119853479051275) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 954857684640153644) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1103489671851704356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 1044919782924877850) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3490133) (lf 7969930278730879074340) (lf 1122313)) (node (lf 11611234467) (lf 12885721152) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 7822338321638029361206) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723248842) (lf 972852292208558088) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5435957261) (lf 3383707) (lf 8560289157077627813956) (lf 5435957261)) (node (lf 4362477609) (lf 7822239228152575868956) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322158224) (lf 981890278594658368) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 7453178237092054122508) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 1008900880973791243) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 116553870164008) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 134702523547656) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7231862348601457147924) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 94566456524844) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1103478677137915946) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7674728324857902694426) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548869) (lf 3424567) (lf 936839987327189024) (lf 548869)) (node (lf 11544076450) (lf 15435874344) (lf 11544076450) (lf 11544076450)) (node (lf 48933166948361) (lf 105559827677236) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608643239) (lf 1103512763743715396) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1663115) (lf 3490145) (lf 8560226090190170095654) (lf 1663115)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 954868679756480570) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538181550126) (lf 882806691161735176) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 12885426183) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 7822320292945868685340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308436063486623812) (lf 1008916274405441608) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 828755799320117260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230797) (lf 119852807700491) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 112156897542184) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 134702523645972) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 909828289731313684) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3522881) (lf 936853181466918944) (lf 1597587)) (node (lf 100617059360931) (lf 13690830900) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270217) (lf 119855223881780) (lf 14564270217) (lf 14564270217)) (node (lf 8121032807) (lf 7231754255613330292744) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980775231620) (lf 3342703) (lf 936853188446388286) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 16644030584) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 1008922871206674490) (lf 1712335) (lf 1712335)) (node (lf 1657385142991847472) (lf 8191291192222633558024) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108525670547) (lf 85764591550475) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 1008892086894460956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 981901275455766612) (lf 1827033) (lf 1827033)) (node (lf 1040507) (lf 7969903243938975268876) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 954873077803057159) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096901296) (lf 1117019159478976552) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12913288357382577569822) (lf 12348989472) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 972859988789952534) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 828759099465662500) (lf 11074084997)) (node (lf 57727112224777) (lf 13422362682) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500821782538) (lf 1116992771199549494) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136355080093896) (lf 6051225685288554807304) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 3506553) (lf 999917876880851032) (lf 1695889)) (node (lf 16040452267) (lf 85765799706652) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 136347898544186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 7674512144379207122956) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 105557411561483) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 116553870114856) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248486494280) (lf 1035951068054077536) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 69826438225983) (lf 792714901499150356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53330676293661) (lf 1117015860944044043) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 94566456180780) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401054597152) (lf 1103512761596231716) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309861) (lf 7969732114849716273178) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3227993) (lf 828759099599880230) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 112163608428616) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 8043735279319965663286) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857051963562) (lf 828752500516749320) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 9150404801462079504412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 1008911876358930496) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 738667307118886924) (lf 2040053) (lf 2040053))) (node (node (lf 8043492070650799079562) (lf 3892740107) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 900825483422728232) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765696389844703002650) (lf 1103512759717183496) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3449251) (lf 6272640663966070390804) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 1008906378532012084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007331) (lf 1103489672657010736) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8560226083593100328986) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 936845484885409824) (lf 286739)) (node (lf 11544076420) (lf 105564659515436) (lf 11544076420) (lf 11544076420)) (node (lf 57729796874249) (lf 109959619084340) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1103509466014089296) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 972878685991010346) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1035933474257109050) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 999900281473581064) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161207443) (lf 14228217940) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8486421093999130017820) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 9150620998433449492552) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956300009) (lf 7674638245168773726220) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 990878240020267148) (lf 136348770959418) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926222913568) (lf 1008922871206674472) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832804045) (lf 936830094205911060) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 1071957876316946452) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3227973) (lf 972885277557686304) (lf 872488965)) (node (lf 126455515504802) (lf 819252) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912455598217) (lf 123153758814260) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273269289) (lf 5682263782215928414216) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 90119) (lf 3457393) (lf 1071961177267748926) (lf 90119)) (node (lf 3154468903) (lf 864776894657396764) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 116556688949306) (lf 14966972619) (lf 14966972619)) (node (lf 958515) (lf 8560289124092278980616) (lf 958515) (lf 958515))) (node (node (lf 116558702747794) (lf 85765799510027) (lf 116558702747794) (lf 116558702747794)) (node (lf 135801968320663) (lf 1035913684658733084) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1008922873220038740) (lf 1827027) (lf 1827027)) (node (lf 208915397509228) (lf 6051207677487115059220) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671579287) (lf 981896874993221643) (lf 10671579287) (lf 10671579287)) (node (lf 1614019) (lf 981879282806980652) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 134704670638112) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 855785095276511268) (lf 13221601413)) (node (lf 10920940892388331913224) (lf 15033172026) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410282221763) (lf 8265006136212335362102) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 8559982879317617229832) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 3375485) (lf 8191291221909447508030) (lf 1433759)) (node (lf 1450033) (lf 981870486713958428) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 918839883811356736) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 50029725442067) (lf 9328951336) (lf 50029725442067) (lf 50029725442067)) (node (lf 11585104751532957909034) (lf 136347495333928) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885013) (lf 136347898544228) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544365527102) (lf 972858889278324756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87046201075363972919820304) (lf 8456536075) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 864785694911365164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 134702523793446) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 7674611231267590848538) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109960827576452) (lf 3391835) (lf 855785095410728998) (lf 109960827576452)) (node (lf 59926403964965) (lf 136352864600136) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386380) (lf 954863185017077814) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892973) (lf 8781388844198808289288) (lf 892973) (lf 892973))) (node (node (lf 11879456909) (lf 10469212171) (lf 11879456909) (lf 11879456909)) (node (lf 105564995944592) (lf 85768618328092) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698586323) (lf 1035933474257403968) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 855760899175350284) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 116553870114827) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1008911876090232872) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350171) (lf 1103472078054785036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 7231871355800711905300) (lf 3178761) (lf 3178761))) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 1695945) (lf 105557411708980) (lf 1695945) (lf 1695945)) (node (lf 57731139018789) (lf 1103512762401538096) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 101166075904032) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 104465953177632) (lf 1138821)) (node (lf 56628003282983) (lf 11543543852) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 112156897542196) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 1103512765085892696) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 3539301) (lf 999900284157935664) (lf 112711552868493)) (node (lf 130303739076749) (lf 126458870415456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 981894675969933370) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 7453367386077380771848) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 819207) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 9150539909450900865052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 1008918473428697164) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185305) (lf 936849886958714892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990895282651824268) (lf 954868679756480523) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197744825) (lf 119853479051304) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 1103509461987557396) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7674755343157132083220) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1071971067906097184) (lf 1409392645)) (node (lf 26940786663461) (lf 12214288438) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 1117019159478976564) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500738633) (lf 6272559592575707807752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385031) (lf 3391859) (lf 999906881764573252) (lf 385031)) (node (lf 7449468967) (lf 85768618180636) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 123152013983802) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 981870486713761803) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 954857684640038952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 1035944470984310868) (lf 2023575) (lf 2023575)) (node (lf 2105533) (lf 6125012668180596998164) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 1008922871206674443) (lf 14966579351) (lf 14966579351)) (node (lf 1663171) (lf 94566456131628) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1103473179177041956) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 765696601867157530) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 1044936279626416164) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 1032250) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 864791192469504054) (lf 14698504387) (lf 14698504387)) (node (lf 16040878283) (lf 101164196823048) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187857) (lf 3473789) (lf 7969930296323065118788) (lf 1187857)) (node (lf 35737416605737) (lf 85770363109404) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322191048) (lf 954868680830386240) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 6125012663782550487052) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 94561490010123) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 1008906378532012072) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930389) (lf 666607519896076296) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303889002688) (lf 6272631656766815633428) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2885984291) (lf 94568469331996) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 954857685714108460) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 1103496269055787046) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522857) (lf 936849887898239002) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3539291) (lf 972878685722574886) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 13691027532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323595) (lf 8486511180285328752694) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941709) (lf 7674593206973476683784) (lf 1941709) (lf 1941709))) (node (node (lf 14027202705) (lf 1138728) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 7527136358968959959068) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 1116998269160849472) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 972854491231813644) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 9328951348) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 918844280247222312) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 909804098797781004) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 7674611227969055965204) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 475176) (lf 29140078370853) (lf 29140078370853)) (node (lf 1892547) (lf 123151745237044) (lf 1892547) (lf 1892547)) (node (lf 107598678058756990325784612) (lf 118759604838488) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375413) (lf 936838887815544864) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 101166210138144) (lf 90117)) (node (lf 88253503491431971867082756) (lf 14630469672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 918839882200645684) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208400242012188368994) (lf 1103500669115629636) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1155211) (lf 3342687) (lf 7969876236634862157862) (lf 1155211)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1116992771602710582) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 7674638242969750470664) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 12214951990) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 8486367050803601473564) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 918844283602698312) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 105557411708939) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 1117002666804314152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305051) (lf 1103472078591655956) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 7969786154746709934100) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3440961) (lf 122058139484192) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 475188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 1117009263874179124) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 630578716770140168) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6346382602072256233604) (lf 3162479) (lf 8560226095687728234544) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1032292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 112156897542202) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260479568) (lf 7674755336560062316552) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10182836931262867980292) (lf 1032203) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091735) (lf 1008892085149630492) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 112158642569292) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812360888) (lf 7453367388276404027404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375612447) (lf 105561572507659) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231151800) (lf 126450683117608) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69825364451359) (lf 909811794976522266) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 8560262109091584475156) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 7674593222366639472676) (lf 4630814725)) (node (lf 57727112241161) (lf 12214632502) (lf 57727112241161) (lf 57727112241161)) (node (lf 50032947060803) (lf 1008906378532044854) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047028777) (lf 8781316786604770230280) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187979) (lf 3424633) (lf 999913478834339920) (lf 1187979)) (node (lf 16040468655) (lf 774704904525938716) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 136347495727162) (lf 6510223437) (lf 6510223437)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 9328558120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 94566456066088) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 1035951066443448416) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 738671705165398036) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293663) (lf 1117012562409111563) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734143692867) (lf 981879282807029804) (lf 46734143692867) (lf 46734143692867)) (node (lf 1585320401457315920) (lf 1103496268921569316) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277089) (lf 7231862351899992031258) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 8560226089090658467876) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 126456722931776) (lf 11745452195) (lf 11745452195)) (node (lf 59928551710789) (lf 8265060179407863906358) (lf 59928551710789) (lf 59928551710789)) (node (lf 130857723248810) (lf 1071931485487104008) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 2214731785) (lf 3408255) (lf 8560226109981379395658) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 8043600157037493141532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229187940496) (lf 8486484164185122619456) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958565) (lf 7969687071156861091852) (lf 958565) (lf 958565))) (node (node (lf 120407060603027) (lf 94564711235595) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 123151745237032) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 1103489669972656136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 7674584206371291693076) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 100059450884148) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806339) (lf 1103509463463952426) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 8560172040397571784730) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 972868784883023904) (lf 155655)) (node (lf 94569074278532) (lf 16643981352) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 1035933474257109044) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1103509465611436106) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3514795) (lf 8560262118987189125158) (lf 1155085)) (node (lf 103915460059277) (lf 14228111444) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 981890277923356730) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 909828288926007304) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 12885426187) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 900805694092541980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623764) (lf 9150593976835685220424) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583272) (lf 7453250294686092181516) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914386137229) (lf 6711361547) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 1117004865827602472) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 101165002874900) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3547567) (lf 972881979022753824) (lf 1597603)) (node (lf 127005875298467) (lf 14227767348) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012041) (lf 123152013983796) (lf 15638012041) (lf 15638012041)) (node (lf 7047274569) (lf 7453115184498247565320) (lf 7047274569) (lf 7047274569))) (node (node (lf 139275) (lf 3375473) (lf 972881985465417790) (lf 139275)) (node (lf 3288719399) (lf 774704900767809564) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 116554944118842) (lf 14966989007) (lf 14966989007)) (node (lf 1657384043480219696) (lf 8560226073697495678984) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117108525670533) (lf 774704900767711243) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 1116978477548732444) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967054487) (lf 1008922871475208276) (lf 14967054487) (lf 14967054487)) (node (lf 1007707) (lf 8191264172823892541452) (lf 1007707) (lf 1007707))) (node (node (lf 4228112407) (lf 1008916274136809479) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 136347898544168) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 104461456883744) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 1044917583901622294) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 7674638258362913259556) (lf 13221568645)) (node (lf 57727649128457) (lf 13690830906) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175256455500754599946) (lf 100064014319670) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16644907238) (lf 7231817306008113594376) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302667) (lf 3539321) (lf 1044953873154637912) (lf 1302667)) (node (lf 12819226791) (lf 900805692213329948) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 900825485301841984) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007267) (lf 7969660049559096819724) (lf 2007267) (lf 2007267))) (node (node (lf 100066162565266) (lf 112155286634507) (lf 100066162565266) (lf 100066162565266)) (node (lf 16644571321) (lf 123151745187880) (lf 16644571321) (lf 16644571321)) (node (lf 1549304248956297288) (lf 1117015861346893920) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 14093884496544902529118) (lf 101165002129428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293649) (lf 123153758814219) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 8265006130714777223212) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 1103475378334548006) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300038) (lf 3277145) (lf 7674638259462424887334) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 7231862342004387381256) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 819740902544556060) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933395) (lf 8486511185782886891584) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 747674506507845644) (lf 2007253) (lf 2007253))) (node (node (lf 981871590655615114) (lf 105557411659787) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705583) (lf 918839882200645672) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765696389844702937114) (lf 666609718516678668) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 6494001592850987663380) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 123155772080156) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 100062269456436) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859779) (lf 1103496269726875696) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 8781587012478017601562) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 972874282441244704) (lf 548883)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 954875276826345524) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911075) (lf 1103512764549021776) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017453136398098442) (lf 3424613) (lf 855785096081817648) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 136354072559706) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1116998268757737530) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976881) (lf 1044936277747367944) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013756563) (lf 14630469643) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161687) (lf 8043735265026314502172) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510599237829) (lf 1117002667207360584) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956299993) (lf 855785093665898508) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 990895282651873428) (lf 8456192011) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691421881) (lf 116554944118824) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832803997) (lf 1103496267847827476) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 7969849205141493235732) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 972888576092618784) (lf 1409359877)) (node (lf 126456052375714) (lf 15435874356) (lf 126456052375714) (lf 126456052375714)) (node (lf 119310502109321) (lf 126450683117620) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032805) (lf 666607513789169672) (lf 8121032805) (lf 8121032805))) (node (node (lf 253963) (lf 3482023) (lf 909834889216999492) (lf 253963)) (node (lf 4228243499) (lf 900805692213231644) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1008926169741606970) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 5534689831825006821388) (lf 1007735) (lf 1007735))) (node (node (lf 116558232961156) (lf 864776894657298443) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 1116978477951549468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 1035944469373681748) (lf 1728663) (lf 1728663)) (node (lf 2105589) (lf 828744804740546580) (lf 2105589) (lf 2105589))) (node (node (lf 12819095707) (lf 1008918473160097803) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1008900880973856812) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 134705073340448) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 855785094336987158) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 882806693040783396) (lf 11074183301)) (node (lf 1400875) (lf 819258) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 864791190724673590) (lf 13758980291) (lf 13758980291)) (node (lf 16644907208) (lf 738665108095631368) (lf 16644907208) (lf 16644907208))) (node (node (lf 1695903) (lf 3391869) (lf 8191327250706466537534) (lf 1695903)) (node (lf 35737416622125) (lf 85768618278940) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724066449) (lf 8486421113790339317824) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 7453160222693544607756) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 126453166161960) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 8456142888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 1117019159881777254) (lf 15101272265) (lf 15101272265)) (node (lf 17249018081) (lf 1044916484389994516) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756967207516225552) (lf 9329164388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681115941660810297348) (lf 8265042159511796252716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 101166210834470) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 7969759136447480545306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13422895236) (lf 3440987) (lf 882806693175001126) (lf 13422895236)) (node (lf 26941055082509) (lf 13422805064) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 9150566945342316298294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 6494001586253917896712) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 10470121500) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1116978477548388380) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1116998268758032448) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 882782497342226444) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 119852807651339) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 105559827677224) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 121510733373595) (lf 1103473177566429196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 7674593213570546450452) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 10470015004) (lf 1351717) (lf 1351717)) (node (lf 15503843529) (lf 109955995090996) (lf 15503843529) (lf 15503843529)) (node (lf 59930162274341) (lf 104465953628222) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211569) (lf 855774093314916384) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 107764488110112) (lf 1204357)) (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 112158642372660) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1103509466953613406) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3359079) (lf 1044936280431722544) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 136354475212896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1008916274136809530) (lf 5436465227) (lf 5436465227)) (node (lf 7315726417) (lf 7674728314962298044424) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004465171) (lf 819211) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091763) (lf 954848891365916700) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 8486511192379956658252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303956185273) (lf 972878683977744396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 981890277923356683) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 119855223881768) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825498701915) (lf 1103512760522489876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 7969903248337021779988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 1071975465952673824) (lf 2483134469)) (node (lf 22542605918217) (lf 105565330604086) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 126452293746740) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738601) (lf 6493920521460625080328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385055) (lf 3424627) (lf 1044942878038360132) (lf 385055)) (node (lf 7449600047) (lf 1116978477548240924) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1035951066443415610) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 6124985642184786214924) (lf 1007715) (lf 1007715))) (node (node (lf 10256632915856606773254) (lf 1008892084880637959) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 1008900880973791272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060246) (lf 1117009264277127252) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2007277) (lf 6272586620770541846548) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 116554944118795) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 53332690018385) (lf 1103478676735262756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 101165404782618) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3391829) (lf 7674701308757696561188) (lf 73735)) (node (lf 10994520702001000833034) (lf 116561118134336) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8043708269824413548682) (lf 8265042165009354391606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878251) (lf 855758700152094728) (lf 16040878251) (lf 16040878251))) (node (node (lf 1140957193) (lf 3506557) (lf 8191291225207982391364) (lf 1140957193)) (node (lf 3288703017) (lf 819740897981153308) (lf 3288703017) (lf 3288703017)) (node (lf 8265082710607389065360) (lf 8486457142587358347328) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 94561892663307) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 100064014286888) (lf 12953559197) (lf 12953559197)) (node (lf 136903762026697) (lf 1103472077786349576) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075))) (node (node (lf 6644080675) (lf 10469408796) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289283) (lf 8486457131592242069548) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564909264) (lf 936839990213214246) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 1044936278955327514) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106507) (lf 3162463) (lf 999900283486847014) (lf 106507)) (node (lf 11068532859376786292748) (lf 126457528238156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 1008906380545622070) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 7969741112153366380552) (lf 1941677) (lf 1941677))) (node (node (lf 936845489248239752) (lf 11543085067) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187603) (lf 7822284264148849655836) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 7822338331533634011208) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 828752500785184780) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635348) (lf 136347495333899) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144030826654) (lf 954873077803057192) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867210) (lf 1103496267310956556) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 7969759133148945661972) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 12885426216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1892559) (lf 6711361588) (lf 1892559) (lf 1892559)) (node (lf 107598678076771388835266596) (lf 134705745166440) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 972867685371379744) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 882796790993436704) (lf 155653)) (node (lf 88255274378863047984037892) (lf 15033172008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 954868679756480564) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798886) (lf 972885279906660420) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3408225) (lf 7969930279830390702118) (lf 1269899)) (node (lf 130304007577771) (lf 14227898452) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 900825483422728250) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 8560081958509419560968) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 475147) (lf 10134659219) (lf 10134659219)) (node (lf 100067571941522) (lf 9150449837458353291292) (lf 100067571941522) (lf 100067571941522)) (node (lf 46734814781461) (lf 954873078876897352) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 828753600296828940) (lf 2023607) (lf 2023607))) (node (node (lf 103914386186389) (lf 112155286781963) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015575691422) (lf 954875276826345512) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853205) (lf 1103478675661520916) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 855785094202769428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3473729) (lf 127555697704992) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 12885426228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399305) (lf 116556688949300) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 6051162634893771505672) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 8560262124484747264048) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1117004865827602490) (lf 7449862223) (lf 7449862223)) (node (lf 1657385143260479536) (lf 8560199052099731406856) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10182981046450943836164) (lf 1138814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 8486511165991677591580) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 1035940072937799756) (lf 1777875) (lf 1777875)) (node (lf 9445854497302812229816) (lf 7674728317161321299980) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2080595991) (lf 918844280247222279) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231151792) (lf 136347495727144) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12913153249393756454942) (lf 972862189759823898) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 7969687076654419230742) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 26940786647049) (lf 12214845494) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 100062269489206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 828744803935240200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 3449251) (lf 1044949475108126800) (lf 1302673)) (node (lf 11745452199) (lf 774704906270769180) (lf 11745452199) (lf 11745452199)) (node (lf 6510223433) (lf 8456536122) (lf 6510223433) (lf 6510223433)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 100615985488019) (lf 100059182333963) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 3892740136) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 1117015860944076896) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 747678904554356756) (lf 1810621) (lf 1810621))) (node (node (lf 35736342732817) (lf 119855223881739) (lf 35736342732817) (lf 35736342732817)) (node (lf 55530505150531) (lf 1008900880973905964) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457315872) (lf 1103500666968145956) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326241) (lf 7453223280784909303834) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 8781695104366632828964) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 136352327729216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 918834386253217846) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723052202) (lf 6125057697579801018376) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288473609) (lf 3441023) (lf 8560262142076933308496) (lf 3288473609)) (node (lf 106114751783085) (lf 8264961085922410414108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 9150566950839874437184) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 8191048000041778364428) (lf 958549) (lf 958549))) (node (node (lf 120407194820755) (lf 94567328940076) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 6711361576) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 1103496267042521096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965122) (lf 864791188308672564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1892579) (lf 134702523875376) (lf 1892579) (lf 1892579)) (node (lf 3326251) (lf 7674755346455666966554) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 999890383049900064) (lf 155659)) (node (lf 11074289796) (lf 1032232) (lf 11074289796) (lf 11074289796)) (node (lf 57730333810761) (lf 1116998268757737524) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777063) (lf 1103500669920936016) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 828759099868315690) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 123159932829786) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 1008911876090232890) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 936849886690279432) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 12886040640) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 9150485866255372320796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308434414017740820) (lf 1117002666804543560) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583256) (lf 828759097855049740) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506572181645) (lf 9328951354) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028256) (lf 112158642372648) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305037) (lf 1103489670777962516) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 999900282278887444) (lf 3244303) (lf 3244303)))) (node (node (node (lf 873787397950750852) (lf 3178821) (lf 999903577189629984) (lf 873787397950750852)) (node (lf 127005875364007) (lf 14630469684) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 1035951066443415604) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274537) (lf 7674476113383164837896) (lf 7047274537) (lf 7047274537))) (node (node (lf 385041) (lf 3408241) (lf 999903583229689918) (lf 385041)) (node (lf 4228259887) (lf 85765396955164) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1035944469373550650) (lf 16040730831) (lf 16040730831)) (node (lf 974965) (lf 8781587002582412951560) (lf 974965) (lf 974965))) (node (node (lf 85771907383428) (lf 819740897712504839) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 85770363502620) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 8486511196778003169364) (lf 2023641) (lf 2023641)) (node (lf 1007675) (lf 8781559983183671934988) (lf 1007675) (lf 1007675))) (node (node (lf 6375596055) (lf 1008916274136809483) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 864785690750517292) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 111058526748704) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 7674584207470803320854) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 7969786163542802956324) (lf 10000375941)) (node (lf 10920940892388331929636) (lf 14227767354) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120410416455883) (lf 7527136373262611120182) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638249672) (lf 7674539163777948139528) (lf 15638249672) (lf 15638249672))) (node (node (lf 1433739) (lf 3187075) (lf 1071975470918910040) (lf 1433739)) (node (lf 16040452263) (lf 918820090991247388) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 9150485886046581620800) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 119852807553035) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 6711312424) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 1117019159478976612) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529086) (lf 855765297221861396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625612834976808796176) (lf 136347495727115) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 864785693166534700) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490641) (lf 1103478676869480486) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 7231871359099246788634) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9664798852) (lf 3342681) (lf 7969786164642314584102) (lf 9664798852)) (node (lf 59926672416811) (lf 123158724870216) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 954863183272247350) (lf 59928551661581) (lf 59928551661581)) (node (lf 893029) (lf 7674584199774221926408) (lf 893029) (lf 893029))) (node (node (lf 5436219409) (lf 85771235328007) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 954848888547131420) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586627) (lf 9150593972437638709312) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 765688905285763084) (lf 2023543) (lf 2023543))) (node (node (lf 981870491076804746) (lf 109955995041803) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823216672815) (lf 954868679756480552) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765696388194831515674) (lf 1103463281961631756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 10469802012) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 1116992771199516724) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859747) (lf 1103500667773452336) (lf 1859747) (lf 1859747)) (node (lf 3506477) (lf 747687700647411744) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 1044931877552914464) (lf 548899)) (node (lf 56627600613411) (lf 116559775957036) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101532530700077006856) (lf 981896874993221684) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15504007335) (lf 1103503968992739416) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 3457381) (lf 936849889374634032) (lf 95118293082253)) (node (lf 130304007577741) (lf 14630764634) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 105561572507706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 1071957875511640072) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161240211) (lf 15033171975) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8265096193911231774748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237781) (lf 954875277900152908) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956299961) (lf 882806691430170636) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990895282651873420) (lf 9329164346) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691421873) (lf 1117009263874179112) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832738461) (lf 936830094608564244) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 972891874627551264) (lf 2483101701)) (node (lf 126456052433063) (lf 16643981364) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595131529) (lf 136347495727156) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 6051198663690790535176) (lf 7047258185) (lf 7047258185))) (node (node (lf 385035) (lf 3539313) (lf 936856486981271620) (lf 385035)) (node (lf 7449468971) (lf 954848888546983964) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 1117012562409111610) (lf 1827023) (lf 1827023)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 918820090991050763) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 864785690750451752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 1117009263874310228) (lf 2023647) (lf 2023647)) (node (lf 2105581) (lf 7969669061156398088212) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 112156897542155) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 94564711301164) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 134705744511008) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 738675003700281370) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3260753) (lf 936849888569327652) (lf 13221666949)) (node (lf 25841543503907) (lf 15435874362) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698520779) (lf 8486367065097252634678) (lf 14698520779) (lf 14698520779)) (node (lf 16040960227) (lf 747672307484590088) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695919) (lf 3416479) (lf 7674755369545411149892) (lf 1695919)) (node (lf 35737416622121) (lf 1035913683047710748) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556881) (lf 8043735284817523802176) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 136348770959400) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957843482) (lf 100059450884136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950553) (lf 16443179131) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 1071938082556870676) (lf 17249018049) (lf 17249018049))) (node (node (lf 1335331) (lf 136347898544139) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 8265060173910305767468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013431976714764496) (lf 1103489671985922086) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408169) (lf 7674638252865355120666) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13422952585) (lf 3473755) (lf 909828290939273254) (lf 13422952585)) (node (lf 11068262641749675245580) (lf 116561923440716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531337228) (lf 981884782781349942) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 828753600028393480) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456905) (lf 327687) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 85770363158556) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 105561572802624) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 909804095509102604) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 123151745187851) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 1116998268757737512) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338083) (lf 11543085096) (lf 29140078338083) (lf 29140078338083)) (node (lf 1892553) (lf 116553870164020) (lf 1892553) (lf 1892553)) (node (lf 107598678076773038304280644) (lf 104465953677374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 882795691481792544) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 111063023042592) (lf 1335429)) (node (lf 56628540203047) (lf 136350985551916) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 1008922871206674484) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1103512766159634536) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479093893) (lf 3408231) (lf 7674701315354766327856) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 15033417824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 109957874253882) (lf 6376005711) (lf 6376005711)) (node (lf 7315726385) (lf 7969876220142187741192) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801122323) (lf 1138788) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 8265123215508996046876) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 9150593979034708475980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956054201) (lf 999900281742016524) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214846491) (lf 1008911876090232843) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 123152013983784) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701903) (lf 909809595953266710) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326229) (lf 7969930269934786052116) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 1071984262045827104) (lf 4630618117)) (node (lf 57727112241189) (lf 112162400469046) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 136347898544180) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731139051561) (lf 828743704423596040) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647199) (lf 3252619) (lf 1071964475802632260) (lf 647199)) (node (lf 11879702699) (lf 85770363011100) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 1117015860944044090) (lf 6510223439) (lf 6510223439)) (node (lf 1007699) (lf 6272559594774731063308) (lf 1007699) (lf 1007699))) (node (node (lf 1252017190627065862) (lf 1008892084880637963) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653868811560468630) (lf 94564711235624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1008926170010091610) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 828747003763834900) (lf 2007261) (lf 2007261))) (node (node (lf 999903581552459926) (lf 116556688949259) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1859779) (lf 819749696892747820) (lf 1859779) (lf 1859779)) (node (lf 53332690018337) (lf 792723702625468452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 855768595756744730) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3424597) (lf 7674728330355460833316) (lf 188423)) (node (lf 10994520702000933650442) (lf 119859653066816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 909801896485847048) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731789) (lf 3539325) (lf 8560226106682844512324) (lf 2214731789)) (node (lf 35737416605713) (lf 7084369465202851627036) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 9150539929242110165056) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1108019663920054450) (lf 828747003226963980) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 864785690750451723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 105557411708968) (lf 12684992669) (lf 12684992669)) (node (lf 136904298930377) (lf 1103473177297993736) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 828752501322055700) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 100066027552796) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 954857687458938924) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214430691536) (lf 1103509463195516966) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195179) (lf 7674701303260138422298) (lf 3195179) (lf 3195179)))) (node (node (node (lf 221195) (lf 3211615) (lf 1044936279760633894) (lf 221195)) (node (lf 11068532857727317475340) (lf 136353133035596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 1035927976699265078) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 8560036922513145774088) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8043645193033766928412) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8265060189303468556360) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7231862344203410636812) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635340) (lf 8456142859) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935550638) (lf 1008916274136809512) (lf 105565935550638) (lf 105565935550638)) (node (lf 999920078253867162) (lf 1103509461450686476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 55528894308389) (lf 13422362664) (lf 55528894308389) (lf 55528894308389)) (node (lf 126457663258818) (lf 136347495383092) (lf 126457663258818) (lf 126457663258818)) (node (lf 107598678076773038304034852) (lf 127555697860712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 1044925280483049504) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 909818389160312864) (lf 286725)) (node (lf 94569074278532) (lf 819240) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745221) (lf 1008911876090232884) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257891) (lf 1103509465208782916) (lf 15638257891) (lf 15638257891))) (node (node (lf 1400971) (lf 3440993) (lf 8191291208715307974694) (lf 1400971)) (node (lf 103915460059301) (lf 126458065109076) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 918839882200645690) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 855785093397463048) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 1138746) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 864776898818342940) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972254741) (lf 981894678385999944) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 7453232280287582666764) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 116553870163979) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1008918473160097832) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 792714906532446228) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 882806691967041556) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3506497) (lf 909831583300042784) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 13422362676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143177) (lf 1117012562409111604) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498665) (lf 828739306377019400) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046280383705464964) (lf 3309935) (lf 882809992917844030) (lf 7527046280383705464964)) (node (lf 1433647) (lf 15436071014) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 112158642372666) (lf 14027448523) (lf 14027448523)) (node (lf 1657385143260282928) (lf 7969930263337716285448) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10182981059645083369476) (lf 85764591550471) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 9150593952646429409308) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352151) (lf 981901273710936148) (lf 14564352151) (lf 14564352151)) (node (lf 9187586568371679461560) (lf 7674755338759085572108) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228112411) (lf 918844280247222283) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 8456536104) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913288357932668928030) (lf 1103509462390210586) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 101165136347158) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 828755800930730020) (lf 10000343173)) (node (lf 57727649128485) (lf 12885426234) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175202411205714526218) (lf 1035927976698921014) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835915977) (lf 693629111553441800) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 3473785) (lf 1071971072872398928) (lf 1433745)) (node (lf 12819226795) (lf 819740897712701468) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 126452293746746) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395718072385586) (lf 7453151215494289850380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282159251) (lf 3892641803) (lf 12282159251) (lf 12282159251)) (node (lf 16644513974) (lf 105557411659816) (lf 16644513974) (lf 16644513974)) (node (lf 1549291054346960968) (lf 123153758847072) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1153055660864929980) (lf 765693303332274196) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 53328528777233) (lf 123152013983755) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 94564711350316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 1103509463061299236) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 7674584209669826576410) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605864921497911300) (lf 3211609) (lf 828755801064947750) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 12885934144) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9150503894947532996662) (lf 59928551710733) (lf 59928551710733)) (node (lf 129757540335786) (lf 6493992579054663139336) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957257) (lf 3473791) (lf 8560289163674697580624) (lf 5435957257)) (node (lf 106114751766673) (lf 819740900799725596) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 981890280339488832) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 8781343810401557757964) (lf 958517) (lf 958517))) (node (node (lf 711654513434574986) (lf 94566456066059) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956087) (lf 8456192040) (lf 69823350956087) (lf 69823350956087)) (node (lf 12765696389844703002698) (lf 1103509461182251016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 8560027921910960783380) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 981884780365135924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 101166881923120) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 7969903251635556663322) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 101166881308704) (lf 286731)) (node (lf 94569074278532) (lf 11543150636) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 105561572507700) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1103503968455868496) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 7674638261661448142890) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 14630551642) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 105559827677242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 972878683709308936) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 14227767307) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 918820092602056732) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486509076) (lf 109959619313736) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988130267224) (lf 7453277316283856453644) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 846763051944411276) (lf 136347495383051) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047604256) (lf 981901273039798312) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101304989) (lf 909808496441638932) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 1044936278552674324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3195205) (lf 936856480001851424) (lf 1089541)) (node (lf 100067236438178) (lf 15033172020) (lf 100067236438178) (lf 100067236438178)) (node (lf 128107132035269) (lf 1117015860944044084) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 7969624018563054534664) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 3441009) (lf 1044939579503476798) (lf 647185)) (node (lf 7449485359) (lf 85765799608348) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 1117009263874179130) (lf 1695947) (lf 1695947)) (node (lf 958547) (lf 8560262102494514708488) (lf 958547) (lf 958547))) (node (node (lf 954848892909928580) (lf 819740897712504843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 9150620974244193681436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777815) (lf 9150593983432754987092) (lf 1777815) (lf 1777815)) (node (lf 1007725) (lf 8781623033578455236620) (lf 1007725) (lf 1007725))) (node (node (lf 6375858207) (lf 954875276826345483) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 954857684640104492) (lf 6644392003) (lf 6644392003)) (node (lf 15101321423) (lf 134704133701664) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 8560027923010472411158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 8560081973902582349860) (lf 11074117765)) (node (lf 10920940892388331929608) (lf 14630469690) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893214411) (lf 7822284278442500816950) (lf 13893214411) (lf 13893214411)) (node (lf 136355080093896) (lf 7969687068957837836296) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695883) (lf 3219847) (lf 7969930293024530235454) (lf 1695883)) (node (lf 16040583343) (lf 954848888547082268) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 7822338327135587500096) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007219) (lf 8559955859918876213260) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 123151745089547) (lf 50029859676187) (lf 50029859676187)) (node (lf 32439015923739) (lf 126450682724392) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 126452293746788) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 936830091722489876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756950164884652048) (lf 136348770959460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 9150449846254446313516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 101166210785318) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 7969741122048971030554) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109960827576452) (lf 3359067) (lf 8560081975002093977638) (lf 109960827576452)) (node (lf 24741897609229) (lf 13422592072) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386436) (lf 9150539923744552026166) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893005) (lf 8560027915313891016712) (lf 893005) (lf 893005))) (node (node (lf 9731940489) (lf 10469212167) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 1008892084880883740) (lf 105564995960976) (lf 105564995960976)) (node (lf 1745107) (lf 1008911878103760960) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 101164465258508) (lf 8523817079) (lf 8523817079))) (node (node (lf 981871590588432522) (lf 112155286732811) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672799) (lf 981890277923356712) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825607806998102042) (lf 666609718919331852) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 7010510426915794632724) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611965060) (lf 100064014286900) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 59930430972003) (lf 1103509463866605616) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522861) (lf 792723697592205344) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 1071953475719790624) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 123156845821996) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 1008918473160097844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 1103509466550960216) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 3506533) (lf 972878686393663536) (lf 112710479126669)) (node (lf 103915460010125) (lf 15033204832) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 954873077803057210) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 7674701293364533772296) (lf 7449944113) (lf 7449944113))) (node (node (lf 7748434236364146507923) (lf 15033171979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 954848889621086236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 954875279644983372) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 909828289194442764) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414155484147122316) (lf 918839882200645643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 116556688949288) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265136760400524181660) (lf 1103500665894404116) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195157) (lf 7674728321559367811092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 1044949469739221024) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1032244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668971721) (lf 8456536116) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258153) (lf 6124985639985762959368) (lf 7047258153) (lf 7047258153))) (node (node (lf 647179) (lf 3359091) (lf 972885284000301124) (lf 647179)) (node (lf 4228243495) (lf 1008892084880736284) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 119855223881786) (lf 1958095) (lf 1958095)) (node (lf 974931) (lf 666609712812425228) (lf 974931) (lf 974931))) (node (node (lf 116558702747780) (lf 981870486713761799) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651925142) (lf 900814488306286632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 116556689080404) (lf 1826967) (lf 1826967)) (node (lf 2105565) (lf 6051225691885624573972) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 112158642372619) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1035922479140732972) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 127551604064288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 747682203089240090) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 972878685588357156) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 16643981370) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 9150449851752004452406) (lf 14698537163) (lf 14698537163)) (node (lf 15906660555) (lf 792708304429383688) (lf 15906660555) (lf 15906660555))) (node (node (lf 927837191354318986) (lf 3441021) (lf 8560199085085080240196) (lf 927837191354318986)) (node (lf 4362477615) (lf 1116978477548339228) (lf 4362477615) (lf 4362477615)) (node (lf 123709085524113) (lf 8265096213702441074752) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859795) (lf 6051225687487578062860) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 8456044555) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 864791188308672552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 134705744666728) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 6125057704176870785044) (lf 17248821441) (lf 17248821441))) (node (node (lf 2617548835) (lf 10469310492) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 918828888695078956) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942040) (lf 936839989810561062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457321) (lf 7969786158045244817434) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109960827576452) (lf 3490139) (lf 936849888703545382) (lf 109960827576452)) (node (lf 11068532859376786292772) (lf 123158993305676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082885) (lf 1008906378800791606) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7231871349203642138632) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940553) (lf 327691) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 7379562406379015110684) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 1035933475868033088) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 936825693675978764) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 6711312395) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 105561572507688) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 134702523580428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 828755799856988180) (lf 3260681) (lf 3260681))) (node (node (lf 55528894275619) (lf 426024) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695939) (lf 119852807700532) (lf 1695939) (lf 1695939)) (node (lf 107598678076773038304280612) (lf 134703329247300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 909817289648668704) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 114361557975072) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 11543756844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 116554944118836) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3424615) (lf 8560145030894435418160) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 15435874404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 109959619084346) (lf 7449747535) (lf 7449747535)) (node (lf 7315529777) (lf 8191237149027105013768) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 9150566931048665137180) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 1035940071327170636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136904835801273) (lf 1044936278015803404) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846487) (lf 105559827677195) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 1035951066443415592) (lf 141300197695665) (lf 141300197695665)) (node (lf 69825498701855) (lf 1103509462121775126) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 8560226080294565445652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 26940786663433) (lf 116560447045686) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 864791188308705334) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032777) (lf 7010429355525432049672) (lf 8121032777) (lf 8121032777))) (node (node (lf 647215) (lf 3375481) (lf 936859785516154954) (lf 647215)) (node (lf 11879702695) (lf 774704901304713244) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 123153758814266) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667))) (node (node (lf 1252030384766599174) (lf 85770362912779) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 136902151184567) (lf 1035922479140667432) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 119855223963738) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 7010456383720266088468) (lf 2007229) (lf 2007229))) (node (node (lf 35736342749213) (lf 1008926169741606923) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161633475) (lf 819749698637578284) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 134702523777060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 972862187813208090) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3473749) (lf 8560199067492894195748) (lf 319495)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 900819989488533558) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 936823494652723208) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473613) (lf 3359103) (lf 8560262135479863541828) (lf 3288473613)) (node (lf 4362477613) (lf 7527091322972686172188) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 954868682575216704) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007157) (lf 7010456379322219577356) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 918828887084204043) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 109955995090984) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 1103478674856214536) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227907) (lf 7010501419716539875348) (lf 3227907) (lf 3227907))) (node (node (lf 3422904355) (lf 10469457948) (lf 3422904355) (lf 3422904355)) (node (lf 112713432342661) (lf 1008900881242652716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 1103512761730449446) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7969849208440028119066) (lf 3244331) (lf 3244331)))) (node (node (node (lf 352267) (lf 3277151) (lf 1071957877524906022) (lf 352267)) (node (lf 97318390292645) (lf 13691240524) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 100064014663734) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 828755799051681800) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 425991) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 8265006121918684200988) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 918844281857867848) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7453223273088327909388) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279038238836817932) (lf 1008906378532012043) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935550622) (lf 109957874253864) (lf 105565935550622) (lf 105565935550622)) (node (lf 999920078253801626) (lf 1103512759985618956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 7231916391796985692180) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 13690830888) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8456192052) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1103509464806129726) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 1071946878649925664) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p38218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc15591c4a4e7016c01b840b00c949c60cd80c501a21d241b9926f870e0bba8e2c05b23e622043e9821f0022001c8e251f380b61de43d391f28ec31d84112526d80b605028e7c0c1239e074a935c0c501a20bba934d1e90f5d475600b80c123aa1d723f1c8810fc5499e06a84e0906322f4418526583c60a82931c105236949861d2834aa3f747ec060525f809e0a2492ec1e3040d1e2e3c580c0a4b7490c1c851e383c2478a92cc05b01b6023403292578eea1e0212bc34d04ad49561608380a4a701fc12b525183660cf2919c6e12465493e1b1838aa49b238c407c8d5101d492e02d80e3033e073409d9249a3d21f023f0c8a50fc1491e029820ca3b7014c8ed523f81e248fa922c857103a1e1a3c2c7e311021e12902c08301e20a4490252439186208a920c04b00e51d964408764a47f0a44176523d857e08ba91dc70b24731cc446088d511a548de3ff87d791661f5a91ac2bf234d48ce377870aa463009c00d820c90e32354438522f88461372916c6f30e160c54120838aa3070b841c5480da3062032461c8c511851e463c880c090b7235442d522b8dce0bdc184522981ea47b28c3c38b230e2032913c2f7060d48960d98384a447188c883522185fa0da41a948df91c2237c8c747978f2e233c3b9521f895a035a8fcc0ef23f14836373920ca36b06dc8da520d85ee4832343c05f0f1e1f440608687044d487612c80c123aa1f723edc8cd0fb5456e024915aa437109403a5219884a485e02291a0a42b22f43e752138f821dd645e8774a423017409e414380ba050a907c0ed01814836183917906a5482e470880ca413034c1c2477f919e1dfa3a7d19f0e9d481e370919f231d1dbe3b788df0ff9481602780a2a3eb01fc02f81dd23ea0964901c7cd2403233c3ee47618ec21f3a8ffc05f23e947f60ce81750182023c8fdc789119a1df28fcc083008a028a8fbc78d018147d60ee8220a3e7018c002813aa3e3012489451ef919e1fca8f6c04700d947ae04484a701ad1fde3fb80c0a3d322f43d147f78f461d8645e878c828703043c687610f46050a3b3c7670fed1e7e466879ea39701748e551e780ba00d407191e580c646be06091af0ee1478e1658321045d478645287b0a38310641f447cba3821f2a8efc1a5027547761658338a3b7078410651d9919a1f2a3d6c8cf0f59475e06087ad23ab233c3c5475b8eb6474e3de81cea3a303a48e851bba3761e428e8c1cd0182473e8d787bc82d702140b551cd870a0b041d451cb82064726060878d0ec21e8c09e51c781de01b23d2c7a5114a1f428e2c13b00c6470e3cf91c1919a1dc28dfc7bf237b233c3cb51bb843e46e63b387d2a36f011403651b58646052a108c7d301821d9c3c842098412007410851b3886601ca0b7c08502dd46c60ee821e82df04340b747f185c603043f891af919a1e228d6c0c52357031c1c251a98596469e0f0822ea34b078411848b18d4a1dae3b588b0a347007c0158206a22b012c88a51a181de01c28cfc8df0ede23464688730a33b02140b750fb8dde43ea1bfc3fd096a14ea1bec37f01a20df28cdc0d30701221e2a284c50c7e221a405c6eb07ba164428d476d8eda202a8bcd1791019466637585510e49465e0f581ed0db945ae1ad916aa32b1ba42ad86470e41464e04b8496a323054c0bd518f8dde1ff28c6c8c10ff723543fd517d8e62171c8be88d2a3171bfc3748755067e1c928c4d13b0059461e3b7881ea30b1bdc3a751838ede207c1c65181871a0c5c40f880591c220128bfc5c310b645f646a88848ffb1ca43a747698ffa0e343b48822a2f7237c8bcc8e10ff145de184913d8e6244f43fe470d8dc21c3245dc8bb0d8d2176462885ca2eb044c36e420b80a6082a8b9c87711162052437c8e110dd45c63b48809062d45be3db916d918a1ff28b5c595012e0652885c6cb221545a61ad8746a2cf0b1c13251658cf2161c22a848ca2c71ca43a586a311be238445548878e12138e2e188c3118a221a26cc4d90192138a8b0c6f706ce0c528afc5370a62045a8aec0f500d9456e21e8072a2b304240965121877244828abc1050259329665186331949455609680270419454e06280c90b6d454637e8726a29f0d643a3514d8e020ff28a5c8a50f4945261fe91478c0e183c36e5145819e00b28a1c66d22831b8c2fe913f8e62224c89ec8c511ad44ee0f281e70db944e638084af07f944de37e8720a26b12e406b51338b1a124a898c6d10dae14ea897c6fb0e4d21ee466887aa25b0414097512b8b1a125a894c43b00e1449e25584e0a24b03d4038512385861a3a890c089095e116a2e6c5cd0b961d1a88fc4ab09c203142db511d8a761c0488d511381120ecc889511b8952106488cc3b107f944462549110a22f12a421283fca22b03dc218806ea22711dc253845aa2231094270510f8e620e2c46988d5104144362ca835d0e8d442e1ad85950e8d4426398886f11c22342883c6e10e1617dc882c8c111232354448427784ee440e39887eb11662362880c67d0b1a1d1a2b7c72b0b4215bc251874aa1ff186487550fd821604540c944cf899e135c06b50fb8e161d3487cc8bf21ef238446f50f5822a05a2879c6e10de61c32878c4f309ea00b2877c67105be1aaa876c72d05fa0d841a850eb83d20b1411b50e98cde11ba384c6e10e11347626084c51a39) (ReplayFast.packedGroup 6 0x1dc4987c79f25d14c36015820ca61717040e753098952136a14cc299052e1d1a0c6c0f3031a121c052530787321d1a982d20b11a14c0e1d883e6a60300ac1f452ff881e01aa97ec8c502454bee44591d2a5f3141c09252f7859e1a3a934d21124d2056a97ac51707dd4bce03387cb25514bc625b9118a5df0c3c1a052ed8912029a975c67b05394ba60d2810324210a7e414873085370a7c3a1829aa5cf19b445152e5859e0e02971c3b1083a0faa970c84f09914b7e8a59210a5bb19e43a352db870e0dea96cc08d25aa1e0296bc77500d54b563ba8062a5a703cc24280a6a5a3145c965c3b107d54ac6013820ea53b19ec1504785811a1e1412c5291a3d248423efc7df00cd49fe398882907190ed61db83b50db9122e02782990916029a93ac0632386477a92cc2cf07054886031920f8ee21e7c908520d900a1fe28cfd19f0e95481e46b88890b8547f621592c0a3eb212c46b51e78fa2452c09d433ba3d204ea199c3330daa0cea8c2c05b241d455603d92b08423017c108476180be1d823a7c7290e9d1a1e15c8686a2a303748fe5139833e479a89bd1390a751ec615987b086eb017c1ba425780fe095a880c0e72539112e040844a8b5312942d450fb8e52481a874c07b24b1238639490fa91bb1ba489b48db8dd2454246cc05322a923560cf92ca827b067c09e48d3833e49d2467c07b2521233615891f4918b1cb490648bd8e5a488245dc729230922ce029813680cf016c033406380b6018a034c05b00d1019602d806480d7016c035456b8e5615aa2b3c72b0acd17e637185f88bf71b8c2fd415980fa056210fc05f043d024603d809084b301fc12c415b80fa056a0aec07d02b9023603d808c888f0204223422380be088a113c05f044d088602f8220844b017c112413f80ba04fa0a0c05d028104ee02e813a888b0204222444981021122047c07b011d024e03d80929153130c874430b8dce0c2a184c6e706110c36373830c8a1f1b94287450d8dca1432285c6e50a150c1e373830684bb01fc12e470b8dc21c2a3a5c7290e950d4639683508adb1cac2b645698e5615a21abc72d06ad0d56396835486a71cb41a9470f8dc21c3a284c6e50a111d36394874c8ea31ca43a8425b80fe096a2fec6e30bf917d637185f48bef1b8c2fb48a78dd24402452c8c51175227e462889e901323144044893918a224a451c8d511a51d7e45e875e90d322f44344799917a1e62445c8cd24fd20ee46688a29057233441d4829905620a240bc82b102d200e41588028fdf20ac3f747d990561f623ddc82b0f752226445888890ef222c43b486191162182425c88b109520e644588388f73222c3dc48a191662282424c8b31091225645988948d8f2384363489b91c2226a40ec81d1151220e40e888290db20744364857903a215a41ac81d1069220644088a68f9322043e4487f914a21fa435c8a510d51f0e45287c28ebb233c3ae482f919e20ba3e3c8cf0f8d1cc646e873091af236c39848d391a61cc245bc8d90e611d8e46b87308d8f22dc36340178ec6005a3afc75f002d1d763ae8016a553017c95451df820601748ef529b833a4a6a913c6e7244d465637d9194a3331bf48cc5167810e459a897c6e9225d444607b911088b7022422d40a9810602a2053c083014d099604382648e431ba4390451d8dd61472052c0830149028e04180a28a471bac291451f8dd6147a28dc6eb0a35148637585208e471ba439147278dd21c9a392c6e90e4943d604290f482d302140b44167810a059a0b6c08502d944960249124a3e303dc8f852cf859e487a966d13b041d4a6e03e810102e60562907c5c1081e4a6a8f7c5eb00591fae3ff819191661faa0c7c1910e8a063a8d8c67d053944062ab913690870ab4074838905c51ec603f81a7069a1ec40ac47dda3de1f7240dc75706b2440240cc0c70d1d1ec63d8825c8fc316dc3e7c4f70b011ec63f087b0874f220440d4371856e017c0d38371074e46c21bac2b7034e0d348d88375074f1f3c45e881887430e9c39c83a08fa7207442147ab919a1eaa3c4c07b01be09cc01d808c8ecb005c3b287d28eb703a4040920f0b821d6c3c452cb81fe04ea964c2a3258f03c417752c580520fb2961c085036a4a8a3c7c02b07d90306060878f114a21fc2d251b781ea46da8aec04922b94b060248070a57f12dc06b52bd884a01c295dc78f0181483e24d920e80df154c03752b9885601c295bc0f9256b12a406b52a381f24a8a959c01d00d94ac68fd809080ef012c03b51c7808a471a3d1c2c305dd1e6e452879a8f1b016c060805b0f1a22f43d1928502754abe1c481cca55b22d4415882907214aae22e84dca49349240e947618ec20302954c2b1236120f6467883ca54f021c15e80d6a54b016c0608789119a1dc4033800704214a8e25580d6a54303c494fc2bf01ad4a7620284c8a53701ac94cd21303a54a5e06480d505d94a5618891c4a527022425380f901ad4a460188090a51f16e42d3528d81920bba3efc7750fbd4a2e94580c0a37746ec060528b8f1a1dd403347938f2603022d4c7490b514a2613382ec827b016c09e5287818a03441765285861e08ba941c77510a54a063088230a4ff1e24060527d884e14ea108c211044122e646a88b90d8d49ee1b18b54a4f3016c11d803500c50dc61a68370a4ef1dd43fa527581c6)) (q (ReplayFast.packedGroup 6 0x5d40bb8f469ddb3cec04180871d7a05cc77654c5a4725302a61c54d0bb95306320870aa97f163c0ca53c78dc2150446b876310c24f1a481c90306b64d92a5ec1fb12f152de31b85f69e7f139c2854925811202142c294b692072494481491191e6240408f8910924b23cc4838021003204b406680cb070a24941b48f3ea977142c18494b99006218a9b2c083004200640429365031d52de2788580a96b0bbc14d54b3916e1dac35148b1916222da7dcc8b7112a17d279dc083010e021476d8fb902f23ceaa58c0cd01860bbaa49c01900460832353c8b70ed61a9a8b8c72d11453cfe04180851de33bc479f4f4d8de652c2778d4931e9a05dc7784fbda2e2239279fcf3f1f7952564019494a9630c5c38694af8eda232aa56c4e1092552ae17b9176a953022404287cea94f00c40329257119d483637982fd0612483418b54a58de60bf41b09180a9471bf439254a18ed622da9e7d3cf0ec5527e9ff8508a93b1cac451549b8e8a0ea2a4cc6e10e122304a4bc89111461aec2fb549591961c2a79fcf3f02f23b7aa49c17302ea3b0aa48c1771df1523e16281e904615236939948ba38604eaa44c2bf23492dee5c98b8507922deaa43c73303df07bc0f886dca90b50041ae80a4a90703e426f535987624d62a40c0810942222aa3fc24b20f951f615b81af23ed51ee2dd85a6a8f303c414180a6a8ef06cc0b354758dea1d32a39c2bd05d951c625484dca8df0af413f946d83c609921a7c72d069e22e2a35c66d2841237e46f88bea8d3139c2b451058c6617f4882870aa8cf118422f8ec4a8cb0b7c88754638d4a51863b588c6a8bf19a433c845aa8bb152ca2dc86d0ef551663a986fd0aaa0d04392545780621184047545580a604caa29c619046d514692b808ca89f222446b544d81ce126c8e452f980824be2a25c087058e035aa24d121288f19e433154458a0e151a3cbc4090a0e1e5c032544381fe040c75a47978f2e0492a20c113233950fe3ae8772a87b20841c651c980ba4722a1dc0570419056607f8177034a4a443d78158a873015c01647dd85520b8c3ee9252a86f0aa40ec826904b150d606a80c9046200740385409895e50223fbc19f0fee0502a19c1b3058e0deaa18c54d0aa60f9a178c0f1014d0bae17880c705d550be8b68822a85b0da487990f90ff950ae2ca80a1033150a6a138b510c6e30d2a13c6410c662d32a12c2c10709508e1d4933b0bb950862f085f691371814447c89b111d507e44488e8a83b1d543a3541b8b16146a09bc10702cd04c609b801b0261506633688d0a82f0d8c398881706a95056278880aa82713c428d54118aa24fd2a07c6e5116d50362ac93f4a81703cc26f540987720ff2a03c7bb02fd5016326872087df1b9c45b43e587ca007c1f75403916e1dac355540181e6029a9ffc86111ad4ff63a993fb8b56175a9fcc84908e54fde2cd85c4a7eb1614278851ca7e71b0c2fa53f190b622442fa86c10a114fbe277854d0a394fb62788520a7d70d8c1aa53e98cde1d8a9f3c66f27594f963828336a7c713bc28f53e185ea0d9c18b53df89de14729eec45526fd4f6e40893d9a2da48aa9ebc5990af94f562c384550af54f4e34a874aa7a3166c2b553cf90ba142a9e6c6c506ad4f2e377870ca7930b1c1c053c79186142c35b870ca78b130c3378470a78704ac29053c189ee15f29dfd243071909ee16f827aa77b047c0bf53bb90ee15b29dcc7310d661c329dbc8d105ee482c1ab53b5a4721c229d9c86f274921d64248874a7630bdc1ab53ad810201ec9d653afa4721c329d6c4c308e14eae03e807b275307240be53a791861c329d2c4e70ad948961639224a7470204251888aa74316548b5835b01ae4e7e0418194a73b1d0c3a2848ca737161c2c0532b839a4cac046539980a20292788c0e701b6039478853978f3e1df29cac17901194e4e01b80e50496102c03353918bca19829c7c0df08ca00f4048538d81be119401e9154a717163c0cc5389808a02929c3c5b309ee15ea9c2c1b1021a059a2edc67d092917562ed87370ba94e0e0d8814aa70306ac188813aa6ff13dc2c185ab0af54df6070803d08d602429bdc16702d604542bd537985da035426e51bb80fa017c15b81a723754dde21c8074a6eb0314176537381f20bb29b8c03500cd47be2f691ee8c2f184c30b86dca6df164c3a343bb877a0eec36e536d8f9608829b5c31101fe479c954536985820e5c9ad536789520ff29b2c1330b260652976c4ef0a350a5614a92eca6c701149028291014e16540c9835b05e14d860eb927926bf1f2c10f535d885201c29adc0f905dd4d6620e83fca6af12744455355836e035a9a9c02702590e761ce8746a6a300c4202846b269f01949a6d257011d4d2e0dc814aa69319e43335347872e0dea8e9c79f23a50ba616182e8a68b0b0c1765343856a47da9a0c5910e8d4cfe1cb82c105dd4cf60f3820ca6770b040dd92a2a67306ec89a5337839e1f0c00b53358d1e4cce2f28666a663153c277880aa65f19ec15152cf836e4b3a996c1cf011e4cae3bf87bea6530ed41f5532789724bda89ac2cf22694c963cc8780a6471e941125321a50613223c2c03101b61e1298fc03100c54c7617b8350a63711ac04752ef870e4bba894c0f722514c6621a8072a62f164428e531581ee01b2968c05525a14c4e28b83eaa623) (q (ReplayFast.packedGroup 6 0x250433c89b49283257c33d894092bf19ac03f807b03fe09f43f4916d0fde1b9c18386bf0e61250633c895e916b07f4a5b427984f219ec4ac82db128109e639a866b128209e44bd867b0cf222d44ac897712de1fa40fd8637112650842fe891f07920f344b6919512e109e613c8940916b19ac03d807f2c4d09e6320866b00fa020403d807f2c4a19ec33c895912ee25bc0fd82790fd21f9c3f788c3112621bc45a870929d617dc355853d07820f3436084c30ada25c44ba897309e2506ab13c67b12b225dc0fd8278ac4b1bbc4be5623857e08d2093c507024d58861f5959707d1587e0f08232ac3b19b42fa545fa8be198ab0dd1c300c958661348842aa630774a98561780a604d2a48d5e729223efab09c0f90ba9344631a96128c5718d4315863f1a992e0668886290c822e02688cb830c5a3442b0ad6131a1a19045bf56138c8618fc5d24b79879a0f2c5bc52d980624b62b08c66d0bfa53dc3524575822a15d289ac0ef2269583e3d28140a343011421d91a0ac1b075c15b821ea71303bc9c4560b84fe4972b04c4f10af9581e0da8136ac0b038424f9154ac071b741da96018bd200b2affc3ad08be1112afec60b2a8d4b6606d92d8ab3f04542bc919c957f12c4acf4aad8cf217ac229866095572aac5568abf03fa2b0a556c1f903f62b4a555caab157207fc55655fb820a0c7c0a555f98d021d344728809113e0c54361860491371784a358681113557de36886cb0dae465c15f8230abeb01f408181a523a9557e07a955eabe719cc2fa55f18de21784a8f870aabdf16540cc55d982f25762af6c5910a4114262738508ab9b00e4ae655ad83ae56b2af5c11927dd513ea2785c88ba315dc0b445cf8b9e1742af2c19f2bc917462e88746abd30c3ca19532b81ba4caaaf3c17902e63b8aaf2c0e92391578e1c885c91112209aaf0c19f2bbf03fc90855dd835a4842aedd3f507cd5766139808cabaf19b439855d58b0e124a948c0ff2521574e0bc80dd011d57462c993deab9f1e643d755cd82f24cb2992c03901ba4c92ae5c59109de1482ae4c30f0281571e18888d2ab8b09cc048439f8b4a220c3d4439d873e0e72ae1c1d7043d180e3408602ab831a041b39474ab7f200c18655bd8e1656ee8c68308ab73039411f82ab2b6f222c8e48771000a018aadac1dd042156ce33a81ff061a56c6a6585fca3ff0ac48ff536184764d82ad7c8df24651fce3e387f2ab5b08e4aac55ab89de506aad4c19f03a5569ea4a94c6ab4b3a8c2328e2ca99b533491555a38b224bb2ad0c6b906113a1646087fb298d39f67428e7cab3f15dc2db515180fa4542acec5e10be9566e15b9294ab331fec18655978b224f7a992c179264956563cf813aab271bbc3a5559188aa1982ac7c67d0142125aac6c363231d472e0d291caab172304ac4c7fb060d561e0fe9226a9ab53543874e219c4238cc70f81751c6138867108e2302ee391a710c17902e63882992c08f264a0492ac2c03700ca0f461e8882f0ee553ae33a94eaa9e71bfc19f94f2ab071bf439155818a1219b49ff557f85c20e42abec77710d61522abdd46b2af3532c1835577905e0f3aabac7552945479e8f38226aae71a043a5557186ce22ecab7c38b2adb20a44754e8584723a12a15c35d285555ae3fd8308aad303fc8e455679eb63d9c1258e34aacb16243a35563a97248aaab0c23f04764122aafc43d00e95576036801d045d556e8e18140aab30aac1085181834a069c8c05557822604240c955558b120662aa9c1d705720882aa8c0db094215941d68465088a20fc3e9877510621e1c03383d103f60242aa7c133025a55362c9851aa367012c8d9554b8936117c22283cf106220faaa4d14507f9551e25b83fcaa8b18448d2554388fa55061d9845aaa7f0abc06f91f68aeb15d48ce553da32e08baa9dc56502b954e602e81ad0f2154de084801d025954d606183b300aa00b2a99c577224154c61588226aa5f06ac09d552d8b0e11349c3552b834a040c0b99268aa530d740ca938b2a4f041c8ce5525946227b4a91c11f15095486118802301ad547e46088910be95476277951b8e0a1b72a86c6732a19453e3ab914eaa33011c03955178dfe5012405c55b10155456361830aaa271adc35c94baaa23163c2ec550f89ee50242bd550d879218e42fa550b8cda07f418587ff1002225443085f70d82142aa84c6ef0e11541e336853f0c6a0f2c9f845058d8214142fd5505915a1aaaa81c4550929540645b884908e94fce8b6889327e60c228fac59b0acd22a68fa88a8a9ff0d7433e80a105414b1600d92c4a9fb0d9c1c654fb8112021c99954f985a21a9289ec6e7227953de44988ae939f1d54453495592aa18dc4e754f58df653ce3aa8722a9e3036c0189154a6db4db403354ef8b32171aa76c6250be93c261398f08a9d707ec2fe54e989821a8aa73c5572945539604480850b1215faa71d44f0b8953862aa94a2a9bf13442ee54dda1ee1d32a6dc8610a1153662ca8492a9af3d2c79e81751d81535646094d38ff648aaa68c3dd09c1533e18494cd9006232c38654cb912a1ffaa64c6331239531e17a8308a97f0d6c0418085297d4fbe2c593eea98b3d0c0ba8eb8a97b1b841b488e0a80f501c398513da27a489a7a3c8c10ff6489a4a1c94303f207fc4a84943a97a250a79dc6e129893bb60438f3b1dda) (ReplayFast.packedGroup 6 0x21bc2b45727803a009c099572590e62174284572380a2065a16ec2dd05a64aeab90c2df05b62dc2b8fc8a311c61d42b8ec8c711421812b8dc2f522ed138e271870cae331afc18357178a82150c536571585b6518aafcc6f72bf15c4e17a86f306295c4616c838aa95b2a6c538853f151148e604180890186033ca564c818dde1bcc3788c80a1a7151451350d189861a8a816c6e1247140a681490d10b8240b2814c5bd0b7640a2867d02b219e16fc869544d810251328bbc6e722ed4ee646593b8ae1f1254b86c0f309c15c2e09291bf039d5c2637794ceae0f451406585b6ae0b18fc38757038a7a148ab3bc4e50d8a59dab80c1f9060d518ea319232adff164cb76c4ef2dd959deb3b8520adfb047cb1256978de65a5ab7dc8a32df320841c856f783fe18cc37796f6ac6b58d435986bf299d5bde9199589a20e23043619588aaf31ae4abc56f58b361d3ab79c1c90b895bc629e93f48f6f1b9c3db87bb22da1cc435f8308addf07fc0fe8b3aaddb154428d56eb8e0617a436e56e981e2028ab73c3e3092d58d63709634adcb1b849d756e3897e170a5b4c63916d14ed637093b4a5db14f497656e18c762af2b6fc11902fd5b762c284f10a364fd4b6dc3b32db301541f45635ad2e1d8c35c9634adaf5a5c3788b30adab07e45ce56038e02580ab69c7032c055b460e494fcad9f161427896cd80ae014c29056cb8dce228aa84c4e32a11536e33a88a2912f536c44b4b3583fe07f459a51938b2a464a9e3c11f278d5b2602b83eaad8f0f349f8566583925992b62c1f917255b0e0fe8b42a44717843789222ad8307f459c56bfa9960c32b5ec7290dde5a5ab5dc7030671527e372949eab17562c87956b9861a0c2436286b90a1a17c438556b7839228bab4ec6f12d395ad62a09696ad670bd418355bfab7e1cc2b58cd472d5f1504b56c11f2cd15aae0e4927ead530d9c93f56a7a9960c2ab51c8971132200c43096a306155a962a09669aa2659a2b32c3672cc95a8e362850cad4303cc05255a78de218bcad3569f829a4f02b4ec6230e155a6e400880310c21cc435e850cad3319ccaa555f7abee1432b4bc6e7275d4ffe9ff850ead2b44fc2fb558b85ea562ab49c7010db95a4625384e0ad1f48ac18482f518895a360e48a96ad172a5c2a28a6ead13034c1c156878d6e1ff2b42d3f30ec54f0e2c883e327854e9e40886ef274d5a0e1ac838ead031b843718c34acff06cc1c0567d81ee01c2b3dc14d276159863369660acf300a400f8132acef046418444d389a6035ab3ac6e90ea61d1a92dd25b0e1959ce37b83670e9959c608c814d032d45e68bc931cacdf1cb4a55c6e729554636915918d246559b631495732c7358e4472566b836204340b456698e1a57fe46087fb10b657fab33d58b0e1d59963b494c6acc718cc35256318e5258c2b30c633247156864518763118245b4ad0870aacbf1784310866d1f7159769ff850cacb71314a275659915a1a8aab9c6f52ae5595e4ba86a5047218127c8cf910d323e2ab2ad16d0619426684a900f0b7e4262b29c11f13e5594627d86dcac9f4fc4460564d823e2782b25c6d7028e045ab24c14709f6045ab23c01f0419507617382a4871f1ba4a0e429f853e0e3ab22d3b122f2489ab21c5c90d3e0e4246fc8df0e1959061b18cc2ac7f0d8c98e563d80ae125ab1dc3df092d3a1674290f2ab770bd408f95bb21e54efe9df90f29f1b3e147c887491f1958e64619232ac6f2044b1ad16d061158ce37086e5184551d63409474ac63228c46092328fef01743fb562f823e27aa462c363118958b639488a311825422686c53f0a82343279dc66d0e521bbc79d562b85c2500a882c3cb220958a637e86dcac4f23043845625839205eab05c107026957366da8e1b0b7e38426d9d5cd0b7617046d955ff8a1657de3628308a76f1cb49db55f18dca047ca0355d98e521bbc9d75239a4721c3aae9c6ef0de62fbaae6cdb10b7e3852ae2c5411469563e0e4944eaaf71884abd55298b1e54a2aa8c0352aa150b637b942ca6c703c49b1518581ce4612093c041024d226e310889aaa97188caf8553f81d25762a9dc0dd2b99180e37a8602aa3b0eb4aa5550380f654faa3ec05f28f953ae07181cea8f71274a3d536b83564daa45ac66d116944d60419134a9c300ecae254b7835254eaa42c5872a0551ae375951ca637038498d545381f251c29cac03927294d46070935084af0acc12b53ad8946112a2d4c1af0b5143a601890e891c31b84470538380ae582a95cc49b2bfd2afe0da8abea4b306d42e849b98072574a4dac5952b1d25d6310946a92db0b34a29496186ce22ea4afc1bb24b125060799484923704349c1429581e60a5246ac05d11a9233e07a92b8909b036c4674575836a15d2304c6092bed1fbe3a994e0831b01340c647ed8a9e4bb23f3c07d00fe4ec2239c4b90592035a238c4c30b8509f613c827d0cd609e44a0807b010211cc23887ed121d11c6040807b0cd6250423884bb275a1f9c3a08735298509f642688490fde09f2425c7290e5627123f6c3cd123509f633d827c8fd31b9c39688b684fb1b9c33588b70e5a01ec03f898b12b607fc13e47e792821d04335808100f601fc33d8961138e07fc13e87e90fce1fb48b6886f109611cc1e083cd1372257c29081190619257e03e808109ca13c42b689be9283)))) (q (q (ReplayFast.packedGroup 6 0x2852c3ec5a502b61eb443e54bd8d0218a4a5e56f78ce25bdac3dc679071d43c6878851a91432284473587988b215eab18c6e12c6161de02b9800a81711eca0553d3910a238c9e985c2b0eb1d4c2ae8720b0e745cc2b44fbd8dee3ef445d58718cfa0baac37c3ad0086005a945c05b251561b68cb8232b0d718449ac5869806604040b980e302b660840325867835a577ac32c087058a035ac31c101033a056a9a7c40908ca4d3a0f8c26503e21982c30c5bd034653aa3cbc0330f2d617e28383ce91ab26e49cb88d4b0bb03cc253847b014a007c22d584fb09e2082b04c5852c115966262866d2cb1616e0728066b0b307f4abd58578eee0192454c66f11515c2617b9708b0ab1ee4b12517ba2f648aac29c361309561462208660b09f203cc25584d823e531ac25c2f706a5612617e8314b08f038c0e6921300c961160a688bcacaf44fcaf95461a8c21c2aa1fd43f00cd227e2f0866d11c623944738891113e1dacb2b58438c325f823b2c1d70eca583244dc6f5113554fe01c953eb0731bf4c1c45db8142176abbec58d2ef961063ab9510a26b06ec89a54e181be5382a42c6792909514e2119452a72b03749ca58158b066052bcec5892f395a063949810a8271614a0952718dce5a02916c2bb24e14606370922c892306748c0448f89221d04247583f880a00dc032583d8fa21ddc03180070441472e03e91caa9b71b8ca6d53ff8dca4ffaa4bc6e3292d60ee17382e501ad60e62aa8720b06f011c038583585c2443ac19c11f245545be8b7922aae835d04bf958318b3622eaa0ec09528394e7e042939eb05f020c0448494b05b0214044858086ff051c1bf582b828e0ce2c14c6db27c9609e04b8492b04b03bc05357b38b125ecac11c6d90da20cdac10c7ad0ee54e2e1ad938ab03f16642eb581d86c628e2c0dc1bb07015ecebd98581270e06d406b44f589e213d48ce5819a79206cc0ca5817833206540839454afeb5fd467c52d99d1e415c96c823b20f160562d593c0ac0713bcb01581385ee603ac08c72b0e5a32dab88d0f70d5a1ff2b28c6b90ff942f63809650a11b0d8cb8850478e720662784d08d1e12411a853d0a721721d2485e580181126002c07c36306a560361a58334b0170d845f75809afce546abcec1632f39546e27b951ab00f1f842bf5805857a0b0c3315803857a0992b97c0c52e5d4c6e01e931ab0030ecc0164c97992e326c2a18ca8992f150464b562d8dc258b2bffc00d11155ff62a08a4c877f0efc22d47698ed20c1a45cce8f212e08fc83c4563901e22e42b18352ac671b9cb1957fb859608c2bfcc4b507f95fde37b93e0afeb33241b08c82afe70d8c1c65711ae2250bc91350c9a15643243a490ccafe3040caf257ef82c215f2beec7032fce1b72bdfd7bf2fb95f8e07f819f23915f1e5ad8b6706c22dda93dc1f92c892d5ebf1927b16ad5586be38e692ac2410264bc545192d5fb666e8363195d5fae06380c507015fa63829650a75f1b8464093aeafcf0c04bf352d380a24b4abecc4f72f655f1ebec97c6afcf0c0c01657e58956136abf1c36706d22d72bf0c2cd04615f7e535854114d943e637790f8ab73017cadc57dd99260da462b57dba0f2415c11d8e8eafb3091411c8e74afaf3a4c84d823f20f95f5638284fb06061b72be9c59321e200b4094851cafa30bdcb3357cf8142536296cce8f25b23c6abe6c6e7276d5f2e2a08c40af7b59ccbde874caf930d8452c57c7a0d2558474057c5860a0ed2be1c05502655f066448369189d5efe1b397bd86c63122bddc58902c21602bdccce50b3633b2bdbc58f2ce95ed6084810b0db95e5ebcb906904863a022edc5950bb55ece2c4857aaf630bdc17a8c42af5f3d1c91957ad820e0652bd5c34d1fa95ea638f90b4af4f0d8ca3a57a589825e62bd1c66f0e615e8604a8194af3f035c04a9528af3b13fc2be579bab3222b2bccc66f28055e5e120824b1ce95e5617088b0a2131b949d2866f221158e6b1c9592af271f6c3de57918b621752bc7c67b0b1e453aad8d5b1060d5e3613992d88707031c0628382af1716644b0578986ce0e2abbcc3cd2ef1537e2a994deaf0f0d0439156c183fe5b02b08c3cb2c215e162c785dcaf0755b43a657818df61d4c2ae977f8c8e1c82bbec7530aba537abbdc8e30e995de61e58d00899b135426680d6aeef164c28e57758a822a12bb9c2f52d2e5dc629e97570a395dbe1799176aaf355e42fb56018e021b742f3c5e72c015db63628568aed30464bb4576b8dc6598246fc6ef11bd5da61e08522aecf153c9ef576580ae4b32bb1c4f90bce5a4a922d24509915d864379468aebf52e42865729ae521fe2baec3cd079633f2a6ec1192ea122aea6e88aaaeb70274af757598112035ababc11922ed5b0e0ff96c2aeab05340c9550b8c6e542aba9d4cb11695d462a893deae9f191c45352b180a64ac2b61d6c317715d3635b8568ae97130ca27574785c25d1aba4c5570e4d5d1e31b86a4ac2318d4b08574583f627da956d2ad0d555d0ea7b86aaacb3541cb2c5741a85e0c22269c21b0c09132e26584d2ae4b5c94a34573f83fa0bd4abd573d8986500ab9dc34129cd5ce629d9737896a16dab9ac4c108dd5cce0c981952e63013409950f98e1a43e43a6572f81a6136ab8ac6710c521a04b8a55d98dc25762b96c2db0d495cae16f88b0ae53) (ReplayFast.packedGroup 6 0x5a4aa7ec4c30b91532608f9176a9235244c6a539f810602142c998be9ddb19aca7d412fa99204ba4aac6e12df52446a7e8960825f04bc4aa48fd8106021c94e40cf819e032c0448085300d04be06780cd011200940108019010e008c30f812f2a92229c39a868f0cc904be09780190c3e020c042818f004223cc46e8551026523ce39b8739273d04be37d994d0196187c09789250aa213bc39097390e6e455a097d951018603341778019004204bc48888f3004608340418087053623f4ca7994491e73bb447959518c3e53cc481594f84de09ac7ad594d8c3e60e44aa510d8cfa4432a32c67128c95d0617b9740a98b531479b594b9dd23ed40bb8f42a07f090c1258249207d652639681c92df5651e0bb8eeab28b020c0438ebd1d7209a475f59439d7217c4762594182ea073ac9fd40926ce124ac52c02b00520c129cdc02909fa4e6cc52857aa95f18eca57444d8cfa0b94c1d84cd089a44cac9ec2a3327703c4052578386c65e0cbf95939a91e1824331584f86c6613cbf956638cda598ac9bc4b325ed64d692b884cb2471014c915933944264c651f811f13b964be07380e51bd5088e0eb823b0445525637994952d6564b65a58c2b03f62ecab77c66d05c2413a986c057261a0faab6ad6ef2daa2f7ac95c1fd1575638e3618306b15f1ba43254f3b8846194a43ad8af00c91e3e374865288eb642423a86e9146a1bac54485071542282c0fe85d38cda17f444c88032e32450a23ac4750a0728dc4fb8f3b146111d6c8486eb325a11d450081fd0cda1e3a23ac543325a642436f8475325629ca23ac541325a642423a8875153911d608f992d321211d44eb89f331fe277a23ac53d3212141c2e985ab0b32140cc968119325e2a5439e873f0e66537c2ee819931c629fc25d808b029a19b423a592fb21264b443ac6df325511d623a88750ad164b6c84853d02321cf439f86eb2a4a2a1428385030a8615045378a97154648cc46088710ba616642d58a8f2eaa15a22e9c73d0e66645c2e9592b8dde1ca4336923ab25311ec0799927894e1372c7ac67531e9649636486cd0b6a052429d59239c0e015cc87592185720aac6f8591f83ae647615582209c1f1dfc4dc4daf8a7a36cc7078daeb23721b43e24e0f8b7a17047075919890a4e62c8bc4190846381ac8ac5e11f713516073983e9a6b16c42eb4d0d9a6a34346a259138a86644a684cd091a1a3412c89c5451a55644602592cab21f1bac965590d946a07fc550590b8a822a62c84d909321618cc503590bb2121ba450559098c6e1ba43208aa0b20f1ba4c6859058e060cf2c81c3f50ca5640633d85e50cc563fe0fe97aeb1fb1644c3d44d38df2134ac7dc72d221d4dbe375835d26dd63e69cd98f7ac0e15eac7ac1ff0f1d63ae31a97a9a1ba5ea486c53f1a7e2589ac24c67f0d514c0600e9300815301340545743b1d64f7aa57c1fd0f1d41be3958762a09f5d0c2fe504586d21bcc3178e7d295e48ca1dfc4f7077d39f610d98489cdf411473e8e6ea08b411411f823b209d4116822824520dd0be617c83088fe7039415481d9006a09a412282e30fe6080a0e8c5bf03a163ce15492baa4ef62cc1229276b1e31bac2c28746b1df166cac9467782f200e406e808d0cee26e2b85c0ff033e5c2a878c59321e160960229824a2af13bc9ef851b00aa455ac76d3ef0b161534c75c0550a3563861b482fd06a1634e37994c09dbb1b943738a2a878b6384c698edc802b09cc00a80090f9a1dfc3e394e1040a19b42f183c51f71500623d804d280163a6083810b0af9639e2c98520b1cb188434086f522c5638e39f873d032563860bc8edc9db305e40b98ed8b1bf0adc1124c5599ee32441b48c5487a300dc1d6846507a2637606d8066ae9b06840758792a30f43b41b09186a1375d3482c909b047241f2ba6d74d048e08f4834574da0920904820474b8b3643dc437974d0e95636e2c88522aadb0f24af954fdaada53f2c6cc6e511453d167a28ebab1af007c03858d59d963d040ba8f509e8b3ce40ba8f449dbb3bbc0b98edcb1a705dc7dd58d1b1a663445d2862117515186a3086aab1a7190431986291745634631b862d1a99633e3389402b16700d4c5958cd849601aac65c03500c9632611f983cb18f08d41188327232d6316018808cb18744ec92358c18d1a098c33158bf86b60652c5ec1ef04c962ee25885772a8162e60f4860d046162de13582a905c549de93b82e2b16b5ed409658b3848a018ac57d8af0eed62c615b888ab15f21ac2a358ad80620192c55c0c501a61372a61c58b298562a629e96e4b143006cc5058a785fa0d4ac52c1b502cd3b6e03f807d1db5628e0ec82690fb9628601483e8af8b00ac01497c4a493067c924813ab13f075c110589d906a1e1a9bbc0f726ed626e024820cb1330d7433d97b6b12f03dc21d84e1242e13642538494a6171d4c2ee50cf81d64c2a814d029219d62560f482c5045d624ec368235022203440a55891808e04cac47c2491c6d55bea3a82e12add62365338a9d039227cac45c2c3251a448ac44c4a5093e170a18cc05d00be0c62ac4c455273555e616682348f1f1e3c35a95788f1f5624385420f80ae1e3c107588780ae083ac1cc75330715d2637e9748a93318cc33686e329321ad43599694b10b094c33258838962116ac40c6db0daa14eac3fca170a82)) (q (ReplayFast.packedGroup 6 0x3b1402b911b30025f9c30a97e88f1b040c03e819b01a21e32d06c0d11c3e02b415a82bb055e3af47618ebf03d206dc0d98eb31d6a51bc942ceb9006a09249429274b41704bc06b82c133f16826073928ab2bb06ec75b995d1d9956a615a8ed105523afc30c95a8b40f0ab415d8ebf1da203e4256929eb38b625475e521b857e08c490d8ec91d9e1864ce2521b81ea486ad02c49b34070eb42235a0188563b3acffc65d1d7967f621298d7222d67ee34a8ec8b3f31a5c75f59f7884a3b22cfac6a11d914c8e9918140b3e30ffc20583fd07623b12cd7c1ab00ba0c448f391f7028648540088226a3cf003400791e6b13f01fc0ee95ad2ab23ae411f92c11c3d517e76880d5018e127c2528ec91d9a0fe41fa85e528be16ac27052cd9d6617fc0ee989f1d860b0475f87012599627e15381ab0622583c11352cd8bfe094c6b6868d320266bc9668eb8966f17fc76582a70096015c70f8eb901ce103cc65877123b22cdc75e82c51d7608ecc4f4b379d7217fc12999ef1d760afc75f829b04d2091459b59ef83b20ac411d8220b35b03e4764849d33591f2e3e58066ab5303d470f8eb701f23b2406c80c733de3aecad499f1046167ce8e1926cab53036407a8e1f01f23b2475b99ef1d76031c11880d901ea387c07c8ec91d6e67bc75d81eb03da00ac0cf805b019235b41fe998707fe3b2cc6585c10ee21ddc3ba879f0f86676c0a095a91d860c3c1c38382b3e335b424e99851d9967be03f819f056208ec9b091392b360c3c24e849f1d823b0c7668ed133db0e5c4af599b82963aca96dc2a904d24b6c93b475b83463ada2bac575037612d4a2580d9058e35b43ad8ebf01ea51bc70f8eb933363aec9b0830f268e3b02ccdd895291e1c0c19486150db945d607b8ec901ea3afc21599d28eb715d40dd8d6d0eb63b1c2bb8535233a197c8ba475bb33615d425a81bb289635b43ad94338a523b2a3adc0d900ba126c04092bb0f86021c2e0875b03a605c41c394772866006c01499eb8bca5f72ccdc05d28125fe42948ec700523b2ca3b81710eb5666615c80f7084a12a4ccc99eb0bfe180488b999b1d9d66663e687d124021f1c8a5814124220c44002810328863b0c04292c10366512c75c80d71d7a0b04ccc8ebeb3d7554c9608eb8b3d3004411059e7884a03dc03899e580923ae411c99451d7d678e2158611286a0ff2cf0c0f501ad677e0b88166b3bb0684156888ab3b701fc15991f6844b1f2c11259d98476675e76083251d7567561da9438b3a71a84767526fa4de074ac5cc2a705520aac1578ebd1d7662e476859cf893e3b42bc8c02303c23ae4ce781e9003a01c42158ecf03da107cca199d1253e10946b681eb330e3b247658eb70b825e445ce59d19d7a3ae475f829b04d26742ce7cd6d03da07accc381e91d7a07cc06480f701ea3afc14d8269339e10ac20f8ecf328667461238b3cb39f07a475e82691d963b2475b85c1005635b41fe99850c22175476782471675673634c8ec8b39710ec03a59c98d423aface3c0e700cd671634a8ed0b387068475b59c1864a3b02cdfd1a71d7166f61908ec0b3770eb476299b9883e01daadac07f2b6966de18799b59d7a50cc75a59b38d2e3b3acd8c241047208fc7678eb91c3e1a648f88ec8b35f08e413488cca66b06ec25580f728960b3c99c8089025e3b3c21d93350cf21372cd4c19f335165a6300936d32d166b629b8eccb3573adc07d81a126723b0a9b6c003001e4db2cd4c5371d654a5694a8eb2b34f091475c59a587123b0acd0d9a11d6d668e34c8ed0b343067448d8eb4b33f6674767823d22ba3ae2ccec42b3289666e00f9128b3330764134820324a6665e9ed984aafbf1074afe571786ba02540cc54ada95a5f7cb8b99958a8a2a0acc9c9e713d615044f854d7878a535acc8cb9706c62d82b20d64119e5663e66c83631955663663f8cf506c23312cc5d98918a60da4647598986ce0d8c6224c5598aa0d9c1b18c46b30f14b429286dcb30b14c429a9196af936074be48a66b03b607452257f5af7e5fd2be5d0f318fd5f06bdf97c106c639cc1b397caaf835f042a08c5198a20da4646598399be33bc2a08cf89ae3370c6e0846b1ae1660607181ccb2ff15046038541023e2bfa66eccdd160a047c606587fb0fe2872cbed03f151565ee29c86dc80b3125c02c859502614f96bf393e4b2f3052450ac7050a75276650a89d9023e283abf7c5892fdd65dea338f96b2eb65d47cc84651d9165d6235845f1d8d65ce1a6825cb2e317642af596f803e0ff2a53c0db294d04d60268134b2db214441e8446b2d7015409a4d038e92340acb4c2b904864a92cb3c1fd13ad3626374834b1b1165964fb8a01023e275acb1c4751c2d6586a4794890545657e1a593e4b2bb129489c595b8dd20d0c6fd590f80a2643a82cd95920b241f411d8e92b2b36564121823d1cd1656682082491ce95f5ebcb97d6b2af06d42b8816ab03b607451d503faca628da243c0f3090e5f92739c36306ce310a2dbca0513f607244eb40cf8b6e033c06b4e6f8226059a732ce6f1ce640fc7328e6f1ce640fc733595581ee60da682c5f11a09654e6388cb106c2337aca8cb47166a2dcaca7c6fd0aa21c82739ce6f048e092411e8e729ccb0904732594d81ea01daca2c0f500e963ee00e802b07d563561b198fab00f07248c8569389de) (q (ReplayFast.packedGroup 6 0x486c1fe83b131563b1209cc0cb1d760adc10e82191d864a2409c521b8bfe032c75d80d32ab23b2cc558ec526b23b3c12199730006486ac55c15d1d92032c75d805f033600dcc1f921b0ee2086c3cf888b00fa003475a813b03623acaaacc0cb1d76066c213841b1d9e3b141219791006e3b44945922180fe020475e881b8cba3b1a0aec15d1c3e10940ae83731c3d1a1e21d80d3018a0344176935b09c2206cc554373818a01d20aec3731d8606dc0d98eb71d66510c0ae83a7a29604f20aec15d1d9e0dcc76181bb1d9a06dc75981b328863adc07183a7234a3ad403e80cb1d76017c0cd877724f23ae434392baa34b12942508ed124423b1a343c0cb1d76034415882ab2ab10e9e1ff842f1d8a00dcb0d95dc86e7057476780cb1d76066c06980c501a20adc1b98eb3036206e475a8ecd1d6e01f407183a71d7e4694cae87bd0d0d65760658ebb00be066ca40888b1d8e1294768842324430ee4afe51a5870e4d6a1d3c3731d663adc07181b91d9a057476780cb1d76066c06980c5047e0e241d3868783a616e42de84e1086e3b2a1d3c3731d663adc07181b11d6a01f40dc8ecd01963aec15b805f03361efc3de9201111648848d28ed086e7032c75d8311033605040658ebb06220adc0cd80d301a21e9c8a583a72372657411d823f1d723afc9b9935b04fe0e1c75b8ebd06e6038c03f81dd2a621a1c2ff99d9a2463b42caec0cb1d760c440cd80d12b36583495480e51d72556675e8ebf04fe4dca0aec15d291b038c75b4257856e3b0c12b9289a38601aa8f9c52f1d650576cec948d1d8e02040658ebb04864a2476691f303360574939927900c63b1475c8007223617fc1089559056265720aec08101963aec02f819b01a603143b887770eea1e7c3d594810f8651f415882ab1d8606dc0d981391d6e3acc75a84e1288615942dc815d230e074acb9c0cb1d76090c9448ecd082665cacecd48d1d8e02040658ebb04864a2476691f307fe65ce03587710eea1e7ca3e82571d8552360658ebb048647cc0cd948d07fe106476280372f223b4490d97ff856267fa90dc0cb1d76017c0cd91e500fa3ad40d881b324355e4612182b932d152361dc80cb1d76090c30f80d3281245342ff948d1d8a00dc20580670ee247648ff8ebd0bca197430e548d81a6031495951f381963aec12180d3018a02bc9448ecd09423b1c8f983ff08163b14959c47709b947ce9108ed1015e47cc3b8806aa513032c75d819b037206ec759959b1d85488605780bf01963aec0cd84a51d9a06e40dd921ba52a3b0a8f9c79f0fb602bc0658ebb033647cc76191a51d9a06e4acd8eb2a3e706dc0d98eb71d66510c09e51a5815e02fc0658ebb03361284763929503623ad432e8ebd03ba65ca3fbc0e91d6d095e0cd81b703666764759414581ca62ca09cc1b7036647cc75940cb8272032c70f99c12349032e06581391d6e038c0d88eb5036e3b0c3fb80c501a2018c3b887790fb61d9c0a2822f312a07540f08ebd1d72586412b92891d7d0516ce08138819704e406880cb1ada00d401b8eb91d8a0784118822f0e060cb40a299d482731fdc75992211da2486c09c948d1d6d486e9598ecf24423b443fb80d32f22486a997d9bd1d854ace3fb80d301a25e4494041399d661fdc0cd80d11c3e3adc07181391d9605048a5877700d6018c20980351d9e551475c5221b086031400e806d1d6e3acc09c92211d9504e670f87f701c64cbc768984303c207a475c8ebd006a018c3b887790f3e1d9c9598ec302725864bff52b383364acacecd44324214cbe70f80e30fee066cbf4948d265e000c002803502863ae415782b532bb3afcaaed46f1d794cbe3fb948d01c6066c9978063001a522a997c05b0fee066c071948d24ea479475a82bb03663b0a90dd21b33f1469606280d12ab91fde99791a50fed4cbe068822f0056007411a80c50fee01c4cf18619084a3b3ccfd8ed0a56748440d99442a34b4694308822b1d9e486c75f824731363ae28d2c0c501a24acc11847f781a2387c99791a5046a3ae4cec8eb31d820c843fb532fa65e4a123fbc7f71d6d4cbe70f80d104923ae476091a7064a0c8475981391d6d488670f819b03c23ae401a995d265e3b0c0db81b31d6e3acca2180e324414cbe75b81e91d7a0d7c70f81e132ba3ae401a80e300c61ddc3bc87c30ece586475f9a0d265e3b3476781b902723acad06c19b0b7a074c30c83873115657675c8249048a5ffe767932f1d7d5fa625285291d99523618780c501a208bcc4a81e11d7a3ae403f82b5291a65749598e1ea91b0c3c068822f046a034cbc88139250b184476747f782723b3c06887f7061e184411a47f782723b3c70f80e31d8603446b692851d72091475f932f1da20aec3088231291e3af4cc2807f1d9a12943fb532f818a0344306934505de523c1ac932ea50b04e476780d12a8947ce8ef8eb4827304e476880d301a218643474139b3f2387c07181391d6a06d476684a5341a066c06880cb00b635b48f982491d723b040f091a729120c3c193831d0c2a1b7408a99d51d8a49cca4697ff0ee147ce76684a523e60c3c91a8eb9227248b6c4a807f1d7947ce7618ecd01c6066c8f983a724591e3613f82ec827304e40a681bd1ada66140819a0d01a2387c3c6849f09463b2476392850772066c068812f1c3e35b48d3830f291a) (ReplayFast.packedGroup 6 0x65ce0868eb50c364a9475f82c11d860af475e834d057e3aec0ee837b24020972952c111021e009c6b692a51d7618540a38232a54b66c43fb996d0c3603540868eb500fa00a429b8ecd094a4a9470f99730bfe1804d0083fcb2e71fdc06395ad1d721a5cd0092c0a54b65b40868eb500fa0dec30d80d50222043c0148d6d254a0ffc8a48ecf0a5e5e462098ecaa54b4a9494597910bfe00dc76793591d8965b6086996d1d69186e065861b1d86051c1c2596d833a3adaca1c3231d815236a468e1ea6d34da4760461b8c3612dc30d8111021e35b430b9942b2bb032c12082431d7e678470f59438d1e186a32cc65932f5186e01080cb0c36036490d80d728f712a4764461b9da2043475a81a70c363aec02f807d06f6650c99792bb10fe043475a81a70052008406585370a5e3b3476587490b5251ec2b085651d923b1c9b384cb2241650e3808111021e35b42f286dca65f043c08684a522be3b3230dd9c1265d185630a861b0db925b6013896d0cb25f52997c027045d0dee1bd82a7004e08bc1bd99431da20aec997594386f60a9c01398df8c3208c21bdcebb05563afc0658021054e637c15b8ec301ae0ac475e82b91da2009c6b691670cb60b9cbea837ab1bf3aec15c84b71da162ae0d799a106463b0a97bd4091c3e16ec24e921b25ee3afcc558ecf083a3b14c1f875b0ee21dec43d88570b4a44042b0845d224162ae257869533b14bde25792f71d8a4d64ce952f79c3e016c24e921b307e4bdc3ba8ec30eb61a64ced99ff1da14bde257869925ee3b42910c05b0b76127490d888b109e440499a845d2242158406045399ada661476681eb03da661c76585bb1da207a475e82b500fe127c90d802b31560ff4c3583ff08563b1470f805b3172512427b91970a723acc0d69220b173127c25d8ec732ea4cd41d6996cb15712bc3345293893e128c76492931d8d61960d5877500ba486cced8ebd0ee2003444582b71d761864a47585b83565ffccf98609a43635b40328411081e3b3c7658609330d5ffe0d5805d2436000c002803502763ae48f494890c323b44bbdc49f057647dab0dc05f1d7a01fc3b8888b2c1f670c76155598b564672a21c23f30b550ce441938187fe170490d93811d9a12740d19323899211749919120a703674ccd183ff0b82486c25d84b705a210ac30593591c3e03ec762983f0eee1dec3e18857266a0224cd59339334a074a99ad21b09763b1ccba849b0991233e25b80cb0586678400c812f119e3b3a991c5610b494c86161921ea49308e41208eb923e23b3a8f9ceb72253038c03249a5856a09624afcebf11bb3b3c2bac6971da1057607b8074827304e400f815d1d9e44a400f88cf1d7e62e475b80e907723b1c04083b11d8a3b242479975093614a476585c1080213244d2884f3352222a0aec13907720ec4762815d1d92123ccba840314d1057609c80f731ad04e625a97f902723aec30c86111da23b3c34a815d1d910dce06582a7055e15d20aececf025e032c07b91152582619494f994333a104e629b8eb30a625fe42ff8eb7019635b409c8ec911ba486c0ae8ecf0c0e182c76882b9239666bc1b98eb51d86679404280712fba46aa0aec8dd02723b2425a8eb7019604bc0ae8373054e0aac2bad9e11d7d0dcebfc85ff0a6e3acc0cf83731d86486cada91cb1d7a15d475a48dd82723b2475b85371d66067c29497f90bfe02fc24f8ed12bfa3b3c0ae83731d864c8c187895f1d820e6446e834686e70c44b0798de82bb08f41208eb9224a3afa09cceb7096a14dc759819f2ff217fc06580f702723b44afe93351d9e3b0c097831101ae050416487a71d7a46e4a9841399d6e3acc0cf99e73331032e0658e1f02720ffc1b940cb82720ffc0ae8ec92436032c75d80d3081e10142088ecb1d8a3b3c9ac85290bfe182c2978ecd1da23acc8d282b9335e472c76181b31d69095ec1f8ec4827305747648139093a3b34a1980cb1d7605747648139093a3b340dd8ec303723acc1888eb7036a510c90d85c12702492209cc15d1d92486c0658ebb033635bc09c8eb723e64c8476181b7036606ec75994431d9a16fc12b8ecb2392484415c87a910ae21b444184c90a96151ca3d866f31b21bbcbbd425784ae387c2148372a6430574764921b027247cc75b80cb1d76017c0cd82b725761f0c9908eb303723b342df81d327030314068838707120bbc75f532181963aec0ae8ec924364a2615b99aea3e70574764921b01963aec03e80b51d6a06c40d98eb3335e3b0a12bc15d1d92486c0658ebb04ae01f4001800d1d6a06c40d98eb31d86586c9c0425782ba3b2490d813901963aec0cd91f31d9e090c12b92a4a3e73adc0ae8ec92436032c75d80d323e63b4430593591d8a4a2415b82b11d863af40dd865d1d9a60fccba85bf26414a2606991f31da2182c9ac8ec502ba3b2490d80cb1d76017c0cd9221a3ee1dd4c1f51f382ba3b2490d80cb1d76017c0cd82b923ee1dd4c1f80651d8a00bc00283b1083a4b8c1f49597239247ca90dc0eb1d6d04e62ff815d1d92032c75d81391c3e3adc90d842b083e10a47678ec51d9618042e08ed12442057476480cb1d76017c0cd92892ab24aec445887f109e132422e91210ac216d42d28eccaab3032cbff8ebaa51305747648ec732ea0eb4cb684c8a437034c06298d707f904e62ff80d30272))))) (q (q (q (ReplayFast.packedGroup 6 0x483ca9052958a523b2c20784b51ada3afc29b99851d664cbc3b8879f046608c418782cb028206ac761524981964a7c907d62301f23b248f3cec1061e0c94190831d1d66616c76151d7806a47ca8e5c23f0fee4b5a8d2c3b10d423b3c34c97df1da1457e75981ab252920662048ec509524d62136c26d0c163b3a136c26d095a2062136cecf1d8209b476584370e3e182c328426d9d9e457c75f91cb3396387c75b87f7095a12ec8d2806b0ef21d9c13684ad019604e406b426d8cfe35ac6b782cf05923b0c75e884304da52ca8e5c4ad0196472c75d823f2492387a8e5c2cd0c1a54828d2c4091d8a182c9ac517587625f7a8afcecf095a35b407c82c3084613744e48ec101f24d6c1ce867d05d9272626e858d09c125b600380cb029614dc1878ecd0e9216a41ba856112bd02be15f80ae92bf467475a47a7834652021bdc4231d9e04bc06592b733f10cee0888ecd09423b1c70f833b0842469426c8ecf08ee3b1420589fc86773adc76585bd140904fe07c9320822304e4065811105864a8a09cc00700460064012812f1d9e182c211954882233adc70f8ebf02723aec75b8e1f022235b430c9985046104e608880cb11a6571c18783851d85044616682cf1d76571c76140afb37a08ba003c1111d6619640888eb3000e0cec75d8ec106223b0c09c8e1f015e04fc2ff830f06f6032c3d3895f268e3afa4afc1111d6604e470f813f0bfe0dec07e87f7047e4b7cc1e47a785820b1c75f8ebd0fee08fcada433b827e001c18780270c32184491e895e827304fc1fa801b00e502be09c80af1d8504e609f8007061e0444759802706223aec30c989528be08ba057c0af1c3e126409f8021019604e406b944b059e517a09cd17501ee04e4764849d1d9902be0578499027e001c18781111d66008401380cb0676031c3d38ecf0496090c75f929f1d751e9e308860b1d763b44188823f093e3b0c75f93691d910cee065822f1d76090c11f8ecf1d7e182c9498ed0815f0cec05780bd027e17fc0888eb306f603f40359211229660f475d86190c223b4476797e92f210cee05e81111d6603f490742579d86512c75e413f82223acc07e8029027e0ff419d8ec9084a387c12b80bd015e48448e192a484af00a409f83fd06763b242128e1f08323b1401b811108463b3c1ff8eb301fa008406587a71d9a06b4908825722960364072877701ae3afc03482bf04863aea3d3c33b1d9204fc00381111d66008406587a71d7e4cec07c8ec3253e0c4475d47a7805204fc1fe833b1d92109470f81111d661fdc32c82568677044475986590675186e34c93271da10cee014813f02220cec70f921b07fa0ffc759837b01fa484412b944d2296127c76387771da225b4c1f806b1d763b1412197df1d9d0cee014813f06763b342948ecb07fa0ffc0888eb301fa10ac20f8eb71d9e3b140cf85c10d2a484476887a9119e215c4418ebf27024cd219dd21b097600a409f83fd09f60444759837b01fa16640d6849d04ae387c21584291d6e3b3c765853b0baa47242de86fd123e18a44e44257805204fc1fe83ff02223acc1bd80fd242247248a5800330ad04fe0888eb306f603f424c84b5095e12a47668ec71d9206b4040921b2391001e0888eb306f603f40038499096a12bc2548ecd1d8e3b240d680812436050a003c01b04ae001c764813f2cfa387a09fc33b1d7e00a412b84fb07fa044475980fd027e14a476681ad0276452c3fb85ff02223acc1bd8d6d31923aec30a861902263b4475a84a5239504fe19d8ebf0fee00a412b83fd0bfe0dec765813f22961ddcc648ebb0c223b3c20998cc8677001c764802904ae0ff401080cb067603e495b9321254e517a003c02904ae0ff42ff837b2436457c76685291d9604e470f91d7027e103c75f87a72296186c8dc87771d7601940038226a3af457c76685291d960dec09f87a7229646e42078777265e475c75d515fa43600a412b83fd0bfe13ec0888eb306f603f46b681ad093a050c03e91e71d6a3aec089861484af0ffc09f914b0eee457c70f82571d76186c75f87f7254a3b24997c7f7307e6334762986b1d9d4a9621184191d9e49cc762496d9ada127c4b68ed08c37009c065833b057e186a12bd15f1c3e04fc8a587770f4e46e41ff837b23ae095c75f80af0675457e09f87a910ae0ffc212841f08523adc7648ec51d96170499a94331d7e0cec46799ce84af0ffc1bd915f04863b3c211841d04ae3b228afd15f00cd475e11f944322bf001c10f4659833e3ada09fc1111d6603f409f433b82223acc02e837b01fa00a432c82c3057e0b0415e8ed11d763b0c75e81ab00fe0cec8fb921b1d92475c2118ecf0c02457a8ebc3fd0bfe457ea9787a52a6119660888eb306f603f40148021019635b406b92b733c203647648e1f1d6e067c09d8143229601f400187771d6a0194089811507fe10448a48ece8c374a4cc6f8ed082230dec07e8d6d021a043c0888eb500fa186ccb6915f1da20b0c16782c9059a3afc7618ebd1d761fdc1a6805f0a6e3b3432c8ec7296e12848eb515f8c3604440878d6d254a3afc15e82bf1d7a3aeccb987cd22be17fc8ff999f1c3e090c8a38ecea2bf186c9528ebf057e3aec02f996d021a3ad403e837b32e64cbc3c5921b1d920b0476182bd1d7a0d3408780d500520ff48af84231d9a3b3c3a48601198d) (ReplayFast.packedGroup 6 0x457c761849f09363b447638089267111e606581391da2128c76391eb093208441478ebb05561fdc1b88e1f047e0dcc8af8ec32896517a09cc3f31d9a08441478ebb05561fdc1b88e1f047e0dcc8af8ec302724ce21f9c211051e3aec15587f706e2387c11f837322be3b0c065849d094a12847648ed11d8e0b3c8f5437386e2387c108828f1d7608fc00380cb1ada052c18785330a5e14dc7658ecd093a12942508ec91da23b1c1368139077247ac20982c91d7a4aa48ec877128864e4c0178ec52fce5b4c88d411182223b32162c57102d10a3e108828f059a3b44ce6828f04220b141668ed1064f1a5c2118ece858b0a3c1668ed1042266cc14782c5059a18449b39409077a19a215ec1e128750a3e1478ec9019612a406b8025025e3b3c308842326cd0a3e10882d1051e6724767428f8c2214e430880cb096e5482108c3711c3e3afc1938ecf051e3b241088ebb057e18449514211851e3b2475f80cb07e6084424f849b1da23b1c1619758842311e41f982111d7a0ac403f83711c3e0a3c764921b1d7e0af402d80cb23ee4854a98830f06e63b4416187a31206035a3c6c31133350dce75f82bd04223af4158828f1d92486c1b88e1f00b611e403f91f7242a54c43c887e30f2620740ee837305821a2412e83691d8511e67608ebf267e583a1f9c2111d7a077415883711c3e3b041478ec924363afc02d80d5093212d425b8ecd1da20dccc5581ad1d650dce03f87910fc60dca108c3711c3e084411d87d084230a3c764921b1d7e0af40658ec108f24a9c1f98499096a12bc25b8eb91d9a3b1c76881d70102554c15c91b91082084223ccec1051e3b2490d8ebf057a0c9c76783711c3e016c0658ebd00fe0ac48ff921523721e3423c80d7093212d43c88ecd108362aca9c8eb288f3022423c89528f1b3af403f921b06e2387c02d82c305823b44761960f2ef511e6303860b0cd10fce3c68ebe851f3afc06583271d9e12a423c8ebb07e64a9c75e81dd084613844e4826d1da2514c15e82eb30e2099c14787cd24022692147c2eb06e2387ccf795311d720c3c1478ec12cea0d0a23cc2bf0c2254821f9c3271d9e12a42118d6d0f9609b476880cb254e3af415a89c928a6117415e81dd05da0b041f98ec308f2120c7638ec509460eb4223883f108248543f188812a6209741b486888f9713744e484e10cfa453a217c42f25650fce6b6839d1d810af61938ecf0bfe19341ff83f31d760c9c76782bd0f463b4415c8423084e10747648ec50f96032c95383711c3e00dc764921b1d960fcc75d849f1a06022406b82c110fd340e76498b90b823ada3e5c4b5095e3b34763808123c50af61f98ebb0bfe0c9c76783711c3e1f2c9a282ed1da2035415382c1057a4d6476280370c9a0c9c76783711c3e0ffc2118ec92436127c43fd61b23e51f2e1f98ebb064e3b3c1b88e1f00b6032c17287cb1d92486c43f841d1d8a00dc6818ebd00fe0ac40ee91e31d9a12d406b808501123ad4763853709360eb4afa8eb2a3c7107476284271d960ffc1b88e1f0eb64882681c0cb07e24a9a43fc3270bfe193476747c98476075c01a99c7040a1f243bc47cb8bfe3b3c06584a9256e108c01283fc87e717fc06582bf0f965482193c3711c3e04bc19385ff07e63aec92487cb857e0dc470f92a328f50fce193812f019618044678ed08447088c01a87ca864f04bc1b88e1f000e032c6b69281251e090c124887f1d763ae4760929f246a078419391e3063a6754762840b1d8a3b0c76884b5095e12a41f98ecd091e65d4681528fa5023b4409783711c3e032c95f8ebb251e4a9c06b8ebd291a0b0403f91ff1d8648548ec877100d60dc470f84131d9614a4bf4947d1d994afe95f812f01960fec94f52bf825e0dc470f80cb257e3aec15f92b725463b2296fd19704614afe9408ed106e2032c94792a71d7a52348ff91d90ee20dc470f99f106e201ac70f528f825e032c06a92b733f54a0609780cb119f0b0c95f487f86e2387c12182491d76522475c4371a5be3b3c1b88ed1119e3afc43f80f733e9494e024925c90ff0dc476888cf1d7e12dc96f8ecf025e3adc06580d7054e0b3416482cf1d763af4761824103ba21fc2ff8221242a1fd4b0c8eb90d4267dc960487f86e23b444678ebf25be3b3c43f99f486e34b7c76783710bfe21fccfd496d80e250d4cb7487f81ee67f23e8cebf1d721e3615e878c88970abc8fb437385da099c4d2437186e212a476492df25010dc696f8ecf06e20dcc75f8241048e3aec75c837583c2626a1b9c37125be3b3c09780cb01ea4a7cccf8eba86e34b7c767812f01960dc475d83731d7e03d494f4373a5be66ca1b8d2df1d9e67e41b88ecd06ea3b0c3a48eb70346129496f8ecf025e0dcc06580f5254e3af48ff95b50fa2486c43f8ec9084a4a3c2704375a5be3b3c09780cb0d2e3afc16099e086e34b7c76799f925be3b3c0978373019603d495399e11d7a0b048ff8ec30fa221fc1b8831112da3aca1b8d1ff0f9a20f407a800701960dc492983750895494e1c391ff0f9a48040ee836324a6099c1754371800e032c1b8844b9d6a46742b085771d8e128ccdd844aa5bf4b7c768842b2bfa007c03952dfb33a3afcce692d788760572952c04b26314a8e95184b71da214e4940c6951d9d14e629c9280a547483c0659520a52b032c25a9295057e)) (q (ReplayFast.packedGroup 6 0x566c12193611d9e086475c4257801e3afc12b8ec3043f0dc470f92351d7200d409c82111d6603e476481ab01b2016c91e989503d63af4ced87750c11003e12b83711c3e003c122823f06463ae40f08eba801f04e406c83711c3e016c1088eb31d8606ac00791f7242a47a41478ebb0622087c008952e851f095c1b88e1f051e00d475c832783c204e4063822e851f08447598ec303560dc470f805b0272036400791e484db0dc470f8037051d003e12b8ec304223acc09c80c700fe000c0078ebd04da3ae40f18323051e1dc48ec821f234e3aea10fc311043d0c8e09c80c706e2387c11f822f1d750a3e09c80d906e2018c70f426d84ae08447598ec306e2387c122826d1d760c444a2426da45a095e1088eb31d8606ac09c80d906e2387c003830f04ae3aec147807f0102003475e8ec703d20c8c76298771d7209b476480f91d7e04ec8e198b286470a3c0068003061e084475981ab027203641b88e1f06463afc07c8ec9080a522c0324323851e01f475a800d061e084475983711c3e001c0658eb70712677c925428f861e084475981ab027203641b88e1f00b6222c8fb87bd23d209b41088eb3035604e41b88e1f000e032c76480f91d6e3afc8ef83891d6a677ccc0426d86e204e425d80fb06e2479c70f4257861e08447598ec3035604e406c80c906e2387c02d959b26c2090c11f8eb91d9e3afc07c8ec90433085c44591f702861dc490a8011307e089c76285ff26b1085e09c80f91d92084475980d906e2387c03f800d1d7a04ec9c1914b1d8a1ddcc1f421184223aec10b826d051e04e412b8eb701b20dc470f805b043208ec75c8ec106463b0c0d082b7111601fcaae426d827266b412b421d84fe0baa10cc2111d76085c187828f23b204e412b8eb701f23b2406c83711c3e016c13688f725521dd475e99431d86068415b977b11163b4424d881a842f095c09c83711c3e085c75d920f0e020c9a10bc13904ae3adc29b8ecd034603e4764849d0a5e3b2c2e083711c3e103cb09828f01b2016c10c821d07ea2df462d89ad042d08765cf8c79123e085e10b888a843304e412b8eb701f23b242978ecb0b8214dcb098ecd051e03641b88e1f00b617fc97b8ec70f4e086410e8b58864f04e40638d6d0a6654f2147c13904ae0dc470f8d6d051e3aec9078701064e3b2c2939197247a0a3cceb432782720dc470f8257051e3aec90787010ee203e476480d90186001c6b6840f23ae60fc75c8ec5246a078419699d4851f21943b8813904ae3adc07c8ec901b20dc470f826d04863b3c2978ecb081e1704894983f0a8e00bc762850125c509b609c825701f23b2406c837107e6387a12bc52f1d963afc1088ebb05560dc470f823f02720364136840f08263b24767825710321f0c2ff983c84db0dc470f8ebf04223aec8e587c104af14dc766852f1d963afc09c80d91d6e068c2de81d31d820e1c1c48ec306460e0a108c007019667040a5413984da04e425a875b1d9904e612b8ec906e2387c108828f1d7608fc3fb80cb064e3b0ca258ebd027217fc8ff91d90ee20dcc1f9c52f25fe3b2a1b9c3711c3e08441478ebb047e095c76480cb064e3b0ca258ebd027217fc8ff91d90ee2097476283f504da3acc0d281ad1d6a3b3404285310a52035c59b92cc82730c9c761826d04ae3b2410881391d6606b430d8ecc8273095c7648139051e3aec10887f706e2387c29785371d963b3420785bb25ee472c763885309924694a334327b38609b61368ebd010e095c764821101960c9c06b82c933450c9e10882571d9212dccd1426d84ae3b2409c8211051e3aec15583711c3e08fc3fb805b00fe56d48fb85ff0eea097476283b104da551ccd1426d86e2387c108828f1d760ffc8e5425d806e1014ce34257827208441478ebb05560dc470f823f0fee016c06584a904ae09b409780d705923af403f825d23ee56d43ba85ff2726446c762425d84ae12a4065826d025e035c167960e84af0dc470f8211051e3aec11f87f704ae17fc88d8ec5006e097496a883e84bb0c9c25482570bfe0ff41d583731d8e04e4955844684af0dcc76384a901960c9c12b960f28963af41478ebb03ba04e410882ab06e2387c11f800723fe1f34900883d04ba137422e84490ac205544af425786e63b1c04084a9027208441478ebb05560dc470f823f0fee032c21795b507e6095a217c211051e3aec15587f706e63b1c04083711c3e016c09c823f0bfe446c762803723c90fce09c8211051e3aec15583711c3e08fc3fb800701961d84187878c864f3b44193821086e73b4409c8211051e3aec15583711c3e08fc3fb83731d860fcca0483ff08463b3c8af99690a6e06bc76643f38bfe0fd414782111da20dcc76181391d760aac1b88e1f047e1fdccd78eb30a5e14dc7658ecd035e0fcc767841332d10fce1b98ec3027208443fb828f1d760aaccd78eb30a660ee42548d6d2292001c065814b063e3b021b9c4a902720dc470f8211051e3aec11f87f70196512cd058ebd1d9e108ca0485ff085e47fcc4f8ec523b200dc3b8944308123b2c29785291d6606b4766413984220a3c75d82ab06e2387c11f87f7019612641b9915f1d86512c75e83f31d9204e423c8ed12236128c7628ec7006e502403184230ee23b3c8ec860123fd0fce1f98ecd04220a3c75d82ab0fee0dc470f823f06e6) (q (ReplayFast.packedGroup 6 0x3af49154ebf8dee0d9c17a86e70e52228c398874f22ee201c41088170b364f8475ed7f32a56603a75dd331190d3ae67a393ca9d6f15149e548d59ece3ff47818faf20be418c23088d496ff100c5bf4eb58c6a18cc6894eb3833e073a735c2f72b61395e278845531f2148270fc60d2af135be8c78d6d91c635ae40788712eda0d4a681c16702da06d42bd4cff8946680a63cce9b08c23a625bccb7916f62e2262dc0552cf20faa5d0c08b04d63c225cfc031007600f47354b7f88d617c467f4b7b96f62de41e38b7e96f32de45bd4b8193de2a1c08f8a3296fb09fc9294b5981d20e241a698a2966f12842de85a4939310244d6d861242644a24afd0cf237e4be24a9c1010f2d251602d823f0556479246ec7630d7617d2469c5af09521752275c67b2d0513a629f86e7098a0f2c33686352a0e59648a0949f289e500c442988903ee080427484eb0396070c16b91d4910363dc3e7487f820e05a2420c04d2d41207602680a490375efc64148198cce0a8c25995428c5718ac5c047f78cf256423f5c66d22091f8e015826505922ab229cc1fd0a720c323e8c7d10fc6395c11d90008fc7091411c8e548fa33fbc729823f1fd91ece02480728f231cb4b72478d8cde58c23adc6e7221d19661e695f28c370f8caf646098d76441a2fcc737092d15d637786b90d6a34fc6148571973607f4ba983068a73532c2fc45278cda52ba23cc029003e04b2225c4270c225022224d90b150d10be268912a87e730c49db8cbe874f5f84331437b8eae0d6c1d143738bca19221b8c66d0c42178435194f70be909d613a87eb060d0cee1ee98da8207040c93443278cf6640414e867f29f10c8e0fe8ba0851f11549a4426d8cfa5f3a12bce4b1f9a08ec7e1421f893a06bc445421d81d2112a10cd81d2f920d9c1b48a46842f0d6c1d24211808e4d72103c49d01c211842b2815b0f6647843e98783088a002404741398e6e411a088c0eb26ad03ee028980081971a3c2598666817f03c41419472815f113c007c6792721001e003830f042e3aec1088eb3001e04e405792351d7256a4ce24007800e02be07d8ebe800f085c75d800f04223acc09c80bf1d86001c75e95a91d7207840574007817e3b0c10b8ebb0222084475983711c3e04e406c8007019607a410c8eb524ea00bc01a8eb904fe081a05fc13901f23b2410b8ebb0222084475983711c3e003c05f80bb01b20aecbff8ed100c61dc4c329594843351dc8b3919d0b125c5a10bcec10272003c1558ebf056e3b0c1cb838304223acc1b88e1f0272036410b8eb924f21dc43cf800f0176572210bc00f056e3b0c1558ebf072e0ac410e8ebc8223003c1b88e1f02223aec15582b7056208ec75f8ec31d7a3ae476083970439044600780bf0272030c1b88e1f0196095c76182ad340e3afc76491e7043d03ee00782ad1d860aa475e82af1da20aac75d99bd21fd003e007828f1d7e0dc470f823f04323aea007c00f06e20a3c09c80fb02223b1c75b82111d66031c70f82171d7609b43b8879f23b20c8c26b837b06763b42191d4090bfe67a409e411184223acc1b884a309420442136ceb7042e3aec1088eb306e2387c147813901f63afc06c806304da0014762911b0bfe0e9cc644217842e04e406399bf06e2387c1478ebf042e04e406c80c7019662cc3bc876706463af4b0c92db1d850c8e1478ebf042e43ac87f861111b908661478ebf001e0dc470f8219334d0a3e10b800f017a0844759813901b2032406380c306e2387c06580f925263b24768849d051e3b3475d8ec133da3b0cacd995d1d9e182c8914217801e02f41088eb30272036406480c701860dc470f830f042e3aec191849f09363b4476383b9238a657476797df1d8a67ccc1f432384223acc09c83711c3e3b2407c8eb711a63afa10bc30f017a0844759813901b20dc470f82171d720a3c76480f91d7e556cc59428f86e2387c24e849f1d9a3b4430c9294842f04e406395451d9e078411882171d7e18642ba411182223b4210cc1e10272031c1b88e1f0462085c75f824b2a8a3b3a10bc139018e032c94986191da1003e00782171d76086412bd9bd0272031c1b88e1f046a46a475c8249250908661088eb30cb2003c10b8ebb04320844759813901b20dc470f805b23ca001401a81431d720c3c19342198272001c065807f010201f475e8ec71d6a07a4a3b9167233a15ccb8b4217842e0844759813901b20dc470f805b1ad635bc10c8ebf04ae0e1c14787710eee1de43e187671d6e0b8c0cf99810ce2222c03e9406851f085c09c80d906e2387c031832300060a3a12bc217001e084475982570cb20a3a191c2110cb23aca147c2191d7e084475983712b72387a12bc2111d6604e406c83711c3e01fc03e80b31d7a3ad4af491c48433085c00782111d6604e406c83711c3e3adc0cf91c51d820c3c1cb821900fe01f4cda421984223acc09c8eb7033e03641b88e1f00b656da10bc00f04223acc09c80d90192031c06183711c3e016c11f995d04763afc7678eb91d8203e41cb8ec91d6e067c10b888b0ee2086400291c8842f08447598eb7033e01fc03e99b7042d086609c80d90192030c1b88e1f000e35b4c1f80651d8a103c02b8ecb25c61c7c9ac83b106925f9cb01400f84223acc09c80d901920dc470f805b1d8606ac0078ebf01f23b2412b8ebb0622) (ReplayFast.packedGroup 6 0x1c342cc88c12782203cc224a3986b20d7408b81eb062614f427b874514720d6451d835906ba045c0f5831318ae4edc2aa8cf92f7e313a9dbc74518ae4f040a6835d022e0d640f5831306fa4edc66f8b072ca662348b7d16f1a814ede1ae835906d21bdc45e881711d61d3433f813106824ed47c64c5786ba045c098835903d60c4c1be85ab0682315c1b48f85276b593452d4c5799be594ca0a4c4f86b2045c1ae8cdd18ae0bdc3a293c1029a58dcc534a3994722b74b568c4e94731bcc38694cd118222fc8f1880f21ee0da445e93b711750c4e3a29407148e0c4c51c8a2298832bd465896af199128e652c945314722944b3289de86270df429e8555068a0c4c5f18c4118923ccea2996688627288c09882f528a63ccc7c2831306ce4ed4664545393be047c52653d7a8a615ea75ec36105fa3af44b041eb822e19bc1ae83590e8a1ce40f541438936050a93cd3850a7508b62cc969e83d719b40f5822d18ca2c3c6688c191a2a047cb3293fb1a3108b6116845509ee15ec2c0937f0b32053493c8beb18da2b9c62293d718ed49e64b088e30ff6203c45e8bfb19566134578422d89ee33648eb8c8f18a6302408f9589029a4f6c45e41eb9a4633d427b8d37165a331461b8c7f023e5624b47814d0ff2482cc29411789ee1d141ae947b022e5d4422a8880822f0d640f5923d0e7e1d141ae947b26621144a9694810e0a13dcc1692792916565c30d9407005a5f9c9f28339022e08b4b3f548b8e8a0d7427b948b1101523630a8338a9171154a3d52798e8a0d74a3d933108a254b41fe523d86b20d2a0f5c359068651ec337874506b20d74a46837d09ee0864a4588d920a240640f58fb3270a04149a5857c83d74cc4a8c8e8706ba099c07181eb0ee21dcc3cf877f027a213407e8f13013e04b20f5c14524f2424c8389623247a07ac0f69360a917140427b95972bda501c23e948aa91b13dcc7c857b0a52565aa45c37d04323e1480c8fb31e2603fc992548189ee4a7c1fe547b8cde1ce4a3d994f14f951fe3368a78a8fb197c36e4a7d945229e453f8a7d14964d1c4ff547b8e8a0d74a3d854f0aa2194aa3dc4f70a364fd4a33c881083a5b72a2fc2b70566419aa29c4f727824e1489b544d86360df28bdd17b2b1923160f988c4a86b05ccbf9543386c6237aa11c1b31cdd507e5fc8c072b1a30c2a0ecb01023e3362a0ad88d1e95502e4f681c92e81501e295938527814fc669b96b116594f86cc5998ca7af604c08f985510294ee63a2835d31d20cc29dbc14d27ad330e5fd8cab19722bc4b578cc28f4b629c1a892e90f4a47fa9dad4cf17fd340e6818580a737044c0b6538386d222ea1ddc19d07754e0633996c6914318844505369833a61a24e4c037139149b60cf926ca6c31bacb49445188a24e6a9aec0df316d4d5e33698e4a68f18ecc7f5345833e660299fc0e531994cd61ad941ca55b163c956532f847e51fa990c45f340914762c5851ca41f03e408d45cb8eae483a243c5cb090d0ba607c82e8a543020c95045e98bd2630298cc0db31594c4e01898dca5ff129ca0552f782e6618a76dc07b1db54bd627798ec82df06c40b752db81e664622b1c72d0ac54b5639496a8a59b13dcbd952bf8dc24ee2959c6e52d354ab639c93faa5471634a6f529f86025baa1cfc39f2bbd4a5620c9308a313014c8c443bb81ba6502198c12d02620154a094237805200ac198814b01a20fe411b4331865a0cc41dd529384d66312947c051076611f41f4439b894e4aca162c1b32895061e0da8107030e0b121cac39507361d1a2f3c12b0252179a942c2cb046947061d891c0a5031b8445b88a3112a230438586b50d7217d48bb83c10232147a14fc72d053d49d61e6854127e149a63708763276a224c35a950ca4a7593c3874fcd8392578a760c5511f992236760888ca497507cb794e7d8d0252ca37cc6f91cf949262c987ec91571a044555243a76a1c2435d951ea477191ca7a52358ab65052868c66f21a148b6340889f2ae514762ac851c86f71d5c2c7835b28460dea910c4e71e7e15a490ec1192ea9486ec0b82a4a41f163c2eb51f38d260e2a269c5e109a544fe33887628c4b1b8c31285e10ce644fcab651e7a4865fca6a0c11f02f517de2fb94cb221d0bee6a081531665046e25684e0802b08e40eb805f04e600ec03d87cd002a1dfc3e3875d0f12538410182fb0cde046c8bb51e399be047c58351d78cda2c028ead7b308ae035c8e5c5b52fdd471637486fd077e1b72450c5e12ae6228430151c38cce19848dfc2c90d1d22ae45586a286e31a041b851b98b22146a8d4c07f2439469e02a9312a34b62941dd515f9042493a302c68128ea2284302512b80aa4bd2887c2f70615441e0fe96bf1169441619b833905964b7a87fd067069a41c282fc5512315411e337974aa003178432c4ffd8dca4f3a7e6c4ef27be146c7e1c05507620fa27dec6f31f5f1b8491d4f6789865e627a3c1c925593c0ea0188a30b825be2768c1fd0cda1b9445b8763228622548b685072a2a22d2767c1fd1d893b3627b93d49d971b9c39488a321f65af441085bd07191dbe37782f7244e3ae43b487f90b7a1dba764c03d079e62740474ec58dce22dc398889510063b12763c67503fe22443fd8ec5b1c617da761c2f70e521d14bb84ec190525fca75ecfbd11c623ac3fd880f1052)))) (q (q (ReplayFast.packedGroup 6 0xfce1ac873f09ee45241ae944d029a05ec08b83f3185e2b5c6068c3d17fa07241b187291b5649fa1f9c53d0dce0fcc25fc6e70e5223449058a653026295a1f9cb331a9633e46648d1303921cb4b2d42878e5a40b2140c74506ba4e14a87816509ee15ec1dc853b0a7a05340bd8359022e60b439f85e5330e60241799271050207cc14396cf320219fc1f98b7f2bb21ca466e88d10e62482c401980f060e2ff21f9c3f31aa2344c53e96111a750fce95f8803060e526425f428182f605941ae873f09ee4e1429d87452a1e1794cc38e6f036649c49ea972f05e614f42bd8441029a0d6408b8c35063a1864c80825305020a2c45483f3213229f495f881706ae2ffc66294af16cd29f65d582e119f122a6938853d0e522d245bf81190a4229f41e095d911522a6a5bfc7292bb2228c8bb8821185e2b5c606900117f92d261f290a716925764b2097792fd92d2685490af20a22dfc7894b0381ba024246fcad72bb22b62228c73f2919112e1dc84af270a112c8a494230665059627b874506ba4e1429d817b06b2158439f845101a203140cd81651d9a237ca8785e5330e0c1400e81ef22760294a5a48df86fa153c2108131068a08648548f851f6642b480c849d0b7e0e7a40dd30511791ede3db8c491036612a3dbc7b7117a614c67c47b79992324cb688af28d635764b4b8c4a8cb30d84c53445189ee1d142bd835d270a14ec39f81371cde114436e44bf91be2fea228c35906ba0df40bd85e52812153c213834504323e148578b810c425492116d305309507ae1b1836115d505ee1ae817b0dfa13dcc0a85ab0aaa49e20bdc7390e8a0d740f58c91022e0d64116817b17e22b245ff8bf517f21ca4c6c81c910420e441708b4482f70d641ae811703d608b439c87451922277c2288cb10dce0d7439c87451922045c394873110061eec4148359191232a40e486fd09ee1cfc1c882d128a606040bd9177061a022c0a682f303e60a6ca3e87ce88a31ce43a28c91045a277c3738451190e325464687290e6222dc25f88030ed63214ba788a71606187c34090d088a31ce43a2822d13be047c37386fd09ee114445b88d72992225443086c30d8a142c29e87210c3e1ac4650865919711ac6373873110520724abf89f888a3047c3db87290d7e329c65f83090392589440092b303020534444846b29de15f2116c7390e8a324422889db0e5a302c5a4822d31b220843588c1b182212fc61846b1ad6e5fca116c72d184a30741b181c92fe649fc410881f0d5a1ac440790f70ffa08b4c074b49ae9e42c46108c2529022d22858c72d0dca636441088e3200230b4bd38c30a0030724ca497f305c22d4a605cc03180e301437288b7112a12fc600974f114e3024605861f200112fec6c88850dca0f1c25f853f27fe17240bc950088a31144648c4f72dda5d44ca7855128cd114617b86e70e5a1144a6490b088a3279c396937e83d71bf439c81eb08a23244390537f85ee5324372913d0e6245dc414965313c25494bf981fd0b6d4ca6c6c882113b628bc51b9039144942c6a5587311052279ccbe8a5b150640e60e497f2a02f1b9ca715011a02e404434b9038a02f1a8434a9016a1271b64882445186ba07ac648845099b742a48498699216132462aa85512a5a1bf427b835d0e7e4f54ac485b51cde059c00d9329290a459404c84e088a307aca96874508a213dc39f8c910b6a56247379148992313dc9eb4b039922336cc198b028b67047ca5543138dca1b9c5a441ebaa5a1ce4ba7937f114d045e39c866f062616cc08b81eb2e9e229c9bf947ea82b0a6ca478e64a80f19b45c441eba76e1cfc1ac835d03d60c4c2da940709ee56243829414a6ff11549bf548186c655baa3dc66d154150569c28e6f069644129bfc7450e864d64211848c822f4edc18985b30b56045c27b937ea8174ddc24b540789ee1794ac48e6f2a354ede337947ea74f1934391537f86ba1d1422884551a06006c1f591652e1a52128f3d3f1186d315e17084c51f9930d61a5833298574e9cc09431383d60d743a281170cde0d641894a398e7e185419e48df986a30ac5698c09186e072451d45c5b31e34da189c4f70af64f049c28a150626155422a866d1a46328c66895251832502c68c43138a7a115433695251a423454b348c1883d707ac29e811706ba0d641898a3911be17141b0836315d6654c08f966910361554098988d06823d2a2e2c35906ba19bc08b81eb0626237c51c837d0e8a501c29e87390b8a315c2dc981526fe16ac2aa85d9029a0d14098984b1f663e14408997d033e54ec4618f132796479c23d8c669d7b34c40e48b1a98af17141ac835d311a171446f8a3906b20d7408b81eb062613dc2b0874518ae07249db984b029a15f42cc8ebd13b94ede1ae8a3913ba479e4078821102e23ac8f9967298af0bdc2b08a411d7a16640d193c1029a614c408881722da202447583092fee59cc627c4a5073d17161ac835d022e07ac18988df05ee28e429e84f70ac21d141c68821104e1fec40788890612612c0a698150afa16642e28c4f023e2ca475e8ae4989f34c475e8c6a91bf237c5104a3ba3ce4f2a46fc35906ba045c0f583130a7a28ec46f8a36947707ac51d8555146928ee517835d13b607ac51c81c906b20d7408b831306c20df41a0901894730d6451c8a2491bf1bdc1b4874511be) (q (ReplayFast.packedGroup 6 0x5ec08b84f70e8a050c380870506fa059423786ad0e5216cc14f86ed097e1d3cbb98ada8e9f3b0caec44bf8dc20df425f963118aa188c9f046ed8dc2576429e851b07821bb425f836706c62f8a376cad52a962b4a14fc6ad06b20d7408b817b02861c140b2846f0dc21bb414f95d917e22f9429e83690e9e4fd42cc93b8853f1ca427b8745053e5dcc61f45b38d5a0d641ae811702f6050c382816508de1bb43c886ad06b20d7408b817b02861c1423787010b651e463a2872909ee0a7cbb98c428d5b0d641ae811702f6050c382816508de1bb43568c31053e32fa356c1430e0a0d641ae874509ee045c0bd816508de5f24356429f8e5a0bdc14f87908d63602c5ff46ad8dc20df43568ad9097e303a356c6b1192a1ab462c46b18dc20df425f8af515d61ab63969772897f5aac1a28df488df11bc5998d4b187a33e46648c8303921b9c25f446f95365efc394837d08de1ab453287292d562232356cad72d563032237c3451be505960a187050e021bb40bd835906ba045c23781652c661ab435888a90ffa1eda454cb05111b2bcc75f8ae88f6f1ca43db8541275d1ede7658afa8d631ca43a288a311a2208490586b10ffa1d3c2cc93c1029a1edcc2593af0a8232223fec7292f7e5f049d746b18e52228c41096ab20725efcbe086b08d5b1ca4b1986ad0ffa5aacbdf97c12bb11ff656b88df0a822b3a356cc0d2bb21504602446f86b20d7408b817b02861bb4380870502ca11bc61785b3985a2fe4a5e8be888df050c382835902f60d7408b86ed0e02059439497b108de2bbca648ca888df050c38297b106b205ec1ae81170dda1c040b2872908de53245938b2515ca411455b446f82861c141ac817b06ba045c376870102ca34bc6968c6b208a2e420b2c16518622ca465f8d312f621cb4a644165850e58cc0b2872d18822ffa0b2c165160e303c9e38cde82cb059456c96b5163505960e493af24fe1504ca9414386b20d7408b8165028611bccbe85b288df2ffc612872d2651050e0b2874509ee050c2be859902f60d641ae811708de1ab429e988d153a1b84a71872d14b11ab69fa8119146e16ceb378a58897f1cb41b0927e88df16645998d4b187a33e466481c90dce0bdc39694e3053f14f4bab93f482cb050c0bd8359022e059414f8a6508de13dc52b8ec3146911be394874509ee15f42cc817b06b20d7408b85b306c611bc35686e70ffa30bc9258ad688df1ca454d88a3110a5bcc4f8429f8e521d1427b857d02f60d641ae81172c661d8c8b6829f05030a04649429f86ba045c0bd859908de295cb19872906c65c7c4f89633039245f434c829e88df58cc394876322da34bc6178cbd30662c9a116d16d05010596394874509ee050c2be8599022e1b84377822d114611bc1ac8165097e08b42a08a5a897f05941ac8a47022e12fc08c93f50a7a576225fc16506b2289417b8729022e45da237d3d32c5908b61ac8a5f02cb05943a284f7028615f42cc811714460d8c87d41658e8a13dc0a1857d0b32045c87d963106c605943208b6282cb13dc3a281430afa045cb5e96310b321b840bd8729114622dc42488c121f61bbc3e784411d6e5ad429e836309ee059452693310a360f0465284c308dd05961b18a4882870d641ae8117029a05942cc9607045a1b840a187291146221447184bf08962234b5e853d2c624fd464b83f5115215043148cba915318a4656488da83e2b24b79853d0a824fd45fa44bf822e08b4370835906ba050c39481650b32581c45188e3111a12fca0f95d90a7a15049fa8c04911b2bfcaec853d0a824fd457d44bf828608b408b87290dde62a41ac811706ba0594b03822d028605342cc8577097e1b8439488a311c6564c377874327ea5b9433f854119126214be644bf8e52323417b94c92bb25bc466b42b3ab1a4934c09414394b208b4370835d02ca16d40b380fd0aee581c2cc9385029a05ec1ac81170e5a234490584bf19de303cbe6984b0566050c29e988d29c5050e4d18cef160e1b8446b87b9114622149fa8cdf3306478c6a096971e6a170c7cd81a1038e050a25fc117045a1b841ae872d114622140b296070b3212fc6188ad92de614f42a093f5184912fe396822d0dc20d740b2859906b2045c25f853d311a538c54e44bf8e5a045c1ae822d227a07cc37088d124160534c25835f2f9a094c17b81650b6a39bcb03938509ee4fd425f8b2903d62c6c2a08a392dad12fe37088d70f720d74a648ebd02fa255404582d1053508b61ae81652c0e16640a6817b06b2045c1168b331a9630f467c8cc903921b9c39694e311ae14f43dc93f51a8234ea116c35d02ca581c2cc814d02f60d6408b822c88970d8c39488d10e9e482c35c980e845b1ca422593f50a7a16cc11684bf181908b61168c2f15ae5bcc0e4888c845b0d8c39486e7045916ce65e8c9315e62ff40e4901688971ca4b1988a30ec6234446b88e322da482c3dc844b197a324c5798bfd2dfa32ba225c28107e70d8cb28980e850333749158c0c82cb0d749c2814d02f60d6408b84f70a7605942a78281050e12fc143872917fa4ca46114287966630f46648d3b0e5a16ca140c4f706ba4e1429d81650a9e0d6429e817b022e5764c46834b026265f47a5416582ca13dc3a2857b06ba4e141dc84af0a76045c39f82810c3e112c1f996310a7a296430f8117050d) (ReplayFast.packedGroup 6 0x4c44ef856f1e7a1edc71e85dd00b601f41ae89df0ade04c47a581c502ea293452b8a4f000e150c0a8985d05160a5c14992db1f123ddc7ae8f7d1f0e0eb40ec8043048a50fa3dbc35d0262045c0b5856f1e7a1edc022800702ea3d2a3dbc03f0a7a1d1439c93150bb90bfe1ac87b71152237c47f87390e7e1d141ae8117007e14f417f93ef02324bd447783090ff2200c90588cb15122b5453e8b0495ab0c2440188cb0ff221bc9198b0719ce054c2eb85990ad21adcade4a89992a48cc64948ff85e60bd417b8a8891df237c45487b706b223bc47f82f305ea2a26a358c3e91ff0d6439f874506ba045c01f853d0f6e0bfc4778c9327de0464454968122ee323c31c86731d763212477c35906ba045c01f853d0f6e4fbc08c873f0e8a0bfc45488df25ea0bdc91587f9241623bc47f8a7d99ca33e40a9984b2f7e2556bea812c91ff1edc9f7811906b2045c45482f72d0245dc47f933112aa18ec3398b6a92ab19bc66848ff91fe18ec3228cca91ff2da45b948ef822e5a041ae8359160a45dc58086390ce62bdc9988af891bf17943db803f0a7a56ac39c874522361772454c35906ba1cfc3a2803f0a7a1edc17f8c0d181e22a43198c08915358c43368c0885ff56ac9f792f509de1bf417f9838911b33645b688638cda3b3a3dbc03f0a7a1edc14f485982a6047c8b747fd8d1a4e423dbc11706ba0d642cc8a5d14b6278452384e702a615a4439916d306628923b2c1530ec91e460a984e70ecb5ca4915474f82a6139c3a741eb83d61f023a7d873314d1ab60a98d6e85f30334bf382f88c2f047c657446397fe2bd408f8cb088872fbc575811f18e10dae02b92e283d747a4974415783d6055c58342f98e0a47749f2415786d22b720a1c0db263d00fe2dc811706ba1d1439c826702861ab4394803f25ea4fbcad5812d023203f4082810702ae36947d2805d0bba0dac889911525b616647f38e4f1dc63efc04080e3006204f40cf87a123d21dfc3e08b0303a6119c22587311446293c401844305f21d720abc03f06ba050c0ab811704ce118a2d1c60726c1118e9f792f5025a042408280fd004256ac27787450e7e1ce42eb85dd0b62444c88a92db2236185c8e0845d099a0a9c2318fa92066398477c805d034a168ca78446380fa05d40ce8ed51e523cbc71784a301c6472201fc4630a6e00fa376ca81023e28b201fc11706ba118c2d8816b0262055c0a183590e8a1ce43a1803f07024f2416785dd29226174332403f88c616c42d7815702861d1439c803f0bb915bea298a22862311842b7403f822e0d740b581310e865244041985d05160a5c14992db01e6035c01f82cd0cc900fe376803f1f4a3f7c7e98fc91fae3f3c11c936a807f01f40b981011f5240ac8198ffb202640c4805805d075a00fc18882390ec91bb67a88f411f263d947bd8f831eea08e45ac46ad82861d1439c85d7146e055c0a1811706ba1d1439c82670b6205ac2ee8a5905ee1ab454a81530dda56ac098997d1e811bb6b409113222a4b6c7f38e4f2bce52447718055025a03f40828fa5027a1e843bf884d08ce45da356ca590286045c1ae85b102d6055c7df81531529168e39f84a32076185c88d456f8936455225fc3ff00cd055e1ae815713b50bfe8ab82fe82af050c08b835d06b21d1439f873902ad118e39c87450286175a1e1c60726b10dae277911d283505ee81f828082af27a44ef89f313c2055c37e983902f6455c27796ed2ea24bd417fc53b08f2107409684b5021245220bdc6e713ce139c39585d70bba166417f885b10e2228c0bd85090ace278c23184d113c90bfe410924f05c2275a0bdc9e710b614241e589ec82af27844f8981f2865050e2dc811706ba15542a9854d028605ec17f836b097e1bbc38688c1119627a44f389df11e223bc4f186ad101e216c41482810a12048417b83631d7228ec9278157078605560748154897f2c7c2378b1905022bca1b5c72915ae2b2437796e50e1a0d8c46590f910521a4c92742ff82f6050c2aa854d022e0d74133836b145a288c51a836302a635bc2d185a10dde0d8c47f8a3b0e1a43e40e288c1101e603c1aa82ff056a46a21b5c36b08de047ca298c2b02a62a021b5c36b15125c24526436bacd22a4c52b8f3f05ee054c42c920b301d05ee2a6855502f628dc545811f2cd22aa20bdc35d15b215541ae854d022e05ec58d42878c7e40b20bdc9e902f63ccc579417b850205ec2374281aac63cfa0bdd6532cd105561a9835102aa076499b41438a9a155408b835d06b2050c4f0854d181e05ecb568cde82f7155467c414386b20d741338a2514ca278439496330dde29744848a5b148e054c273811f0a164f3c42c886321ee21bc90587bb100615b42b4856f309646449de910f0b460dac233803b01ba455208bc35d06b2045c0bd81430b560a1c14f853d0e721d140b28a670e5258cc3b1916d2bb20a0214fc7450e72175a143c143053e14f439c874502ca60540a6835d022e0a1c37684bf32fa30aca2946ed850e0a7c29e81170b651ab64f989db1856277a2d9d635097f576451b428786ba05ec39c87450286059414f8553302a16ac1ac811709ee0a1c25f87052a1e0d2c098938508a239bc0d983330c3211bc7c644bf82620df41a297bf1f0a11be54489f1023e28d214fc7390e8a4fec0a141658a9a4fea0a1c35906ba))) (q (ReplayFast.packedGroup 6 0x563a159c72d2ed50ac60a8803f022e0d7454689eb02a630ac54e4151822e0544158872b149d0ac6370966114a505461ae81190e8a14f49ef803f02a2514c5fa41518a822bbc08f8bf882430d7409089df0e8a0d641ae8121148e0c3c08c803f0ade29449ef81c90a7a08649df41218de61b8401f835d06b21cb4090815132fe5984b7282b1023e3022158c35d06b2475a0a8c11706b20d74090872d02321b84158966102a22c02158c74506b21b8429e93df05622304c698b6c8563228c14fc66d19b10546379870d1182203c18781510432629a0a8c15314b9048617e86f304ce0d8409090f3277e3d3446088bf2bc2203c40287a1053e43b2090c36105fa1bcc08c803f06ba1d14133853d27be048440790ed314e05441c694a510464ba440487a1053f0c5490081558562077412c415186c2048440798a70e0e05cccc9412186c20bf439686f30dc2201c41088c123020c5418b838b0e1618a434e93050f4900fe08b835d007e0bfc53e968102420a7c0a8811927de58cc0aa830705650d3e3cf95e0860f14f41b084430e8a1ce445185d70b32241cab842b382324fbc0aa82b3207e2c6a159d68102324fbcb1982b306c20bf4477811f100e20844609181172d0ace1b0853d0e8a1ce41a982b315b230a4612981f0e9d0ace37983610a7a16e4221880f21da629c1598acf15a2139c451834f0bde2b4a17dc4b308b50ace17e86f30922054c0b997831222313ca52415582324fbc237415182420bfc14f836105fa1ce43a2803f0a7a054453e811706ba055415983090ff21fec87b88052416208487698a70fce0bec37b97412f7a2584bfb924f094a0ad4bf842b3987a309c56b8153117a205c475981f12c1055609082ff053e045c39c8745007e14f4b40835d0dc20acc1a981550de60d8417e853d0bae1664ac688e511d6230c4048829230218a418344438e8a1ce4471981f2b1905561b08ad91852054cc538817101e1cc4410815486a71bcc1b0870b118222fc2eb880f21ee1664c53958d15b2054c614430785fa238c472880f10120c543d2831685671bcc1b082fd241a0c24ade87f910061fec402920b11962084b8991810c521e9214fc121022e1ce43a2803f0a7a0544b408a7d05fe0a7c1a986f305660c1c5ff82f52b7a45dc221863f193d110e9988cc50ce6329a183c5d70b320d9c8c795af11c61fec319968f17f50ace17f81210e721d141ae803f0a7a29f41ac8151053e0d4c08b9633060e04c415943af8b5e175a1a9ccc917fa531c3fc85d721ee5e2a183c6f32d020d9c3589953196e2bd417a84e7298e56f4a6487f90d8e17bc9f042b394fa0a7c1ac815106fa0d0c7c2429f85fe00fc53e8121022e5a041ae811927de118cb1983670dee0acc14f874d11c2238c47588a310521a74bc4429f86ce0a7c2cc95710d2e56ba159cbfd0c2e2bca090c03f0e721d1429e85d705fe05441ac835d022e00fc53e81211892312cb40859905660d4c18388c086a7312c37794c116a90c1e5f186e7114619b4cc442b3a1f656bc8c788eb1052055634e838a82435a041a98363053e16640aa812122f62ba4639815310ee604a090c36302aa16e408c93ef024105565f38ac70d5a2fb2090c121023e110c63781730565048617b963306c62b8c497892d15d22b84377958d09ce047409088e311ca23ac45287fb101e21c441483070ace5fcc92783af02a9110e08f8c6902a6613a1a9cc7515d62fbc221815305ee48ac3fc920b04320d4a221c11927de110a477c2fd0ff6203c18498a70232054c9f788ee94fb05441ac945890ef205440b887711d65a1c2b4499585c2493a4c8c5b132f1241e34e95ae91ff0b8455d48ef9a52047c61447b78cde19b469147918462523c15f829a82a3054417f803f0a7a045c1ae87450e721edc47788ff120e175c2cc89f3152a2a2c3c88a36920f0d74cbe48ff86ba045c01f82ff02a21edc47788ff08de241c2cc8363231e23ac414924f2b5e1a7487d4907807e0a7e29e829e91ff054417f835d022e00fc3db853d0e8a1ce4c0f88fe91df1c1429e84ef25ea4fbc08c812d020a14ec2cc88ef11ff23fc373917b152651ec4f88153089523fe1b18a3513b61ab451648efa5ea4fbc0968303020a28dc382853d2b564fbc08c84ef0e8a1ce491587f9241627cc54a815330960d7c2ee8a3922351ede01f853d06ba1d1439f88ef25ea4fbc3db8021025923be08b835d0e721d1401f853d0bae16640a888ef146e65f44f98a950f222a2a477c35d022e1ce43a2803f0a7a175c2cc983902a20bfc1b1861f0e5a3b7447789f7146219b4c1a48ef8e5a23bc4f389ed1da2275a477cedd0e5a23bc5478a031da22a02477c2f702a6112cc07866d102254949ec48df86c60b84ab7924f170228cc454d4d3104111464318af082a3045c39f874506ba00fc29e81512d0260e448387b70c3e11445ff8b6719623b44662445188a2288a3dbd8390e0a1eda228c1513072241c01f853d0e0a0d743a2873f08a21ede27792f527de56ac8ab853b08f210742d797e7229111464fc87290c3e29347688a5282a305444c884510cda2632228c12f2c62265214bc6332c290a4e36c964a838b19b43378ca282a348f401f853d0e8a1ce469a870506ba1cfc0a884ef25ea4fbc23c812d2fce0414228910482a31ce43a2835d007e14f408b816b05fe) (q (ReplayFast.packedGroup 6 0x1cac3a28443180e114460283cb06a25c92228c6e30aa25bb4ca785a30782184430f939b0cda13148a18fcf168e08e4a0144438e721d1422197512dda653c2d1805522b1110e371872b0886307427383cb2b01110e62b89f682a305447df8fbb0e3e3f021dbc361101a19621dac11706b2297401f811702f628b45468a0303922a3c52782f703fa1da41b18a9482f7045c1ae89e9007e0d744f5873906ba04844ed872b02f65d3c5798b2b0cda64ac89e417b86ba04840bd89f0863760149ad417b86ba0c6c4ed872b02f6279c39c835d0e8a1cfc2779751329e0ed408c847907f65dbc8a443b58e720d743a2873f09de5d44b76994f08f201543038eed2fb905ee28083b502f6221442d85091e7e278c1e5952482f705ec1dac53f13c505ee1da859b02f62bd21dac5c3098a278a1a9c2e1098a578a18dc35d13b60d7409089f10e720d641ae803f13d61d144f0872b0e025d3c1a087230c3e0c6c55782f706a50c6e395835d08a20c6c4318ae686a72acc4948927157219b4274917729ba2ad218dc36106ba0c6c58582e1098a461c1c58253104a64043b5984886371cac43143159562475c7678b0085ff1bccade412186a60c6c17f82f7024200fc08b874324561fe4437920b062a0ed41db918d2b7a1adc378857502a64ec42b6825308824ccc6a443b78c7e0d4a1dad22b1006232c1da43158636048417f8353007e0d741db8315231a2ca21dbc31b02420bfc915880311960d4c1dac5452e090d4e18d82ff05ee1cb4090811706ba0d4c1da83b70886278c998917713ca19cc4f64443a4561fec41088010f720bdc3969039300e45dc3368d3e876f0c6c09082ff076a48ac40087b906a6045c1ae8443300e0eda221c12106360d4c1ae96a505fe0bdc39691770cda2c5a1dbd6a524561fec4108b13207234a21dac35306360bfc17b872d02420d648bb96a5076e0ed414f43b78cda332a1dac31b02420bfc91588031196045c1ac835d05ee1cb48bb87450e7e1fb41f0976726620edc1da8a610ce65a7466985e512a90ede91588010f721fe443782f70e5a45dc1ae83590de6533c3368b0119c233440a9919102fe16f4233856a876b314c3398c4c86a70c6c17f8121007e045c1ae835906a633a45918d3d02a648ac3fc920b3026351a1a9c66d06360bfc090966e85ff0d4c277831b007e0bfc08b8cb30e560ed464d863f076e32e21e2c6e12b410ede37096610cda14f494043b589de153c99881c5197218cc9404353863600fc17f811719661cac0908ca906a619b465c43538dc2228c3b188c122da2174b5c8cb885ff0d4c090831b06ba00fc1da82ff0a821c1c5b0852719850bfe1ae966915da072417f43b586a60c6c09083592d4a32221a9c359148e0d744ef831b024207241a982ff85fe0e4492d88210d7255aa17fd6350d3a0724b1a870f1192222417f43538e8a14f42a284ef0a360f0452493311496294cb4c83f514a90d462cd8c0e86370a4c01f811706b204845118a2d145e28940a996250f72209c81c8a36862f1a747e642b38a823cfa149c35d13b5076e2a7813083874454c4b415182da045401482b2824304840e1811706ba076c0a886ed15a1076e0e181211455054601f81c3145e054438383592b8a289418b8a36824300fc08b81c302a2048408c83590e8a4f7c29e81db17d22f9c5f2831717dd076e3a2835d022e00fc08c976709de14843a181db07b60a4c159c705273605acb3580d3036628e41fe429389de186c29083db2ece48e4bf3828b052651aa145d7e7005a17b4a3541db8e8a0d641ae8117007e04640a881c309de14849ef853d2ece1cb414581db07d2006c028816d05660c6c60a8c17062e306a18dc72d056228c2159c70706ba0d64565834b0789076e1ac81510e5a070c3a281192ece4f7c29e81db0517300460182b11811076e1ae81c313b61d0c08c874509de14841d983b70cce0a2c08b835d005205b439f8705076a05440e181da856318e4339926883b704641e2831b1de20d8c51b41c38386054401f835d06b2076c280997f023e5074558863b03fa5f420edc1c306b2076c53081190e8a4f7c29e82b302a1076e1ac81c319b219b4a578b6c8387054408c86e1007e045c3a282b12ece070c08f81db06a20c1c0a98d27295e2e3a1a8c1c302320ac43a297670cda548a0edc72d1a562e4431d88628397415c84b823920f1070e08c803f06ba1d140e1853d27be072c59485411635072e08c87450a7a4f7c0a8811706ba0d8c0e585410ede2ad40ed859b1625076e1b1958d2b5e23ac4148247249d072e0a8803f06ba2adc9a38b228387054417b86e1007e045c1ae82670386072c49d8b2906c61bbc51d94332796168475c8c2b033a2304465880f0ac620a41a881db249e0aa407491a883970d7408b803f02a2070c18b81cb0e1e5b8459641cb86ba054408b803f03860c5c39686e11182232446588a3111220a4b21835d007e0d64c4641c385ee24dc49c8b1d16420d8c51d94332796167461581c303962304465810102b6203c41491e106a263cc92743178b3650ca18ac645156d0c460708310860f1cb4ca4913d0e625f3416881f30f76094c14d808b27510ac608c8707007e1d14158853d27be52b217fc69f0b910ac61ae82b102a20bdc4f6835d13c618e4cb3966685630ac40a881c914760acc55142fd898a) (ReplayFast.packedGroup 6 0xf4e283804107a5159e0b8925889fb13fc27e802c885f19f4217456396820b7c5ba45278b064ff2290c7fd2385142626c906089d3013c10644938e521cb46644491a5ee608403144738cf617b4130866287330e64bf5446d80ce4c4c019800688c71b9c08f95be88a310accf18611005625b406382308887021c2394415818a034c27043b78dd64d021dad7f922610e460d181ad1f550d5eb618b5303f607f45dc42fd80960fb2116c4f70a75018e01980e300c5071e1759094838303e42704181a46e09420bdc6d50db218720a8c1fd0c6e39aa090c66f11a1003e22a800e822f18dc767403f86ba1d140908151038e05ec01f8af30e5a0bdc08b8b19030219b4595418196561b9c3b18893165e5d5c2f084ef2ece148458683c129d9045e0bd812106ba1404237812106ba05ec01f81c715e608b491587fb104223fc9278b32807f00fc090817b153604840bd8a5702f6048408b8a93038e08b40a981c9024207040bdc22d038e05441ae87450e721d0c133817b05fa0d5c1c88181149a1ce41ae8151038e08b43a2817b05fa0d5c1c882670e8606040e48153309e2a2a0c0c1c910b2047c27381c90e561bf437383b51002200c3dc88610e62060479f850d011614f429f83c108da1c84a538131149638cc96b8496876b047c18689f903fa294a1c8c22d06ba1ce43a2815102f6275c4ef88df13e50d5e08b835d13d21ce43a2835d02a205ec08b8a8105fa08b408b835d02a2071c08f81c90e721d140bd81311e960e441ab853f1ea21c7c7a98a910c62280a1c8cd810e72229c30f8a0310c62a3a1abc11f03923264ba08d0685fb045c01f835d02a208b40e38267151a1ce43a2817b05fa32ec5778ca9023e2d8c65c83158bc2441a17ec72b0dfa1ce417e8b152c5e0c5430f8b2310c62ada17eca8302a6139c08f8859306606fc3fc880110de482c3dc8861274a15a4c0993bd0a1a1284232803d1606169c43d877c845b071c0a88121007e0d741ac87450e7208b46468aff19da33ac0bd8cd7023e0bf467443158e4214f414042fd8bc20bf45b8422d822e0d641ae81c702a204843a28739045a339457e8ce3191605ec66a811f19c22dbc2f082fd83fa189c33685f6845b0d640908a650e721d141ac835d02a208b40bd8a5a845b1cac1ac835d038e1ce41ab853d045a1bf4390861f148e0c540a98859306616f4bb087f8845b1404090803f022e0d741ac8c93160a054c17e9469045a21ca1abc35906ba071c523964d05010a4ea5c8f3e838f0d645128151007e071c149417b82f6653a0e3c1c713ed0d4e5138a2f0a7e28aa0e3c2e1038d0c5e395872d17ed05eeba896ed02f611e420e97f8853f1b8c3369170838f288c5178a3303920e4440f90f72f4e28da0bdc6fd09de15440e3416d82da05ac01480d307f90546090803f022e054414f8c2f184e05ec2cd8c3c82f704840a8829f17fa05ec08b8c2702a60d64606803f185e072418b8d6b28790d460da816a862f2ff4606836318790bf6bdc8cf8853f0d640908151053e324c0bd811719ca054c01f8ced19f20bf43368cf2860f45cc9e842fd86b2324c39686e72f9a2344129874b0cfe640214fc17b022e04840a88a9314ae054c01f8a9b03920706c278aa882a305ec380803f022e0d741ac87450e721d0c1da872b06a207040a8853d0e42187c14f82fd0232047cba883071a56218c5c843078e8a0d641ae803f02f60ed41a881c10e7205443a18117053e0bf408c9751023e054c37381c9060e613c3368d36853f1c0429e87210c3e054c17b872b2e9e0c5c91587f9100221bc3dc919102fe022c14f8b7110c633a214fc53d0e5616f48bb94690ad215ac2728441053e455c760853b223e124a18bc119023e5d44446415183820d440bd83b506ba0d643a2873902a20c5c08c811f2ea2296a18bc28114b62434ba896ed329e168c23c8055021254dc0164151876a05ec0e08351007e0d741ac815105fb48ac0a987f91002482c3dc9813311a46420a8c17b06a200fc3a28119023e5d44541874502325d441a8817b023e0ed40e081530dce1cac39c974f022e0d740e48a6b05fa0edc0a88a3e83830d440bd83b5007e0d741ac87450e72099c1ab81c1062e046408f975114990c5e52886e70e565d3c0e48353329e04c47a98a4905fb0bf4262831686a75d3c30f81c90dce105417e83530cda2d9220acb5f10c632720e3d1570a750706646872b2e9e3214262898113061b9c64786350cda218c46b944f2966500c44481c1038e0abcc4487f086af0d441da872b0e020d6439c853d0e42187c1ab8c8f10c62d721abc7390e0214f4390861f06a20ed4395803f06ae2d8c4318cb886af1ce4380853d0e42187c1a8817b076a5d3c1ae874503921b9c395835716ca2d7c33684c522fa166c5b343578a7a1b9c170957f1e06209c3368889193a14fc26285e51956171c9b091570b3262021a8c17b076a1cac380803f06b21ce41a88bf917e20d5c29e87210c3e2d145fd82e10dc619b4781435797e20724ba78bf306a62d121a8c7392e9e289c1ac835d022e00fc0bd83b51462054c39587450e720d441ab84150dc619b48b88821200110563718b4b0cda60d41b18c3086af1c0429e87210c3e1b8c603853f0cda131460291710e621d8ca0196ed0b4620dc40b889307820bcc2fe84150fe60d5a1a8c73902a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2263cd297038130d62af94ad219528f651e821b14f5308e61a8c2298eb17742eb80f918e712ac26e42078202081a637c36913e517262e48e2098d708ec8424c698c0e661a62cc3b12299312e2b28ea49857312c6158413080e103474d44f98bca42f427c802c98af55048e14c55b2ea65dc7ca4c4f8bca4d82626ce35047238da625cc2b189610242008eaa98973a8420790dc989350242464c4380520faa5c3c4c509822e1a620c4a909c130ae6158c41080610147574c419d4e102c8724b079a02130c6854a6994d2130c53645c98b9208ec5834a77898a130453b4c3f8b22125261ec58b229d30d661a8e790812420261ac40f080239da618c0cb0cc509961648264985f198c332808923dd30b610d8b069857437c86c84111d39309e02a83ea984739ec841840521093006600901e982f03748e74c15a0823c1413790669807300c20a91ab09c1304623594a6981f12a40e04c0d806600c40034c0b81c6074a603c0f926f12fce5f98c070822100c7444c079d26101485d4c0381aa4822600c40520352ff6bfd833897e74314746840b21692fc63ea82508beb1b9445b8895079617d4360949e97db0ea41d1942505824dd25f4c45f08d63ca25f3d813286a48aa46ec70b1182230c44888dc8a1b1b042864471898619bc86894fd08e21aacc4482af034647425f2c08701060a8a5f1d2171ce9278617a89e097ab4fd45474bad85ea57acade4bab945615045174ba180a649725c7c1fd2d652dfea928f4a96f7485ca8c819896eb08fc8074b71936a60041364b35966a65440fd8bac96df13145ea4b6b81d65c2a5b4d6b713b52d964f6968d14c12d4e06d8b528b5b160c2d646b78a821ada5b0c3592f41149e2aa8526968f1bd45a34b5f81b64a4a304c6b30c112cce0558b3296570ffc59541d181d6074257ac7572f0914462888af496bb06cc0b546c78cda1b1a2cec07d0b392d6637391709033206433148dd8dc623725aac05b23c925160728944913f18dc44f4b53807a4d3a5a5c1a930f92d2627b91d4968f18dc9164b4588ba2dea304c72f0c112d061688ba0966f068c59b4b398b0e395a440c4f711012cce05a936c965f03a4cee411183460442111c23b0445081e0d4820696571044c914b2581ca49da0e8c1a303a12c86040986e963f1cb489e4b1d80aa0fb253ac3cb079229d204bc0972bdd2c6639a873905390bc614882f0962b2ce416f8b6c962729042a08a3e82cb1d5c0b24b0d8de61bc463e4b0b883614ea583cf451db2651c7db4b0598f615046384b038e0e2602563cac727e90ede33e83b6960357ac742458189de16142bd8581156216d47374aff8dde1d3257ec54315092bee078881c95e3523c5784af9809e014c0cc437f89f60dfa57bc58f0eae45a257ac10b2f852bce082833c95e308c415f829c95df031c06a84de87270e4c98345ad8b5a1762576c37f02592bae3f6854f0b0a2bac29d43a7a91e0e9a575c1bb2e712ba606380a495cb1cb4658437f8e0a0dfa54cc9ef03922a62571c1b325c92b8615f98c695bb5dd454b4adb87b25f4a56cc1ef05392b5e2c1874695ab60a496f4ad389ee472a224c4490c5e188c5034ad183e21992563c4f10b0a220255cc35b2aa92ace277854f0a3d2ac637584f10db92a561f08a95087d2abeba1802c952b011c28f4a93809a0a92548c03f054513a614e84e905412a2697a8a8889c71bbc2cd84e2951b4bd42a68a8987d256aa53ec1bb01ad292e3198a4a899f133c2ee4a5d8e5a536a1ebc3d709192956913942f249d293e337906e843f0ab410f4a4d86f2035a525c641140d13e627c960094930d1c865415386d260c42cd81531ad905962c58164948f1534ad5422d8b5608b251dc58d0bb928e689b83f9281127a61ae89e3814216540ca48bb86d243dc90588bb0b32629c0a696089037054c40d42178eae085a4c0c98114e1278608f95bc930329bc319898113be29ba4c0c8bd1a1e317c4c0866d1f79277e336963086f752fc1bd85ca93033ad4687468d8d161a3406b496d8dc63ee24aac3c102325c0a49bc937127324e4230845f1e2924e6859846b1e2d21ce43995a508be11ac71549379e3242fc23290b4925f022c25d95d491cb0d74472492da5920a72494c9e3023e289a493c3cd14d124460e49046921b18dc43149078716094c16894fe8edf19f4b4146b7879a1dbc35a86b7112e57ca47fd3812c4d23be1ad859530f5239633e80a10545238e1ac83a891bf19b47d748d1a1c2435c2b28fe2917b1ca453948a589fa61e40164893a3de1b72446c67b0e8d21de1ed91b890e731e4714485d8472357242cc21b0c5a57e241bc59b244120967b58e3b04763d6a411c55d231520362c293ec901347643b89442900f15840ad47fd91221fecc7188b485ff0bd417f47f38e563b3a3d2c35d014219f4152476f8ce649d23b4c6730bc2595a3a7c6731f5d1d2e0d181ce8e1b145cbe146ed8bc25c7236ac7f70dae4f52363c5e10c4217d235cc0552e451ac6371965e8d5b198433382c93179196695983090d7e1b14b2e46458b26148a31dc66f29d118c637597b50a22462230bc461109917deaf785950e86125a2f7d6d532591726a62994b02f205cc76b4297852e3444b0a863717050efe25783be8b4f09a477d45a3807e0a922cec07b01023b822bacb8b0c6e34822b5c58b0a45) (ReplayFast.packedGroup 6 0x2ce48c99165092e123446f8183089e312438085e9290e035c617867f11c258e41af85990a5e06f259cc4151672060c5e14b398b2a0d6c0ca916b17912946528807091bf2ce437988de975704acbad4b138cf216541ad919d032a45ac9478cb491bf5a0446f4b05820e5f0a52ed2330e1e1c2c3798b04906f2fbc8c4444da9fe1e940f19246886f25543c688370e0e1134a158119086e2c4c17f8baa886f50ac0508595317e041c33e826706b60e1c0b898172f8604ccc488347186a239499a85db136a00bcc4a825f23d6066c52e843725b12976812932b1e3d294607b9192906f240c3c6867912aa2944481844d0f1a25541ad8707068e297441b8bed07420a3c94380bf17892ebe383987f31ea2eaa52ec78d0cf211344aa835b14ba2946528910a94bb25542ca8c5f106e115414792250afd20de383883694a31c1c22685e519021c2c46089550f1a2ebc36b84552b125eec0b18bc5013a47ba41bc83714a261fc7398a5d118120de4aa85950dc61c3c460885b10e220dcc7a866d22e22f0241bc70f118221c442d89550b2a2ec452e883697632fe45fa8bfe975f2fdc5288a5d30fd20de5d98bb9175e20dc5d84bf78cda5a049d74bf597ea20dc5fb4bc98cf24bfc9a482650cc2098c90f4bc58b2a04e4c5f81072f862f0ea42919c97832f0c5e28bc9106e2f0266bc5bf0bdd11364aa878d0b2a1c1c6a880a1317e39ec0da95290b2a0284c5f81b50cfa52fc226857729fe085c1638cd69cf71d5cc2084d10ca639ec8864e938ca639ee1a38dfa9aa325543838ce18eae0d6c6a84c5f83760e1416382cf288d2fbe015964694a35ff45284bbfa4564874c254b39977e2fba563c455158d2c1663d8b050a8a4cc462f43178cda0c5a4f0c6ef0de62efcae949558c66277c4f0878d19c219b42c889550d662ce4b4049e19cf6277c33689e09cf7277c670d5d317fe1cb446f4bbfb1ea2efa18bc6e31146525c18b81ff19c139de41592e09beb63bc6fa91f49c7f1b8c9734ca98cfe094ca234c8b9182232c3fd880f10522f9a592c7291915255681686b312aa0f1255ecabd183517ce08f830d0be657da46eca4b13bd1ad62b091208d671b8446e86b50d663ee2158c54505611a163428b24856319cc15883c9195132ce33d8e20924f29e454283c714dd189e53a8926878b0f1435986bf2b79134e31384d28afb16242be437f80520dfa43bc6eb196516b63ab85ac89e713cc43b4aeb89de2baa452ce3f1149054633681508adf05c42b74b5b95c20cf2384c5430e111e365258e7b1cee1e3433694af14192af6a578b8c93c352bc5ad8abd13c22e5a73dcaa31cef4edcb184c3d8ce65b2a3c6c78d146d30663758c3c8f1b1c1ca1489df284e1e32569c67b15a51e363c68c18987b19ec61e4ccd8c1233347d74e738e1663d4ae94e6b8a8a5b8a72bcdfd2059393e6e38ddd0476359a71fc085011215fa719c35b2ac938be382814709f65ce2714c147220934b66968af09c4318ecb9a8df58cfe61426f9c0d5233536ae115833c9b4b1b5c8494d818b2604ac0cc4d6f87f200b2576c4ef27be5d0c23c8aec845308a46184d6da1a628ba6b5c4c509c52b4e56993350b120d746488b493076097c14e4d51868e2fb26a5c75926dd1c2608f95132bfe1c224f0c6f313c1352608f975f309935065168a231036276a69ec0f5054934ee82b8e8f048a425a5b3c72d16cd2eb63798bac9a6b64d40a14d2f8a822a72696d48f045224b2694d38524a204da693c66f30693486cc88b6c9a3b3dbc71f823b1ebd0e7e0d6839e979f090c836481984c220622b1cbcf0ac512568fc84949a1f46cc6874d138186033417788fc9a1f1d143a191c7281534368e3915d0541342e954920302a93426a0495470cc9341e87a966b0a7533e626189fe979f0b845e742f1809e0bc2679c66f1a312f3e16d8bce99df16dc8124ced8cde19b46684ceb8cde501a673c6710cda2cf2672c41d0ca5338e1708f468ed30f343b44ce18e561cb45e145f58c6a17d2661c66d19853376338972a99af13348994cd590821772669c43f07e2137a534ca7714d11f8e8f787e300592ac64928ab0999b1ad46004ccb8972470a664c66d0ce22f1a661c67117bd3146338866d17992ce61e08b3886c30d847398c50997b165422a9827169132ee3719914956347bc5584c5d999a344c96a8c5c996f50249788660996b1a343304a9b8e5217d24f8ca9b13e132ce2c892dc996340c481a84051cc1249e535892714dd19562f68654995f19c43368a1898e731cc2eb4ca98d66490a24ac7450e86125c24a841501ee47aa653d691092919568f78655010e30ba1fbc3f7238515f6a7284fd0af932962d588a4954b2a943408aa899470354b444505916e4ffca4f88950a09324e2f587e38fc6324a1b0ccbf19de0d8463d4ca1818e03243474655a3de196c32a80cd1929327e68499131a193276394919e993764f414e46b78c661ada132c679269209943304b079a3a2c1a64cc66f0cda348254dca9b03922992600c6e32d292b461fe9547281203545684a9998023962531ca9914c5325e395872d196922ae37a88aa992b17ac61791450d1d324e22993489923115c9c34c8d8e6e62fa645c72d19893226338866f0cda2f5a643cc810e15321633d82a49907428c844823920c530d6329829718692a262a68a470762)) (q (ReplayFast.packedGroup 6 0x1de43b387730efe1dd483482af1cea016cab090412a7e53843c482731eda11940b8817505c641d47e581bf020e540c92c84a520f5366603d8e75006255845aa452b8346067c83d852b1f61354e1f491a708ba35364dc8f6c9a0f03e483482af01ee39d40798f05006201ec80180d90192030c6e884190762453468385290a5e149483d8fb1094a068c5aa95e52ac203f489d94389a0f106406483b1229a03e483482af01ee39d40798f05006201ec8018dd11a0e14dc7d88d4d094641d423b91130b5613626a6c19f076203640618b552bca558407e85352871341e07b8e75200641e407c9069055e016c0798f0500f60364062907b0b7a12940d192fb018205c40ba85611a0e3f2a61cce7520ee10149ac907295072a0c0e489e697531b8ca0c49e38f7a03942e082e103a51fde6cc87468ccb0284a4284ff08aa19f43fb84730cca1b5c36c86cb0da2097cac489e333aa3212589c19704a659ea27fc16309fe562254ec67b06ba0a94975809b162529fe01498a1101a116a494c92914d5278e2ca826d258615ea483cd530e52353453f8c388ff350ac08c922b0ff21fec9058821120e4c72462c3630142231441087fb101e48acb38984a918b493c16889e30f4a053446246598dca19621a2c67d09960d145b845fb8dee0da4b7a430b86165a8c40085fb0a1b21842864a7f921a2ea24a0c0e325f51a36bfa831727c1119ea7d868c85bb29fc2618a9c84ef011414a85cd1282134490b42558aee620a0fac78308ce128404080dd272a4aec0e681f504aa0b7413b4a7d895629f2794ca3106e228da376c6f10dda5a7278fc01d26a53c4e03f9342969715945a54f0382ea3c7a77cc209143a371a75ec3f5052d36ae94383a498eb45e4915421798ea085a697c5931d8117ce42d87fb0be6636237cc3690df12f360fe8ebc8d871b0c45a4b739a5e2dca369c6db0da636aa5b9cb7305b62f325f3c8291006205c5f34eed86821bfc1a54d8b8e5265f46c54b5b8da21b645ad98229dc7038c0354ee1855608e4ae145f98e6a17e276bc61f2e9100560eb80150472647272bce5703312cd659a9951181207e45e64ed5b2de01ca768c7390e6a0bac93592a705453b2e5ec96c5183d3b0e37593c333d53afe298914899534d9c6154c49989232a413b4ebd85c2295275dc03f03820a9229ac5350a6244ea75ad30128750e9e46088bf10e243dc6fa4229a91e08a41d34ea7af6a5152752c49b08be4402508c2db05c22842750c25f05452d5e5ab97c69d3b03549464e7db12a588c14d4c438036310a69ed1c71a7a01d273dcf911ef939ce90b8e57af5a62425b7c4c116dd38a6256868e943b643450e4dfd8e6e526a6b6ca4b11c135469e492550541352ea7393a69a5f0b8416f8b3c9a27404481b903d0d324052681c9f505be27ea670c35d2435333e38297e71c5200b217cc14717720be41184ccb8b3645fc79f4cbd8b0e1dba65ac59922c52ee63828bb88c0b1bd43024ca7895a470a4f0c9e11369323618196489903161c22a8d0298bf166ca844c498ce25284b964c358e521cac69f4c198dce2d32596cb2d186e047c69b4a178cf6116450b88a497ef047c5ca4bf58e521b06a4f86c112d91416371850497db19e465e4b678e522d9a5e4cca709b12b5637f86e915aa0cca5e2c9ff079a28025e1cbab13ea07f45074bc189b2436219bd58927aa4e140da8e6f066d2ee6181982a97671ac45c047438e6a1d0c1d4444d8a9e2ecc22646b98b2604ac35c98e6976704ac1f098e687bf0f7c04e94848ed31b8c3b44bb189e65f4c1f1812b0a452ebe98b83e90a3d17d633685f495cb1ca457248978e5239f21dac5eb0769141628286bb0d7a225c2fd4bab83fe5d1259cc68d288d2c4e13088a4960b03dc24b4adb8cda1aaa217c09b1b01027e04f83df085d00961e583c9199d006600c802507d660ba226cadb21e10c6e1f58c272eb50c5e0de867912aa165418b835d0142344c46f8b052856065457c810723de0c6c2264b0591be19e452e820d04c211cc0f28b0529fe313cc454b0581420d742ca981694bb165404e963c862f18cc18b49e181420d742ca942b160a06521a2c595013a58ea18bc34527ba278438583171181285e6658660868b18cc1a2442788a600b21a2c1bd0cf225543838345084e285c6a58c34942f237c050859526620d74c0b48df81420d7433c859511ca1e94a15819504be09849ad810705de5364a9a84968e1f495c9894427837a1c1c387866d068a109c3298e56884f4cc4213470f884e25542ca853d2662565c58192ed023215141e08d6d2b66285a213c66d037a1c1c5d7870f11820d1437184271146157c6fc44278e1e230437188a31bf2109c6fe48a58b125e7445245e9810a323228dcd2f151506f631981bc886f47341d141bd886e06f460c878d12aa10dc0de835b273e50ac5d581290a360f741ed802d23de098423988e5269212cc8a686308a37255421b878d037a50ac094835b17564e7c2ed89b5094e114c016826108e653fc89183f5241d06f638381bd19c225520dec78d086e1bac4aa835b0b2a29744608891266219e4277939f037a0f04b0e85df0a361c0462786ad2aae115423e8199162662fc28b81b5123614ea28dcc930cf24cc456841bd8f1a10dc375895506b6165496e93310cf213bc5d5939f2b96146c09491ef0fc6) (q (ReplayFast.packedGroup 6 0xd9473a80f520d20e2415681a109ae3c1409b90770b8201ec4848c1686cb068426b8f0500f6050c09b907701b2016c018852920f2170430791290ee21ddc3cf888b0f860d941dd94eb02823f2c0b88677a70a3ec226bc143026e41dc06c80ef01e239d48349003071206842949079230a183c00184d68c1f170494c912889af016c0d08b2f13c502ee05d81be899b126c83a40bba006135c73a8031099a41e405d8143026e41dc2e091290ee61ddc3bd877f0f86215c1dd8fcb0cee41cc307845d08c224e2307c143026e41dc06c80c51372023c2648f6d0936183a33bc4d71cea133483c8031028644a43bd88570ee61dfc09b90770b8202ec062846b26363a944dc867689af133483c80bb028604dc83b80d9018a03bc78290030b8230e4839846b18d205c40bc81751eda3f2c26b887f1a0f41d42b0849b1cee4ae2634c0ef1e0a04dc83b8c3920e611ac2669079200617040a180d926361e0c3c387c310ae132405e90ce987303d483480bb026e41dc0648dd10762107c75f80c096bb21fc7e549ab9f9624e6c5d9074899b14a405dc13720ee41ec05d840d8b7e400a060c6a120f902ee0df907b0182103483a80bb1cea03d483482af055241fc32e90668177103483a80bb026e41dc24e814301b213343b8877b10f6215c991491582ea3f2a266c1432631103609b9077093a050c206885310a21dd441e877f122a41a407880f5099a3c1248ac143026e41dc6e882ad055e0aa4838907f20ce2454782846129c241040f18b5d20e645d402b89391cea26ac6a6900296bb4ae498d85610aca05c45ae8fca9357032406183b1083e00b41fe914d0c265ed249cd32f262524560a180ef1cea245499f907c922b41fc09b907722ea4c84839440d828604dc83b80d90992118422f8f0520e603c483482af0819030606081bf9e0a03c40df9068907f14bc83c45d180b6214c42787750222000c03241bf826e41dc34c86a120fe41f43058ca0818304dc83b907b093a050c06c807b037e3ec402e81ad018106fe0df9002881b1a842e8907e837f41ec0d1807b026e41dc24e814301b21034060c88b0182213c2b084c908ba11840df440d828604dc02d8e75081a10a42ea8914881b26ac29785d4828704dc83b814320f2103c200840d1cea41cc83e80f522ea41a434c907e8cef3db4307c4d720e9050e09b9077028641f42088e75070b03d43509068837f448483a414387fe04dc83b80c9037e45d430590731872502407a80ef20ea24e48348f0502861df44159320837f0ffc09b907701b203246e8907f093e14a483d867720e64d641d883c318d2183c2978fb100ba06b40df8e75107e41a40788f05200601ec2df8ba11eda145c02a97b5070a65ac8388171057625025d0c17923a657821c2c0c5018e030cbf38384907f41fc09b869920ed06fe09b9077093e036407a80ef20d23c1480182af00f647ec0df4677826e41dc2028e7501ea14ae34c9068877b490483941bf8096050c23090750766354a0a1d4e122b6410209bc1bf20fe03e483480f71cea03cc782813702864cbc01880d900ca2d5445c90030a560ffc0a290411ba22e848ba860b2bfa41ec839852f0a5a502432883ab077a3ec483a855108ca128475384471eda4a4441f4137837e41fc07b8e75200603cc78280f920d212ec06c8771105604dc1ff852b16aa41e433b8f6d1a0e41ec9689073081641f430595fd28120eac83a84650942111a683ce7517432d545c1c52920f12d56204841320e617468ba907c8a57068c0cf907b04d714dc7d841378ee61dfc07b8e75200603cc78280f920d2031c09b8f6d02f254fc9ca8b5f2082099ca369066826f04dc13544d782e205d47e581070ba104de09b81bf20fe03dc07c83b909ae57f446d97d720fa292c5c144d78ef21d9c3b9877f037e41fc07b8e75200603cc78280f920d2108c26b97d70cba419c5af935d02e20e1c2db426b8ee61dfc0798f0501f241a483a852b083241cc232938f29c2099c13590411742419a295d0750ee61dfc0df907f01ee39d40798f0501f241a44fe932f22ea341c83941378a5641d409b8d988a5703e407b81bf20fe10841dc95fd2fae27f209bd003037e41fc29580d9097603e483480f31e0a03dc73a853d0cee3db43bb87c30ee2016c06287a716aa07340b88175026e3f2a5aac0f905ae41a233bc7770f861dcc3bf877100b6373c6e98179272a19dc0e781cd16be0b4c833865d240e1e9c83a41bf837e41e45aa8d998a5241ea683c2db271d2d5607c9069055e03dc73a805b01e63c14018807b2006036425281a30f16222c3bf87bd16aa341c7b68179272a0b640e64d07a006068c0798f0500f603dc73a84a501b203e483482af037e41e4683907300b636640618dd100a614bc7d885250a5a579489d80fd005a0ee483a938d04ce468a266d3191ce906fe683907301f241a415780f71cea016c0798f05006201ec80180d9081244a43b881bf20f612940d1888a837f036407c80f701e63c148018d0720e639d40188409225206fc3b9877f20d213347e5817516be02344a9906704ce2e847b644cd8ee61dfc3b88d0720e603e483482af01ee39d402d80f31e0a00c403d900301b21334597888b20e2067c7d8810d1e5e119483a8f338aee05ba797c08f02e251da266c0c5018e030c25190752a6615dc2669152837f) (ReplayFast.packedGroup 6 0x39d48399075075a0ffc5a980db08ca05c4ac285f12082014c896459f800a108c19543d1854e035a034c0050656108c83a81eb20e60cac1ff907d05de41e4034804d008e014c7828e75208241642f883d085df0014210832a80d3001419584251f6241d40f5907306560ffc0c68e75006e0bbc03487710f3e4ba441b40699cea01a498c97d720b2481478242ef83d641cc01b832b07fe05c45a98f050306400c7e59311225107ae00284190655001683b887f20f2167c0f590730656107c83b900303d641cc02a832b07fe39d400282ef0ba23c12177c0eb0002207422e847d20ea126c264885310a21dd441e91290013002422340059cea41dc801800520f607ac839887f20f20cac1ff81710c1e3c140c18fcb033a433c3e091e905de21a2307c0eb00624c643b987770efe1f0c0479457077611744d542ef800a074629b907a800b06340028fb1020a07ac0e8400585de05c483b887f20f207ac839832b07fe06b442a8e750c1e1e7c9089003000a26b242ac1eb20e6107c19542ef85de400a307c3ff0c1e1e8e20e907c8c1f039c2dd877110ca01ac320854a8ba30634b05891513d50bbe0d1907701d6127443f90790b7607ac839832b07fe00048f68e7500b61744264845d27323c1403d80312632183c3b8838705de04422e8c1a301d6214c42a85d10eea1f0c98c806b3196302c78282d52082481483441eb90fe41e483b800103d641ec2dd849d200647b473a8d4513921dec0b88857127244020f5c1eb200511269cb92e883d709ac83b887f20f21704075832b07fe07ac49c84491f96041c0da92591a0e05a2224d07706561e8c73a887f20f217041ff818d25d21ea4436842b07ea152c224907c83d7067c83b887f20f205c486787bf0efe4c6c782818303d63f2a3d1c19f20ee21fc83c85c101d60cac1ff8001006e351430787770ef60e1c3e188571d6605c449c9101140a127c170907f0f4641a243fd0770002159c43f84689273000422e846b103a3c1243fc87f20e635143bb87c3200603ac0b893511e0a060c7e5819d039e16fc6cc487f88360caa25ed23f20b10cae801832b08d30634098432b800221fcc1b8e75065641cc0b8893920ee11a49a88f0488d311a40b88001009a060c7e5807d033a01c407580011cea016c01b8d45308e1dc43bb83870f86073c25e888b05df0a9c16b82ef20d124e60008c409213194c14b907c90ff063443f94ad20f121fe484870720f20cac8398001224e41dc200887f1cea35143bb886b0b3e152a484c70700022424c1b8e74921341ec83c832b20e600dc20490030b7a5174894438594d241da195c385065520deb058fca870b0634621432baf8606360c69077070a41e4195883714da063483b83850b3e41e243fc001306d20de0008401081e41cc73a805500e10cae41b8385031a0caa434d2e91f610cae99883ff20ee1404000842b083a39d48399413249200dc6a29121103a1dcc83a8937105e0caa41bc38507ea236cc68907c8b3f170480143858a9e0e122b3d1ed1ce90e160c690770ace15441c24567831a41dc28b907308d214040008a6d306e39d401b8d450ee21dcc3cf882f079e004c2948a730a5e41ec2cf92111f6111a60008405042239d21c2c51720e614f408c846b08d23c1490b8e75080a289cb1a8a7085a7351422f83ad2aee1dca0c6c2d309b20e142b3907507fe41cc1d685010fda0634782803d08ca0f3c41a877b263216962128e748acf0b4c26bc001094e137a1c2c2d300024a52169c00105a612a4a6895a286cb09cc69a432b875a0f3a169c001084231020e8d7c320e506fe2a6813082870004cdc41379cea043e20f8070818b524c41b406d800201b2061c46b1d9102ee03a8001837e030c83d9003026e41dc2df849d0286036403d832b0992214442788550efe1f0c05d81d1011e000401d80310222410473a915d20d20b4c04940bb821e3db480180bb018a05c40ba8b5c865704dc83b846b065641ca087c13720ee030c83d90030b7e12740a180d9007205e4087907306564914047432b817604dc83b80c908ba1184aa09074827b495c9be40bb8ac204f41958fcb01763c140ba90028177030c05d8561065658247e5813d02e2400c0b98f6d021204d2195c13d02e202ec0628e6e827b400c09b9077018641ec24e80d90b7e068c2d288830f8a073a087c46b248a4c6a078d3691f95030e05d813720ee030c83980f11cea35143b887770ef61e7c3e188570a5214dc83c8fb106564ba48388fcb0356044c80185c129d63a940b8925920e903c60619073028604dc83b80d901de3c1480185290a6e41e47d885c1033e2e847b6804701e21e043c191e910d21f0c97485471d663f2c28081712c1503c609b9077263605c40ba96071f95030e09b9077018602f424f849b20fe41d48ba85290a6e41f483c8fb101e204dc1c2907681e3400c73a813720ee170407887710eee1e7c3e1813d25d253ac07e85671f9503c673a814326323b8c78280f12fad030e5c18365021e02ec061804b07625f9c8d6410f86ca02ec73a84d7021e3ec226bc13720ee400c2e0835f028603646e78dd3033e0cac3d491e92296215c3e087770992074c6938ee28657400c0cf8143026e41dc06c926d027a0c3c002837d070e183a087c32b021e4d2a1b2d00320e20d9473a80f50742135c8d9907889af)))) (q (q (ReplayFast.packedGroup 6 0x9540bb407780123db401c8013011e01dc0a18e7526321dcc8de81250a0243a4133818d08ba083c133808b00020bbca398c148287050c00940c38766576c890408f811e004c0048f6d007241dc83c907508c2030c0a18e748187103c0c6408fa0ee03840478e75018641d4a2b878123d20e16294810f20f5030e0df8012811f46cc009d07720e64d4473a80130802023a009d07720e64d4473a80091eda004c047c08f20f1004e98d87810f32038428392f90026030a047c0e100123db401c84290a5214bc83d8fb1021e03fc3d0877f237a4c6c047812520e61174280804b2605043e0048f6d0a5e043a177ce75208241a4ab0978c83eb07d423e800127320024ae8847d076601441f641f588fa01441d9943103ea64a41c241f580a211f41d9854f07d906fe0048f6d00ee14a4297907b1f6206b4aef914b0eee4c648d98e7482ef41ec80180091eda05e42df82ee80ef0ffc000807703ea06fa03bc3ff000241ec1cf807702ed0e7e1ff83b30002112489085610ae60e7c1cd9076873f00247b684bb093a0f9c7d8840d073d0f9e1ff80090a5e04d49ef804b07cd11261ff800108ba11dc23e8f0508923ec403b8134889300247b681ad2bbe1e843bf89b9200505de73a81f507fe00247b680331f9611a422e847708fa41dc09a8f0501c23ec40bb8449011d11a6890960907c907d61ff80010a5241e42079077222611dc2bb98152fc9048e7d88017833e00247b680ff00ba05e406e8039010200046e78dd32bc22e843d091e9229616e43bf91bd0f8226e4092812308ba11942809073009610c41f397e5075641ec0fa8016865757847d8413780123db40b9810120f20cac97c81371ce90eee0048f6d08ba11ec4dc8f0483a300048f584a700123db43d7929b03a241a495382c121fd07460048f6d020206743d7815b0ac200048f582cf01d206940e79071058e074483c83b9084251242f2936683a30bf42de81d0859f0b0c1679069034a41c2195c19d219e41dc17e986103a10bf60ce80091eda04047d882fd1cea038c94889530f5e41cc0ad856122250bf60048fb11eda040488a907325f24c3c3ca41a581d24aba09bd0730766444c23b93f505f9043ec338fb0820704bc00086a10d2a41a4467907e817b00247b681b9036a3ec48018fcb02e63aca018cd4525063a92004c00900620014523813080db12a4211914880d300dc894400980aa000409b8005001241dc20c87ef121100260048f0500da0154002806908ba118483a8089095e600489080bd20fe1a5483e841d260102f625d800122ea41f435090690586035c2d6926a80d301a483c840f26321dec42b87770f86036c01880050b72132424e849b20f641d492c80bd1f95002603490790062000440e92db08fa117483b90750936040c73a80e7081e043c42988510eea20f4004806480db00c400285b9000203f408281071f623f2c02e807d034a01b4782881d25b641dc03592110f52215c08781bf80ee39d2087c03125b641dc000881d00d241e400285b901ce103c087406b88fa41d424d83ff083e107473a907d01ce043c429884f0eea222c03582a7097a5e5a036c1051f62041c7e581a501fa00142dc921123d21f0405e4069800a06fc018c0050b7205c40188f05009a060c8018fcb033a01a4839832b20ee03ac0e787c10eea35140368e74865701a483980311e0a400c0c18fcb033a062c00281710b7200046e8832b1cea00dc07181cf0f821dd403283ff081241e425484dd0912173a195c0311e0a013400092bc80d300c4782800100d20846242821083d7445473a4069800201a4cdc8e7480d300c4782900303063f2c0ce80050b7205c483b80eb039e1f1442b87c10eea062c2c7800100c201a477198cb2082122cb3a810f05e23394beb410f88ba11f426684c880d30ec483b83ff081e469c83c4031800a05c42dc806920e6043c73a900303d63f2c083803120ee0bbc207870d20f10bbe06d93190c1e1ddc83d87c30e9500c60f58fcb030a400c0878e7500d241cc0028dd1006241e428b842d0b9e120c1f2403182e200040188211883251c2018c03101b6374422e8483011e17343c1907b0f8661820f5d003021e39d401880db00d241cc04580050b1e05c42dc8001029a0eec0ca87c10f7e1ce43ba877f2632023c1ff845d03d644ac63941eb8b1e17742949510826b41dc73a840f107d043e03490730207000402a810e80d30bbc002800100d241e40818fb1042200f40b885b9000239d49a8907720063acc3e087bf0eea1dfc939808f20fa1174254922e820720fc034c00100d2159c7e580050b72102498c87770f8602f61dd900280d3400c0348fb1007a05c400285b9017a117404787830f86073c0d181d0817b400c01e8171000a16e4081808f0efa1e0c41587c3039e02f40d1907b2a66680c83a410388d6119483b813520e901a601e817100d21e0c98d808f20ee117423290752242158409a8fcb034a040a09ac4a902e20004a99907b200627242d284dc80d305c400285b90f863acc801400586560ffc00281eb20e601a42348171026a117423d8f05007a06342d242ef81ba400a0c6d31901b64d3209ac00509ae01a603482ef20f101a62cf8f05031a01a409a800100d247b40f58e7520e605c480189c903a104d608281348b3f167c83e8001031a01a48f681eb0656) (q (ReplayFast.packedGroup 6 0x3a483b8f0520d2468483e8425224a121c82085231a0901160069075075a00247b6850700820f4c1e785f108ba0bc48204011801a41d404081a10576023c73a83ad00123db4283804123ee1e2c9d18799106248043de83cf08ba11947828045271260940b88267034a4be4834801128f22694833408f80b6102407191af00d101de6cc907920f6003483a80091eda00040dd80770956512c833808f20e6010428383ad017639d402d840901c601a43b887730eea20ac41783cf08ca3c14041933920fe3c4c9d6819d033e15847e5816f1f6102ee0048f6d1b3241e404790730a0e41ec0069075000202ec83f913526723c140428465264a04047e540bb80123db40479073008241ec0dd800100ee12aca259067001a41d415a80bb267602140418fcb031e535c78288ed08ca454205dc00d20ea419c839800120d202ec21d91f1208250dc3f287d3255633fa05dd0690d2e41f2047c07703d641ec0dd800100ee12aca2590671b3241e40069075010200247b680e3011e2d5483f8537056a5f8c7d8408f81c600247b6803320f606ec00080770956512c83391290ee61dfc0478f0502f202345af826720d20b049b9408f8ee646f43b887db0eea038c0048f6d0066016c0dd80010956512c833835f01064b4c96d933914fa4cec133817120fe0a9c83489a51e26096ca1b8011033a4bf203bc0131e0a41dc83d800101064ce483f81bb096a035c160852a802700247b68179002500360068d992006068c03b8f0500123db40bc8013094e03740068001084214bc0878fb10f422e843bf85b90776136a03bc0bb08f641dc80180c120f616fc24e80eb08ba01dc839808f0ee2213c6a284c901e339d4061c3ff242d0306294800c817700342949003017641dc075807720e641ec0d185bf0182073c0b893891cea351404787708183023c3de40bb801a1084c94408f801a1e7c1c24077801a07d40df8f04801b00240818f0500ee0114006907308fa107c061400d811e05c41dc84af001a3f2c05d907b035200247b6810102063c1483c92f90f2a1eac0ad856108b611ec83b895f2005023e0818f0500ee011405d907b001a3f2c83c80091eda0004052847b08fa41dc83984010b76141c2a380091eda040443391bd021a4be203bc0bb20f6040c782844100ee050c0479076817700247b6800d1f9604040818f0520f203c423d847d20ee41cc05d8e7501ce04343cb40bb81e2040c78280bb014200247b6907908fa41cc283804108f641dc20098db08ba00347e581010182410408892f916121e74215883520fa17c41ea411180123db4086c1732005030607881031e0a02ec050847b20ee000490291fd018241a205dc2090012040c78280f108fa636c83980011eda00347e5810108ba11ec83b810d014605c483c92f90f361ddc6a28e7500821004283879d106a0f5482085f120fa10ac05d410d80123db483c850700821004022804f1cea41046a28773105e46f41ea96c1024d03c60048f6d01e241cc258800d1f96040c7829079021a007c022845b1cea1584204936920050436078907302063c1400080a502e2400c0048f6d20f200347e5810125f21e640ce895f20ee04d40dc82fc81e3040c0fa8f04801b003483d8577036a03c40b8816a81e304dc83b907902063c14006907b096215dcaa1907300123db4283804101e23ec480185c116d503c60068f3320f5003609b907702063c1483c844100123db42dd8143031a400c0d183b901d6073c3e091e930ce3ec40d8810d001a41cc23e84af011200040bb80d6801b03ac2dd81a3039e1f043cc87bd011211040048f6d00024be4005800d01e20f44088418d82063c14220813720ee050c83c85bb093a00247b681712712117423e907308020634264885323d2619c33b418d826e41dc0759002828739d40738076826f040c782844108f604dc83d814302e24e2473a807701c6400a0a1c1430af2040c782813720f611ec83c818d2fde4e2496d90031cea2724839418d8002040c782847b23d60634052801b02cd06360a181031e0a04dc83d847b01121104bce900303460ee40bb8e7501c601da0bbc2a7008a6094016826704be0754239906704b25e4c167414382063c1423d9120826f11eca994103a0f200247b68039200603740bc8103002641ec09b8fcb0aee444c83985071e663ec4b8585b9157d04de801810320f600247b68179002641e4080819d05fa06e409a879925f204dc83987bf22261eb440341358f820742081c441020600247b6803920f2000406e81a302f216f4996801308ba1094c9341039cea036c03b408fa0f200247b6847b22424fd4c94841908461094839907d1cea141c072906905e24104cac85f1172501de83c907500123db473a803300ee41dc20785bb00ca1ddc43580f1011e511483940f1895e41d2047d07900ee41dc2dd8e75081e12740048f6d006601943bd885709921174aa0856127ea0f9473a907920ee103c0048f6d006601943b8879f30ce3ec404781030f45023e0048f6d036203c48014077a0f239d400084a700ee137c0048f6d0066117423d84771e0a41cc204818d02f2400a03bce75000201dc20c839a80ef16e483c80091eda00cc83984090a0e21d2009c14300123db403b80ff1f6204d40a18e75002600247b6807702023f2c83b8039031a117423090750766) (ReplayFast.packedGroup 6 0x3ac0069075001612840d1808100123db49c295691f61000600880131e0a00c48398051002e00240008fb1076214bcb104001854e004400590770b7e03ac0d18001008241a402291e90f8249ba022c0092bc23db2020c0091eda03fc005801120ee16fc07581a305ae074c3e091e92bb900c600b801100263c1400590770b7e003483a803117c5005e005801120ee16fc075800d20ea12840048f6d07fe005c8398041075a117c01884c91cea214c214883130be41e200bc3ff0022004c782800b20ee16fc0d1800d20ea02040048f6d0002107c73a805b00ee01ac0b89398802301142108045002241cc005800d20ea00247b680171e0a11944dc878123d2043a00bc045002e003483a800b0942068c040852f021e3ec48a5805d2576038c5f14045a0f20044839800d20ea00247b6800b00c63f2c05680810942068c00b808f1cea0114037856102dd02b6006907501020044839800b0942068c00b808f0b4901be0089073001641e40048f6d0a0e16f40378865015a0ffc2a340ada0f2003483a800b002241cc25083ad00022cdc43e883d088a12a4955406f801a41d4005887b166d018e08081730aca4be4ae792f6802f02b400880171f62018c73a806f0a5e39d4839800b00123db483c85bd0a0e1024536856b14d501be0048f6d002241cc020800b07fe01943bb886b084241e42de944480c7109400b8fb10016166400680091eda018c0808fcb02de5f649c24063802e3ec40319069224a410405c80ad002241cc00581a3001a41d40048f6d000201bc833945f056a0764838907f16424b3c90787c3010a020c2dc8ed9039d01be00b8fb100c641a4153808700de41fc15d9071036e4ada037c00d20ea002c25080091eda04fc90781b10b723f2c0b98b4a80c7000415682a9055e41c4833907f010e4b3a00bc00d20ea00247b695e100c639d400b92191e09018e8a5877723d21f0405682a700123db400890730082002c0d1800100ca018c1ff84a909c216e405e81d28023002c0d180091eda00440608fb12bc247a48a587c10eee01bc15380ad039a0e1c88a8e750176018a037c00b01823ec40048f6d01fe01bc1ff800d20ea12840d18081239257940719069329a39d2060c011222a39d40608fcb010a06c441f805b001a41d400584a10346020400085bd09520f444a040c19cea038c0048f6d00b600440069075001612840d180810aca124497b91e10f564aec3de82a7039a02f61c380bb85aa4d6c834406f817a3f2c042806f036207ac0069075001600247b6800100b600cc07180650ee21e9c15392b480df00247b68fb100de39d401980e300ca0d3c3b8406f817641e4216800d20ea000402581231e0a121403784d8817b002c006907500123db42b2936903d502ee008800b034600247b685bd03d601de0199129242653aa008c0091eda05c40bc92db1e09002e006907500123db483d8d990016126c251907720fe004403b8e75006644a43b8879f0a6e0caa03bd07b1b32003483a800b093641dc212911520e614dc022c0091eda41e4283800d20ea3ec407f921701763c12008d07900020ffc5aa8e75222a41cc203907d31ae57f2005cd9920f2002c83f801116aa39d4022801301863c12022c00b20fe366483c801116aa39d483d800d20ea030c782853702450046005907f00ee41c40d08d9920f241ec0069075010200247b68001002239d401980e32252040c3b98777055a517c3bf87c320d2110c06080bd036a3c142e08fcb050641dc0b9895325a641ca008c00b20fe01dc8388d9920f241ec006907500123db40008dd101e2043402282ad28be41a42218b7d036a41047e5810102e60044343911520fa41cc2f883ad25f20f4c41a879c802300247b6907b001641fc000807720e203c4086804528be110c0da8fcb02e604040d08d9920f241dc009895f00223c12086d07b00ba09aa078d07b0972366483c80091eda374407580dd01d241dc7829069010604fc8d081b520fa4d8c88a82772082485c83994830be20cec2838a84808b41ec005907f097201dc83881a11b3241e40069075010200247b680010f16222c3bf87bd01823c14041804502e63f2c0da80d7058641a41c481d30b7217048889076808b0684006907501021e2c3bf888b0f7a030478291f710624bec0d290cf0b7241a483b920f234210c483e804520e503060d080091eda05e40099395034a07341339069070e0ba2005c07720e206840069075010200247b682bb001641cc0608f050072037400980f103d6040e02d810281e300247b680c11e0a037403b90710576068483d800d20ea02040788e7500b647dc948826a81e30ffc00583bc8183002c8398d9920f203040788001081e084483b40c180ee41c415d81a1001a41d404080091eda030473a805b0066038c081d1af225103060058011a0e6107c90b400b80ee41c415d81a11b3241e40069075010200247b683c10a0e023c73a801100ba002c7d880bb1e0a030c060845d08be4e2483b8645084a26a2060c00d20ea0eb40048f6d00820f3c416883310561e6c22281250ac205c40b9966b1f9502ee23293248023003483a80811b3241e403b907103420aec0478e7500123db400880c31e0a03742328e0f0f15004600690750102366483c807720e2068415d808f1cea00247b68507078241ec00880eb01ba))) (q (ReplayFast.packedGroup 6 0xc461748a0b140e04c405689ff059e282423c80770622281467c82fd232a27f41e4832a85fb28144eb875505f90caeb6c8bc086231bec33986e32f020b5c4fe96d907923814b4242e9940e02b44ff86730b6502b605689fb00ee281c3718a0d0e520ba44fc83630ff2275c5f395d685d301dc50389f5002219d417442fd941a1ca44fd8a070dc619b4b55836313f102b65068a07015a27d4008867505df0ba403b40ad85de282c65e8a0306b219f405689d731fa018c5009965140a139c2cd80770eca27e2177ca071496277c50640ad80ee281c4778a0b149602b4c7a89f4815b23bc50589f9149601dc50692332f5e463446081f3023202b2174cb1f13f10b5e30f863530ea27f216ac54324a50b3e31086730dc615442778a0d0e52225c65d84c30782506c50242c380222c7a149c293298d098e2c1826280d7091403541a58342069215ac67b1d410a9eb0f8e7c851f0d7421742878bca0ed213dc0830bd10966368825880d3102403440af8d1602ba13bc5e5192909b63ab84ce84d719ec40c4263a952329212dca4715d509663658da484ab19c413d42178bca1952108c671050d083e3aa858f0aaa085a0fad7510e6e653a0f5c03510123b820efc6e7227e07e4b2a41d3949648ca0e8c7090089073e337876b10922254ab683c90bbe38820e6c4ef089906fe3368cf2836f1cac39888170896603c9f585a103be46a20d8c2db05be2dda0d4ca111a05067602d8310831f485c03a92411609060616d81f903025c020c6c66d0c6e07f4b5385fc82fb441c0bbc6bb121905ce7c5871f1f39056e65c8bf9197e1ca44868b6282a71fec5c741438d0218a4a31413786962ff209ac0db28a211b2092c9552a4904461ac888c8183525403b40bbaf8a5b6203bc135001f003c51b8077145e1d4c51880bb0976530a03bc00f146e01dc51484c3017628c203bc00f146e4cc45138a31098a02ea007c1371462049451a8a2b001e28a41e6866f146e27dc31b80772f0228cc37a86810222227c510874d104603045124077826e28c40928a351456003c51483cd0cde28dc51784c306e228ccba7875500ed04de5188125146a28ac0078a29079a289c1f284c10c6a04dc1a984d92f5104de5188125146a15545188125146a1d4c51b800f14521ba43378edd0e5227dc51180bd144a462c510813705b6283c33d835931322b5c4ed881b145904de51b800f145228c431a8edd0e525e9205ec2e131a902e657a85cb097632d2007ca37026a02e40078a30817328c409a80bd06a660e430f87ef1dba28dc394866d01720cfc51088ef27ba350205eca2b146e1ca451880bd0bea289a05eca31026a28dc007c9f72efa28bc0078a25017a28b42cd8b47026d003e31b8557146e1d548c5974f144228cc37b821b0d022d1c2f0889f0c0a166c0078a2c826b140c51a40bb817628bc523814307825e047948a32817702ec516859b26ae28cc0a983f50269054e05d8a2d0b3619b437185510e52276c0ad8a25231628840a98a2282b716e45b4917c826b050c51785931d8213bc2a880bb145a166c9ab8a33120213cc09a88ef1d8608620a1c4ef0aa21bf437489010b1614743f78a4725ea3b041e084f31e5228cc2f299eb2f6a0d04477812c8177154437486fd28260f047948a330286161448080bb1d81050ea0983c11e5204de1fa8a32826b19b437184ef0aa216e437489010b2213cc99891b92e86289c1e086351e5228cccf58a21144604d42fd8a2c826b28bc51b866d024a28d43748901246a289c26288ab14661bec2a880bb8b0a13c42f28679158e11541478bb104c21ab205cc125146a19b405c853d0aba15645138a2b153628da05cca250b1a02ec05c8125146a19b43718127a80612ec985412591ba28da091d48509e2203407595888223134c447959c821f3f6c7819024821b0d5c5d38be103f230da008cbc30021040e2798aae8203485c72b40f189ce0e9a075c04d020e060c09640c384360002060c363144501de51280771445003e1af8a2306c60da45128a2109ee1c149ea80c10b3228d4ac9867f001e55cc51940c191de0cfc19b40bd946e13dcac4814d27aa166405e881511d20fcc51140bda7ba13dc9ea85992b12053451785b508aa54b433c8901111202f427f80c10976170c1a983df099647bc29040c189fe115433c95d504da2fb404e91ef0fc6098c14740bd91121ee45178b6913b6171c497817c81771ca451b40779dba01da05cc2e113ed01de3968731105227dc4ca8a36806300c43368a30806332bc33693b714a600c403b81192a4a2a8c75c93cb03e62304056c80f00dd00c63368a53195e4edc3358aa315ba16340188a61229e11d4525918c806319b45518a5306c600c203bca4b29a901be2ca835d01422c4c4724031949600c2035c0e5286e00d43ef40638b1a59d2022cc1d002f005c69540418e52243200bcb91002e2432018cd6d2466232c41491f2802f1ca469840138cda07f408b86bf2af5002e0fe82e10cda525c5f84009802e004c00580090cda333200bc0130012002c336963106ad004e5b9820905d60d2c8248011943228c40fc8a06801b16343c6400b9496002617582090ac628741a590488003400c00880131e0a005c000805b17c50006005801120ee16fc075800d20ea12840d1808100123db400092fb02e205cc7e5801120ee) (q (ReplayFast.packedGroup 6 0x16747f683a71ff23ed47fa87d11fee3ba424d803d072e0eb4a8e8ff3079e3b240a780fd105904462808707022205fe03b81fd14f10446439823b006a04440bf957d225105fe8028eeb08ca401a088d08317d24212052c755014a229a07ec05f3161022e2348755114e10acaba918b0116246c05c8131090e1bf43749893022208241f38397250e34740a58027003603f4c0181e7094e07740bf87b12dd217220bfce3104763cda088c6e92aea462c37e808b090e02e4098989312361d5401f817f072e044405f92051a3a079c0cf807683cf3ce47b4834d05f9067e0cf872d03ce0a641b48aa68533243463e41e785ee086cc2c8a428223044417e419f833e3304663842d188d067e10d83151889044603b918b0dd21bf4c4981110e5a24320bfc3a5091646d2088c91b02620ef2045d18b017204c4243875508d2229c30f83ff0e0e0e1c22f807705fa48ac17b87ff112a1f5c0cf8267007e022c00382a7083a108c0888a9f1486086c71b8f7118223dca088c00703fa05fca5381110ce65084543417f84a238dc1688449092264dc1d2408b8eaa229c211813101161ba437e8755009e083489d84f703ce0a6492f85350baa165c23f93488117022c01f957500ee48ac40087b92316123c1cb9623017e34741df817f069a3da4253ce3904763d620cfc3ff0412004471a8f651e863cc40cf84231ec617042a5991b1815117e3aa845f08d1124671d8e430d323902247c3e721d608cc11a82a723620074574448b804e48c411983e6890f02e48c58119090e4f8c5c099332a4a5cfc8c59933091e122c2b7448f9592122ecbe836910b1121e2348755083a229a052c41d27c5028e05180a5007e46c2224cc55091e28f21dfcc6f13b90c2e7b98f7508023dc2088c1fd0ce60f3418540b9817223bc08842c385860bf2107ce711cda1a6473341118eaa5d3c37e87211a5e083c1f2835b077e0444224921716f62ae4241c74108f51126104844882231d5437e87210dd2044433d858908f7179430591210cc10efe3aa974f0dfa1c8469785e523161ba4bda8133003a0c148a3847b0cf60efc305939088f71ba43aa86fd0bca5ed4ba78d2f28aa546410783e5089313640fb8a77002239b482e840920c1083e8c585cb15ea16bc10791ad09b902e605c846900ee23bc54f87550dfa1c842248a8714f60f340a8c15105f911b68e38e56817302e42ff84698eaa1bf4a0240b981721d5422fc42b114d02e64e7861f00ee02e4b9f8aa310b211361b482fc817302e48c58a42817302e48c58a448173178445a8891115a07f4336918b0dea1a045a380b911361a8c3528a410b7616fc11f8e6088931074b7f4445a4625152218cf611eca10047b1442f89061362216c7290cda5c6a20bcb31023e34e2206c6b1120d101e3718c1887e70b8453043e7904a3134122823f1ead0f7e825906b047a320a1eace6501590f4e10d8c6287a35c8459d43bd953e27b46168a42876b32c41da8e5e8777565c75a93e2876b102481743a7874e039c0708e22874f397c06d8ef6873f3bcc77b845f1de90e6e5418a5a870b4a94a8c93e286e3489c0ad43578e523b3c03b434f959a202c565433b9e2203b406f8e2c866f1becbbf432b8e520c9e48680ac85fb296403b8729015a243452942ef807e21da174c35d11190806529866d14ae080403b42d7823e0b3e0fe830d0a7214344004201a95e02b20fbc0ad14de01dc45e890c839f29d4a92411daac202b650380ad13fe19cc08e8a0b141a04863199630823b2d9c50381cf015a04845e28a0113fe19cc03b86e311ee23d48a0896d040200440fb86590bc6659408f811d0ebe62643c08a0519f25cf43c49500839f02b45038121178a28044ff867300ee196409099650232281c05689ff0ce61b8c174853d0c3e28343948bc50dfa0b5c3908a0519f25404045813882430ba429e80ad13fe281c090832b059e282437d81cf0c3e0b5c17e8720839f281c05689ff06560b3c50486730dc6283439488b705de1d0439b9195039e27f2177ca07015a27fc33986e302420cac50687290e620cdc00889d700ee13ac4fd8be713f10486174853d140e02b44ff867300ee164c0908a0b0c660f14bb486b282430bbc00881f3140e02b44ff86730dc60b3c504833b13f6283439481211146482c45683270c6a0fd44fe432786ba281c3398077064e094cb1f89f88677281c05689ff059e28243aa91951a5d0cde50380ad13fe19cc03b8b671d890ba650382e90c6a188419b89fc85d30cac5068a07015a27fc37187290dfa0d3c4fd82e902320cec9f79751140a164c48889d6869f0cac3aa8a0705de0d3c30f86350e42155c4fe434f940e2eac1958755070e02b44ff86730dc6283439488a3115a235c41c833b059e28248ca89fd07921304bd2863b0d0a105a19dca0d140e02b44ff867314022f145fa42ef940e02b44ff867305dd0cae056878d14150ba619582e9140e02b44ff867300ee1b8cb1a8a0b2ea21bf42a894110e6e4f8c3908a030782187c9f9906e86235d4439b919885d3281c05689ff0ce601dc47c82e914160c4419582cf1412179c19d89fd079218d4ad993f313ea211c4578cb28677281c05689ff059e0cde1fa8a088657281c05689ff0ce601dc5008bc50cb10c4609882e9141602b44ff8a07062215642a7851713fa29a426c83c931d5) (ReplayFast.packedGroup 6 0x80c067819d0222397c11d9008822313bc8dc81a7184604420d3c05f0476388c7318e4710e6396c15c81a72c0906767da8ff31dd2394c7fb8fed1ff2069c15b819c840716742db840704063ed47f98ffb1ca63fdc7f68ff51ffe3fe40d382b70812128cd044203874e13bc8dc830f045a08bc03387710ee633ac29b91d910561f1c3b19403040640348028fb71dd655448034203861e075cb06820504064fcc9909026845f32c420783b4845b39547318e5d1c8e396c0eb84a32375054627791b9041e177c14383ff02a208b408880ac841f1e341a589f10002406c7f88e59203a3bbc11d846517150526382946b03ce417c0a48379041d067e01f84ef0dd623f4449812b033d083e2f585ed189e19ec01f84ef0dd65fec0628be5112608bc02a8047050e193c65489fd24c641620a4d05f03ce1c14a3585ed0bd6313c33d803f09de1bac1078149045e0314a8c864f17ca224c02a8251995207da117c67b007e13bc37580c517ca07340cf83f13075083e382803f041d079ea3585ed189e19ec382803f028e04a40c081e7050e083c382825a845b3ba47298ff518223fe20a8ca4702a1079e62785510dd613bca358515026e051c2f6867b0e0a00fc0f3820f867a476c57841e7872644120edc6eb11262ac4b8341cf8696523c315905919dd067e33d88fd08f24624549812c831b0bf403b93b7163d05462db80cf96ca441c03b400f883602641fa800f0dd204da007c14709f606046468705161606d400793ef0319003e0c0841d01320f04010801b09f600a41fa8027199e003cc1c834a801f0fd4056814f0696003c067815116c9033e6db8f5317665492051c1cf0679026620d819f0302323438284fb028e2c2c0da83f507e2106420f841d06a2655c116857701460ddc06781db004e4b14c43867d013257520edc377004e08c45dc81cf872e0f52051c181191a1c1427d814716160fd41a88577083a107c20c83030036009c187833d0462523c06382bf015a48c40a780a3282a004446a419f8302323438284fb028e2c2c0da93ef0a9e06369fa8e2e830313ec0a383030042009c3828181031a0fd420e819f132260e40e7875702620f7428c8cd5246209b43c68377067a610c3c88a1d31a22a9483241cf830210740cf983907ea04de0a38303004e1c1409b995e833f067c0c081470e0a063427d83f5161616641e081310dd60f740e78b65311a228453141cf8f1a00f4bea85df0926634464c896d1541067e0c081470e0a107420c83f109f60fd4585810702621bac28c81cf2faa051c38281db0606009c12c81e7033e0cf20f3c1bb0726195c3f041db89f6051c014801b0042009cbea8ccf072e2d6a0e7c3f5039e06ec99392551a25073e37597d50e0a051c27d83f5004e0c0c19e8b5b033f610c689418d83b6060627d80290036008461398a1234e1bac2c899eb15d905de11d905c82bb00f41a3414f8c5a18dc54f40b9847a623a054d8952c460a72045c46d026101d60639266807b02b403b803d0eaa1bec39086470172462c0458a6f029e02a4ca2924100ea546403987b302ba031c00e8431045e0c2c11c8f831efe10047c040a9829e1d5437d872123161ba43038177015206343aa8a4305ea531c8b68181151d0636bda833083031b9c3958a4f22ee29e41778cae81531d5437d80a90e4105de0a781310eaa1bec39086070c8e462c3748a85148627b4a63880110c20fec3088177041248c40c084e50dba44ec182418194de3524285840908020f1c29f8e4114f22a5c26a87ca82ef55d48c58a4307ce0e5c68e844d1545053e3aa86fb0e420464a9280a9ab2e5d449fa84828117462c01e86fb0eaa1c84323861f01721ba404580a9029e24a4c9982f5030227640bb81cf079632f433687f3150105de05c803d029e1d5437d87210c8e462c374808b0152187cc9982f503fa19b4ad8414f81721ba401e86fb0eaa1c84323808b015204c40fe814f24821ecc0ae843103ed053e05c803d0dd21bec3aa87210c8e022c05481311ab22432054c1fd0c3e0e140a7811911b2566430586070faa5ed4128812d05a202a497a84d9041d053e277866d07f2187cacb93e327de2ebc1e084d900ae17f473688990c161f64738869904a102a627795970b225d0c30398b4814b5ed4182408b8df61d5439086470c3e022c45e8862811707f43aa86fb0e42191c374808b09de02948a3811911b20bcc084818d025a0f04204840525ea46e428440a58cda07f41fc861f2b2e2a349f183bb09b229a41e08611208608fc827408b8eaa1bec390918b0cda07f430f808b0bfa2264401830d2d6664c2045c3cb147e2e3c3ff889502ee22d201ec46901721d54453848701164cc405288d9083a5bb43a087450152462c23486fd0eaa229c04584ef014a1074b76814f0079061e0fe81f917ad053e48d818724f902a63aa80a9009a64ec64d83a504a60d7c03b8c7505f900f6234808b26621d54453918b0172029420e941308f20fc422d8f1f0466108c21588d90a020ffc088803d029e3fe47fa846b073d053e0cf814f00ee27bc4ee973f13d900f6aba80b908d20ffc3aa808b23164cc405288a7085610742118f1f0466504c23c83f108b6044446c84ef0a0200f40cf814f069e2b7c587973f1621067e77e8e251dfe3c0401b82d2829f2e7c0ba8e491f8e095c1698fc4807b))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc35c80a32a9a19ec0948217196d03be007803f09de1bac3808c4f02a20c1205dc759302a02ec10c837d0692046474390ab03ee01dc1008413231a0bfc52240bb86fa0d2433d97f51d0e42ac0fb807714ca080420987f9196e11ec85740a38146012c2c98b610a2e153401f809909de1ae40948085001e1bac33d888d042e09ec0778981017603ec2968529234a543c067802c817702642c9854d0a2e012c5b0867b01de1bac01f84ef0d7201c41ce80ba81f7003c01f84ef0dd61c049b0830503ca2b62077c0a1179226d205dc67b0a9a02140258593013213645f985290ca24f0423d40a38a9a00fc2c98085014501c603880ef03290216b7f85932ea2003c27786fd076204a401f804b0d72026437580c311e604448c481ef11ca02ea025c59309de1bac042816d025604a40c1804b0dfa5bfc1d880c3005a462439a81368097003c025834701f5012e0b68129010a04ac8f7867b001e1bac2a68a4711a6043c1308305005a012c131976318ad043e007891b0a9a05b44698129010a04ac8f7803f0cf6060c04c84ef253a199cc028a390b62043a07dc16d0252021409591ef0dd600fc2c9888d0cf6060c277875901f64a745488c2f05ca032c380913b1add03ee375803f0b2622343ac816d0252021409591ef0132003c91282610742012c26c80fa82db13bcc7383b1285613bcc738099051e0fa20a8d13b0bda09aa096c9f112aa2d92061c03f076e3b0404cc3f501860f040078151013205b40de8180819b49941524099831a02640a8800f019a25540968906819b00fc33d93ef01860f841ec93310252085c06681cd04c211cc06786670966448cc0a80eb253904b69f780c307c204b40839815001e255464b83c10d6106360a893310f1a2a8204cc151001e00fc375816d031a25542c98098831b05b40a880c307820606249840c82db05442a79331001e2a8403b8a79161a19bcc6883c51f5e04643958bd482a3030c2a7800f007a052637e841d06821c9a061cab30186492446c40c38fda1cdc00781512e76003c1fa87ed0e824cc4559924902922bec54890eb148e05442a7941322422bec3c680c3041e03e48f6415182924cc41fa8ab3148e153c01e82e70c9647b46694149807e1fb43a0924926621cdc00783f50a9e0a7415290eb271204740a4803d068e04720a4d73b0691030e1a18907126e2e2c0618c66819f19ec2f68148819b19ec0118087019a249413b80ce829309840674147ad9a083209bc1ef1521048e0c0812c80430ec4016400f801e0082087c5ab2f3d012e33d804b0cce021c016847907b6176a025c089084d003e025867b00aa014c02692f5001e4cc42c88c3f092e113c75d400f8096003c02a80530cf61b640268123007e0a94382810f2dda154439b91990e420c7cc40912108f612d48918660821f012c029867b009a00fc15292f509de043c2a783f507e2520c3258a94821f003c025805500a61b6402681230f1a4bd4023801f007e07dc89084d90cf60a943758661021e1d1c28a95fd1855043e26c8737021d048e33d803f054a4bd4375858531e2048c64887ed2dda3aec07dc78d021d012e007830306021b6433d8705007e13bc37593ef0042186c147804b0b0a1604a08880d31e23244b67976701f61e341528ebb021f19ec3ac8b07052e0e7432990c48097003c01086d909de186c9f7867b007e4484330867f0096015c1f0805122ea1e3415281f5192e326458382d124e21a9a025c67b001e1b6427780210c364484330867f27de4f8c559855124e25a043c6804a819f198c17d8666809732645838297296500860078301060600fc33d802117ca00b436c8d6f07720fda010c00f06020832007c04b001e15442a78021019e4fbca358c4f026e16442c985850a2605b499e804f0696193c315810f217640945b281f70792279209bc00f0aa2008406793ef007e028e37580998eb22232025c00f0aa20084627867b0e0a00fc27786eb17ca012c09b88928097003c2a8854f0042033c9f7946b189e19ec01f84ef0096639c69e867b0bd60544684404b8cf615442a793ef00a2012c5488151007e3602007c021019e4fbca3585eb0bda313c33d803f09de5ddc9f1931727be1cdc007814728762f943c6802d07c21364a8b89f106e618ac0a4400f819e13bc9f7977727c651ac2f585ed0e0a2854143800f07c2076a010c0cf28d617b401093e32876033c01093e309de5ddc33d8705007e1bac5f280a301320f8444940a38042313c1bf819c8043417ca3585eb0bda313c33d8705007e13bc375854f031a008400d814724622bc432780730146333a0c6c54f019e51ac2f684ef033a07cc106861b0319067682f80cf27de313ca35867b0e0a00fc27786eb17ca224c30d85ed0cf62bc4327862b0f1a241c0ce82a5242e0144732880d13fa325c5c58625174906763c69945160e13648318eab211208ec05640cfa8d617b4627867b0e0a00fc27786eb03ce067c067854f0a9a154428a819d073a0e540628af1066906762f585ed0cf600fc0888053008e01340958a9102a3193c0e74149960e40da088c02d26ca04b2067c1490e0a51ac2f681e7033e0b4408c85df189e19ec01f84ef04ce1bac0628af117ca224c0178055008e0134ba192f5025646e4a0982b515221cdc694865b0cbe083c8cc87210c3e4d6c0a892632d02) (ReplayFast.packedGroup 6 0x19ec0b0807b00a6011c02a810f060a03e405a85ff000a0fd450a871d14d23c62002c07b2bf60cb40028e271e323c5477d823b080a2cca05ac07b045202d4afd8f1d000a389c78c8eef1df608ec2df894e816b285438e8ad481670d741519455033102c64c989c5137a4e9443c8817012b1f9c4be40038142099c05580b1016602d403e808100fe000c04a814b133a26cc4df815b0cde4fac0db88150d5e4eea0a5c07d010201ec03f8153108a4f140ab8996812b01f404089cb138a26dc9f38085108a4ecc4de40038006162404a814b014201f403f80cf02b205a47e88fdd05120a0c163981b153905a603e807f098a130c4d389b7130a4fac40b88eb28ea0fd448f41598142056426189b706c626120acc35d0dd201f4040807f1fca3f4414682830cba55947ea8feb0d2e3f6438d8fe882974bfc3e740cf80fa01fc4cb89830cde5f344b540958006026c05086e9136619bc2c489cb012a1ca44ce807900fa01fc0ad93eb102e23acbd3891f08b21794067857d09fa1664bee938312fd033e03e807f04c236843984095933a01f40408da30afe1664225815a8007052c39a80cf000605840b180950136085c330866704c2110c4524003819e060c050826702e201f4040807b00fe05bc0018153108a4f144cb89b702af26144d8830727d5054e03e807f241605444cd89c527d626220a8d20b10de01f4040807f27a215b49e68992800702ac00180b1016602d403e8081133a26cc4e589bf02b619bc0db86e51b5a3674b858d8e819f033c0a58abf0e6a026c05081512f3a229422b821703ca47120a8c0a12241033e050807d00fe033c4ce89cb037e271c0ad87290dc6505a067c3b900f2052c55f92ff0e6a026c05081511632033c4528e9d08b5033e04a80a1019e11cc0b0845708ce448a0a8c18901360d7437482610506097c32f802d2cfe43f408986dd0e221bfc37d87150e2643ac84d8b572051052e0c486e905d10446c4c80ef0aaa04444b5827912b25edc4b4814b12e24ab42c787532ea2291c0c581850bba444c2ce414b8e5a1b94096c07b00fe09543389102822301ec03f890b11f624143f3881303220952077c0ef022204862aa803c81df03bc09689d501de245c096897b138601f404093d110f2205c090412d807a244c0968551121d04de2ab803c825b01dc040807d274a21e440b87e7120904ae9ed87e681df044401e87550dd203bc4c98729025604b42a88986825b25a403e807b2be209f47198930825719c4337895b197a2612077c7550dd204ac13e8e3300ee01f403d807f0fce204c40a88490f724ef449e93e72f9a19c4077412b807a04ac2a88044825700f409587e7102621249f385510fce482c396807d00fe26bcbe68ba9197a19c44b1412b807a15444b84111822225ea090c7e7131d044603e807f131e5f3433689cc81f71834bf040ef926a32f449540398e0e06f418b80fb0072048433980bb037a03bc18b811117962eec5e986f30c721c2c463876b16de1aac17083d082230444090c0bb062e284c07d8317037a1c1c01c40fb81de0c5c07d80452eba04ac67e81bf024104ae18b80fb008a03bcbae86731606048631c82d481f703bc58181210a8218e41e580fa824303bc18b811119f631842a290f3118231846098153170904460888639056104460778b0281f719b492940ef81f619cc088812101de31ec35b8c7081df19cc077863315ca3ef2077c673079a03ba088c0fb0ce6255405d804b24920fd41e0954b1435043e1ae8589153a2be445240fb8cda0c5c0908abc81df18cc35940d98e0e002205dc6750176292cb188267021902ee5258675199902966c98d850d32366a051c377149902463388bb4810701dc91582fc80e300e49ee93ef148e003c01f84ef0dd601c438085e5189e054405240718072026400786490c560df41a4868d215d00e60078343007202647e180710096003c523812c80e300e4038804b0132003c6d48091014629bc04189550ce63172051c0992db6291c777800f04ce1364051409180e23bbc01c804b0132003c133901d0122407c23080830147407c070807b1f86406c54c937d0802100c3be9021204a60dc29785292abe0e0c7d39023201e406402e821e8123026454484d8810729bc4aa8d00807301c4025800f27de020c1a4812d27de026400782670a5e14a401c84af2242502453f8c4f101a4c0418240399f4e408c0d68f4b01fe3bbc03d901d094200e498480d901f20e0c8079019055a472201cd01d1f4e408c0d68f4b1dde00e480f80e108c20244948878081074fbc038804b0132003c27793e327ea628404180bb02d203ec07780a281f702649f198a100964fd4277800f00e24fbc04180bb029503be65184a90f1a5fd47789029164d02ee069972f2a82028c48d812d0692535c7a5901f20463bbc7dd82072039028e62c853a81074fbc038804b001e020c0dc81b503760d24a6b812d1e963bbc7dd90191f4e055c0ac4083a7de4fd4b9b407180964e2404c800f00e221040418fc3148e04b454c81f68107003c1a44071801e0d249f7804b0132003c9c48071025a020c537895514e1020e54c80f3261101c604198a126020144010404b82da03ec00780a30dd602640258085007e164c27786b900e25534446867b0252085c05d89030e0203bcbe2863115a503ee04c804b007e)) (q (ReplayFast.packedGroup 6 0x36fa0ffcc3317d62d3461b86f917f507d697884051c0d079e12f9805253907964868076810b55fc414808483b74b44a1541d386c62efa074d5c101d107461ae88c481bf037c13982e2839f0bac82441cdad5e047c63b8b9d2b4e350a0ddc07703a22c8a0dcc16f11821fec0489227199106de0438089269106c63978e3f0ce22f620d3c54333290696018902c83472e1c4fe40ab9e1202ac2d38f0c832b0654a938198833f17bc1b88076833b2bf49f7968a832f1c1c524419196ea39620a8c16f190d03a6b398961094a0d9c17a882910061db41c5838d2d66458407481a302a102d60ff80b4831b337c3948cd916da243460240c3916a532c0614189a2ee1b147fe418583420ab40d287c3025902463368090830705bc4608a4b0dc2228cb18981082df05bc0078a4b246602ee50f80bb154506062e0957e82df292c9198a0d00622a8ca57807682db2e5c0b4c90d184903f6375913b2eca082c28f4003800603f2047c003011d058e001847082c3000c97d415f800625120acc0030439055e001974c82a7000c9454151800656b20a5c0030eb904fe0018792825b000c95d412b80061e2a08ac0030ec1044e00191388223000c3f8410f949601e2077c1b117a20b845a140cf801e157a061c90d03fa5c62054d61f015102de16d98ce816b19d476240b3a332154401e8340816334fc6148b9b121a1aec35f857081573c245a0826f2091025604a823f0496422a04acbcf21490206958945480ff292c237407da38e0d64ca287b30e860a9203dcbf716a101e65508aa90e5201dc4868a0a808f011c554406f823201ba023c201141601dc5e68aa0805b0b6c6244005820e1c32001c02d000600140e9897d00fa01fc4ab899303fa5912016c003000a074c4e8400591820014336880f005a0a7c4b4402d80061f9ca578946804304c437598b4800b230440789770fce262a001c0ef1216001400188fa800b23dc010800500ed00860fc8076800b1b9c16f807b00fe09d435f812c80070014001807d010201ec02389c5127e00844de93a510f21eec04a40219242008402389cb0ea600b2023c021122e0014077807d00fe011c4cd89c112e626249f5881122da561c4a6404792421d4c023800510961ba403e808100f202ac01f888d0b1644244dd40ab816200fc446858b121d01e605588790f7600fc33d892100fa01ec0318079277a25ba055c07d01024e9401f80798cf624843a986e9111a018c2c589ae805b162c0614021800623c4491807d010200849d587b510de4f443dd8005109602144e0402181de242a002c00513260014001893f000a248401680791396503408c802080f3001403e807b137a01e440a87b9012b4ef44be4079800a0252016c005005a4eac3da920b012900b607789a2800b2484374800301de01e405580050b0e115427b88810f9e4f54640941102261664013801b133213e4372891f133e1a0437a866d1939001605580ef005a1ca44cb93e70cde212400240b1810201ec33983cd27f2503a055c07d00fe00b402393ab0f6a482c9f587bb0e52262c042c6e32bad011e00188f0805b248400180ef00fa01ec0168933133a260c4b587e7102a1ee49de89992dbe5032016c921005a149c0ad402d80fa01fc9f5880f10420d8c49085272306253a002c3ef12d5000e49080ef0222000c016800511f500b6001895d130601f403f8046800b00140168904808f25acb2281f9129100b61b1807d00fe0d54409819100f60952002c00312ce264c03e807f12fa49ec4ab4003810a000c016859d00f6020403f8f0b000a3c84bf582c4800b0204016807b000600140238f2c800b02140028003005a1674040807b15c63c84040807b0b3a05bc769807f1e1646fc05580b7010201ec2ff92890c323c1a023c0b31e5635e40028749008d02160028003005a02cc03d808100fe3c2c06a859d01a6467408a94410dd259fc79080850cb658a2042c08100f63cac7968749124500b6002802d089e4482016c005000600b476d912129fe49ac8ce8029020e50ac22d4047939627140a88ba913a100b637e80050cba1ba401693c9008e5104acf947c808f02cc002800300fa020403d8ee51dce3b7c3a48085016100b6059865d00060d7403e807b016a1654c0c802d1dca3b9c0cb8edf0e920464023402d86ba2ab4239800300f2057caf7802d00a6237a05ac005224102ce0028003016606d42ce89e9224102ceb9b8005810a0012023c993004304ac4be4005800a000c010816102c619f41ae8079010201ec03f8455290a1994a6c8f0b059204fc1308345054a2fbc18d402188aa1672002c58900060d740ca8081000a000c03d816100fe3c2c9e48f211dea0d74067838902c6021400186e9010201ec03f80051e163c5c78782852aca1c540104005957e0012010c58906ba0664040807b1e1e48a4715808100f601e403f8f0b04be4b341308d7909ee19ec2c4835d04ce008479180472312338477f80f91e4e1014059891f194265847968f070c0208ec3e48d210ed2252a059c0ab010201ec2ff85e50dba0c1418782231e2e0c747834047803e17ac1fc8a16804301e402a8020800b19ec0b180850b12000c03c80051692097c0594005afb216241ae800302c219ec6a88163010a02cc130865f2e2e162464897d9238a116403c8163005a13dc06386e905d2) (q (ReplayFast.packedGroup 6 0x4d541628d9f25d2369a060c01907fe011c20c80bf01ae108c6e380391bde091407280670ef21d9c3b9877f0bfe009439e873f0e661cec23a87f7020e013406f80c0820f371c01c8def0e7e1ba439d82a51afa28743c6845d29c1037e01c8def01ca09140838ddd055607ac187995b070e0b8c06f8267280235f2083c6cd2ff6009caa740d78dd2359c32583f500331ba400c86531ace041c70b4019804a011c01c873d0dd21bac39d810f00b6194c6f78dc7048a039401a81111c0e2de45a28113003205142ff84a9007237bc3b8877323b21dfcc8f94e11bba35f4165861901e664a470e80d71c160abc0cd93a2822712a401c8def0a520ff4a04852f1c3600ac70583912ff612840af8ddc822300e46f782450dd60f94242845d06ca35f2087c6e90ca6359a012c02508421e3c6fd80390e7e1ccc3749260804b009408786e91e75043e6b38e1707ea041e39e873f0e661cec0fb810f02d6015407cc4750fed009607c8107315e359c6ff8e1b004a13440fb81111c2e446c087411189a200e46f78d67008e371c12282ad1b6a50242978e0b1b3e128408940258e6662bc6ff80391bde1cfc08883a51b6a0e24375818d2236108470381f7078e0094668411181f21ccc083873d0bad041e07c8047020e136457783ff1c5262bc0884107808e00e439f873b020e0a9497f80c0822300e46b38def1b8e37fc70d8e1d01ca091401a82ad035e12940a941078e76324c56886cb09521cec8e192ff08ba011c01c83ff315e359c6f78dc71afa091438794e081f300e4c578def1ace011c6e3824501ca37fc88d8e07017e1cfc39986e91b6a0e9407c87790ece210c133800881f3019c034852901f102fe05f8d630086356a023c141008d0306365873b194e1982040c039048609046af4047b21204441ff81f300721cf439f87330dd21bac39d8423322e359c6f7803701ca04ac3fb91db1bba08fc15594430ee21de43cf876728aa0204082810704ce367c6d382e323be0304023412b8222108c2109962822b13a4104411182561e3c0fb80390e7e1cec25481751ace37bc02d810f01ca03e41048bef04ce0ff42ff85290a5e386c6cf81ad032a18646ee823f0222128470599290cba0a82088c2ab022a4bbc0884195835a00e46f780e500b61cf436586c90e7e1ccc39d8e1d0c3a0abc25291db025a1fdc8a595de82eb1ba414b412b825605046fb416b8dd61064965414180ae00e439f86eb0e7608245f7820d07da1214066412b83e61ba41048d6102563cec6fd413f847e0aac11294428257355401c8de504ce1ba4375824b272650a43b9869d0efe292c5d28b95079a118c5c5884d157602846bb410f8826102470340f99c06102c70b40bf806e00d46e04093879a141201dc6e90ae900e601d80390dd2640a01dc03b00721cf439986e90dd60fd429785370bae52b402f8e16807702fc049803b00721b243678339072e641205fc0390c22024c109830f00760e1c16886e90dd602fc1cb8325321237fc6da8d9f034201e403b80ad028205bc8f488c70f821f5c126824f03fa302c9a296af150902fe374810f1bf5024e01c86e900be3a4c1fa803880bf1ba475e403b80721ba41fa8653052e0d2c6fd40398dd2192c37498d1012637ec6da83971bfe06843748039120e1b2c39d80e104ce0b9407c80d3224630c48e18e1d291e02fca378ddd1afa371c02f803b01ba0ee434182bb01a6455409f845d1106116c2b085b50b52386a07cc0930072038417282671bf636d41cb8dff0342081c39e86cb0e7e1cecc1d849918623244a4780bf28de37746be81951b8e017c15b803b01ba05ac0958da70efe05d404640e18dd23be2049c6e931a2656c93586cb0d921b3c39d822924aa603201cc0f9320e0544463876b1182203c365873b300a30c410580bf1afa00e42dc948f1bba355c168866d2cc61aac24f820f012603845db8b4f03f60872070c0f9320e082c01c86cb0e766014618948f0e7a1ccc13f878d169e4a8c0c78e4e8127038424f82b91d8e17cc61e80930f021df43c392151076215c34484c90dde1fac0fe9552841f523c6ee82530dd634e461096f717b60a0c13f8d7d1b8e32b407081d703fa4ec498e98e1237500e601c816f1182355c71f420b81f2641c3758151118234cc6ab803131b103e637498d104161b2c39d98051862081c107865d1c3a12bca478ddd057250241dc821701f247acc8b8421222e066c70b8d671b6a1a0c04742178cba387415c82170436086210ed46f1b8d086e10d8681174d08663408c7e842f38441ff873d0e760c3c05f8d7d01c251bc6e382171ace6784214841f324a125c890421783ae08ec9af9370841f1b2c39d91c3096e1982105c6cb0e766014311820b1c3a12dc347420b8c46355c37886cb0dd61cecc028c31040e0b4439e820b2d3a2304448874f0d0219b4a3086c7184a345c25d83c11d8e125c1418bdc84171cec365867f0cc2188c378873d0e7e1ccc375820b08ba23fc1e684751c0e1fdc1d98b1c8417188c10588c102a1082e311873b0d9619fc33086f1300a30c4168873d1122082c133828304fe35f46e3803b291e377402f82b9095e1a0433694610d8e12ecb0283c10336125ccf08e4f1719082e4488681021a25d2103c6cb0e76021c0448666840b28746c141f59c22359c0fa81f684071ba410483470022) (ReplayFast.packedGroup 6 0x1ff2019c90d151d0096187895514c20c3c4aa8aa314960d9c18789550de61b8438588e12b5e230446588c310520e2c2cc867f06ce1ca434993e9230652745c486d51731006600c80250856009400c8425007600e4374803307ea0092019d8d100bd0096374878f052e00640199955004a1cf439f87330e7603e2019c1f7004a1ba4019878f052e381c2008e10804b1ba40128653004a10ac00c4025807600e4012804700ce3862012c0250a5e1ba404040258dd2009403d807f01030a5c70b407f8f1e01ee01d80251c3200e46f6801900f610ec34c8e0c80f7009401d8e190072019e6f686971c2d0096294801900ce4ddc0124067804a1cf439986e90dd6011ccb8405f9c3a37bc34c8e10808f10a400c403b80321cec39f803b0412012410681e31a1900ee0338047003200e439e873f0dd21cec02f8439086610f48e382a5092e038450e8d710075017e02f8475008e006401c873f0dd21cec6e28a1d238e0a9202fc0190e7a1cfc375808b0e7600e439f805f054a011c374820480cf011c00c80390e7a1cfc37486eb0e761ecc90b8101054a11bc03d8204808f1bac33f80470b3201fc525963900ce65f203fc07f00321cf439d818f0f1901fe02385990dd619fc00c873d0e7e1ccc39d807f00ce01ec6cb8a4b0fee58e421d85dd0a3501fe00c86eb087210f403f8067026101fe01c87330e761cf439f8080808f011c033c6eb00321cf439f846c80bf471c00c40478032011c212807b008e017c00c80390e7a1cfc399873b00ce10f403f80819b0a364c35087f680ff1ba4375807f2b9a01ae022962f00ed019e03d804700be1bac33f803900ce01ac0408ded1b62385470680ed093a36cc0228077023e24ec594818521f1020637585071b5e0112035c07b00321cf439f87330e76292c21587f680cf019c03584751b1901ee375813080d7107c00c4067803200e46f68e0d1c0610d43508e16808f017c375801903ee069c023806b00ce6444701406b8dd21bac2af40678dd6069c7068db3080601141e581ba808f011c00c405f80321cf439985d926ee175a023c0f7023500ce00c86eb322100be20081f6804b1b24366853a8033009400c80390dd2011c2ff805f00f601ac6af8de11b9a64bc8ff91d90ee200bc1ff8d110ca637ba017c0390dd64dc40338dbb005e00cc91881331b0901ae374807b00be011c2ff8025003200e439f873b00d60824918826709d200740ea8081325e02946ec82ab323a48548ec87f50ee20b8c1c380bf07fe34443298e10814b00e4c97873b0e7e082427481d5003a099c91885ff0e7a1ccc37586a10182035c1c380df00ce00cc09987f70c16029206fc7710ef247643b3991d05c60aa46e540d781821ba439d80390e7e082427481d5003a48c42ff80bf0ee24764c8e834b0001030637483ff0ca62caa05fc6eb00ce00cc0998d888103011c00c80d680f7011c012801900f602fc374824b047e640c6ee407b8072009402386e91b9a0204c818dee80bf006401c805f0412078c92f8267041a015c03d8deb1abe35d406f8de880f701ec02f81e3041a015c104826724be009400c80c1047e37646b98dd501bf11ac20294a68183006403d8047004a02fe6b28d5d0102030203dc73b00be497c39e801903c6083402b849700a600bc1048267008e009401c8ceb017e0cec06b873b0e7a125c2ff86e90dd61b7c06f8dd91af638046c982ab16f20ffc033813f026a1de4187817102f201ec3b3895505c64b5459640df8d421a6406f8e070c16382206fc25d0ee61dfc9be8d7d0c1635fa05fc0391bd6357c6ba8de9027a097202fc047007201ac05f805f1bdd02fe01c806b1b7600946e681d71abe0064c9786e9017e011c2ff865307fe4dc43b891d90442182cc90406b808e006403580d79aca1a84060c6991ace182c6b4406b808e009400c806b1bb21a8434c8ddd0c16377a035c0470dd2009405f806b006a17fc00c991f0f9a47643bf877128860ffc68886531c22041c12e990f1c0d01ae00c8dc30d421a640358dc6817f02fc0608d5b047e36e2060c24510b902fe01c8d5f1b7608ec6e6406b8c163722023c025003200e4374864b31a2359c6f78e111bba64bc155823f0d3238740fa83ff008e1974705806b1b8e07ac9b8830f0ef2656c3b3838705c6099c101406b8412497c1338d7d2626495c30b40478dd263443258e11007237bc11f869f325e1cf439f87330dd61cec6f1804703ba01ac0f980bf120e2e944ba88991006030418792f3006611143fb40c18dd22d4401c8def32b60e1c91387dc817f1ba432598d11bc6011c0a888bf119a342c4029223061e52540ff406b808e00e46f7873f0dd21cec6e3829d0f9228740f58009061e06f2012c01900721cfc374873b0426009432598d1291e359c6f78e11008e01ac6e3829d048a287459f8b3d0d321bb2035c0390e7e1cec0f08114808f099c10480391bde371c1348de2804b011c01280190c22186470886991c39011e01280390c2237ba012c039004a00646f586950c3237c2012c0190d2e1a8430c8e12803300641fa8024803305d400c4025b20e006600c84210952006401284231c2d009606080d700320ffc01280470072108c20c8def1b8e02fc12280e500ce1dc43cf91d9323e377406f806b1bc5037e16580390e7e1cec0f480df01e60a948b340df810e)))) (q (q (ReplayFast.packedGroup 6 0x6d408d829500365562051d38b15ea03cc3ab858f075e52fc051815d06f5067e0ab8142833b3ac46258e508337430c2b28fd882bf051c0af41438286057a032c3ff00c900ee1ff803a80630ffc0184199880a07da0cbc41103ed065620481f6831f18f40fb4185880607da0c1c40b03ed05e626281f682eb103c0fb416f882607da0b5c53f03ed059632181f682af15848ce403388aa00ca0a8c5890065051e2c28032828713dc01941258b2a0742091c0550245040e09b973a81e319b4ba3405982d60162070c66d17e9033e0988d8a818b06cc6d540bb8dfa352a04fc31b07c902662cc809e812b18d40fb409180ee056c2f78b1e80f338d41218f5680df02940a34009801211ba01dc0090a9100c6004854a804b002403c400d89e200ca004c03b164a003404a8009015a1b8432081511182232c3fd880f105201bc0188025012200cc04c87b71145026600480ad0076026466081c5191e0b840a14099801a162404a835d001200ec91381d303e633c4676966d028616641688a9c81230024056864102a222fc87b88c300761b840488a4f1a46347cbd38cd0804b0d742ca80a111be00940ab406f801202b43208151117e43dc4608095001a00ec045878d00de01dc0c28cc102b61a04b3698ef02f101be40787fb012a003401d8cc500de30da012c67b0bda11cc13081e70195003603b8009015a00ec05d80c5001a009463e8c7f0c5e4634622400d812a00ec05d800d0132031403b80090e0e634417f83c515ce31b433781cd01823192062c03b012a02ec0068099024902ee3c68095001e292c00487070c9602ec29e8196817700eca928131012a1c1c7d18f8f15ba03041a5409f8b36059204ac009015a00ec05d8095176a5c546194095817600440568641001200ecbd78cc12e2a2f1a004c00900760fd400640918dc20714837400980121e32018c03b186e30244ca8bfa801300c404a85e5036e002404f81f70182163418186db0e060244050835d11be03140cc409f8cf2027c0ba97e6812305bc067809500120304048803b1a6e063460f8195162d02465258543032d002601d803106020254067867905e605bc46087fb0bca1c1c132800908aa046c0c1809103720c24765811f1555033e04a858d0bca06dc018830306021b6c2a68102812b00c4181830105e605bc45f90f7118221c43fd88c30bca02b4370878d036e19e404a819f04ca1f8c22a803301c241bc6fa80f1012206c42c883e32ced02563c680310336003c0fb83030db6292c01d8707193e025464091e70376131462f8032812b1c1c32980ed0b2a1d6433c8a4b015a1c1c067818f21963abc18e80d70129066e525803b26622b740cbc03b164a0692070c03b17c25c0461b40d18bca06dc06380d104be2ce2018c5e501c24d840184027804e006c01482f8832b322c6554185a466230440787fb00de1e320bcc59902cb3b34019403b8f1a059418b816f118205e40fe803a82f30c5c0b788c11496182471f417589a2163422983d682cb0c5c0b788c1149619b4b18816482d71644b734165853e2ffa0afc57b0065055e923819882a71ca41c6927f2e22207a066c0a1007e19f406682a514ba48c45b840c18cfa163406041458a4e00ca0a0c6e72f2904fe72585651d3101be913922b03e601ba00cc01905d101b600c806c827b006496f40c58032031209ac019111904b600c92dc825700641c9411b80322bda08ac0190d59044e00c82368223006430a410f80325f72083c01915c1040600c98c281f30064c6340ed80324432074c01930d9038600c951a81bf0064bda40d980324a7a06bc0190739030600c914e817f00648cb40b1803207ba052c0192275020600c874680e3006436e403b96ce38fa00bc5870065003600681f7002e00ec6298c09004a01c4674854500962cd4ac54071801a00ec604801703ee314c31f8bac807700ec00680d880770034383801703ee00ec0128ae717d631fc6228c8b1d6e01c463b403b8096005e00681f715fa005c61b800d03ee2bf400b8beb001a07dc57e8017181207dc57e808106ce00ea00bcaa30102232c45f90f7148603a4530400d83ee003400b81bd154606f457e87290dde32bcb72401780ee06f438381f7002e06745218119052e0bfa00bc01700ee2c040de8a42802f06f400b8c35001a07dcb4580a504222ef2052c1f7037a01dc006801700665a2c05280811192222445f880521ee23044388c350de60bd418c80c1017e166ca1680b081831fecb59880f1a8e2f7c0ad98e104e22d6205fc21117c102c62cd983131de138c9fb8e6b06de0db4c4484c702ae04b43e991e125364f442b484ed088d02960de808111821fec9158e85037a3112040d3cb2f95005e0de81652d162a8c00b88bf2795005e3838201148622ec551400d8f1a02940de800d00ee07dcb458aa3152e35ac01986ef002e13c40584017837a54949f88017279623043fd885b01020acc05f8032802f06f463b8b232b76005a05fc6ef09ee02c6443859927a9029600681bd0e0e5a2c14b8653032e012c2af408b80325e3a006c0190eae0d64006888c8103307ca638c6c80ff1bfc391407b8cda019e31b803905c25412005c6370015017e26081f6806702c43948077006602b2023c3cb03ed00ee39486e1118222fc46588a321ee20a48f98afe806300c40c1403983fa) (q (ReplayFast.packedGroup 6 0x528c39c809e812f002480f8005218201dc061800f02620e6c7c5816b2c5d001601287ef0012407c00780051f1602741cd80a7012e42d2053c00f001202b403b930d16ca07f482a409d813a003c00280ab0272029a055c005013a003c0289303285602aa053c0ab01da0f9204ec025001e001485a809d1d1a060c86287190181027690b85f700350016007802501ae431409880050df61c8c39a92d1216a060c00d8e8d0bf202745284005804a035c8628529281202ec06486fd306e1c8c74687370306050c85a8005014d035e012871925a242d40078131018302ac076801a81770ff40079678815700240d481c68147002407781ce81330024104810d01de0bac6de40958012082408680ef05d64132031c00f008a01dc6a38047012a0c8c2e9403d82ca19bc07e40178012005c01e85c50012009476e8c1f031a0b8469b87292306207c413882921ee22243ad94652f4619ac5ec8d15007e018c02281c90132054c3a886910b8d026669b87290132345476e97a2810b04c4a918f4a807b2e4c00bc017008a00f4395816d00fb0cac03b403d828a0092019c03f0269005e00b80090cda06340e48b97010a55fc31b8ce30e561aec41084bb0986224468b961d0cf200ca00bc0090e5206340e486e30cda0214cc8927e801300240078a85015a0024007807700822a2a004c0090e5a0bf2004c02500fa01dc00b93b7015a002408f803d0a7a0e1c0518a97123229e417e87e916b21dac44280d702c5028e03b80ad03fa02aa03ec01700fa028c057c2c300ed02ae58f82fc8147005c03b80ad001e04a4040c90d2a4901f6007866d195e04a4a924017804a01f419f80ab0ce219b40578bbd004a19ac01e807d0e3e01dc29e8755052602046448017071e343c05140af804a19b4337866b007a01dc29e9683015e0a4c00b8a78815f009403e833f00ee00f429e80af002e0a0462240af804a01f419f8c648157009401e853d031201da03ec02500fa1d5405d4097808e5492045c047059d01f605680ab004a02bc91d80970116003c06080e1041248c498696171f0e066403e8e3c81c3022c00781311eb9030601294f5011600f429e800f20aa22cc0b940af804a48ec04b807703fa2c9405780c101c205e43f78025164a01dc01e853d0312056c2f781bf0502005c27540e1804a53d4045803d0a7a003c09881728183009403b86e7007a14f40078d3719563b2c915880110062224bd18d15018201140bc80990b8502be03b81fd011602ba061c7ef004902ae007808b00ee038459680ab0d76030a070c08b00ee1ca448680af801e5492055c00f011601dc4868b2c812f00943f780250eaa105404b843718060d6463c83a0812f009426c80970902121420a94f30ede02bc0e083a10116003c62198fb02ce459c05540af804a022c26c809709021dbca798477090a10bc20a80d5095612b40f8937b18f202ae012861f0782022c01e853d001e310cc7d996b310e535c0558ac3158203845624097804a105426c808b0eaa025c07b84e101aa046c21b80af29e5046e1ac8494815f03dc27084d9015e193204bcc0f012e00943aa88e3041253d4308811c812f12a460794091bfa1d0c08d408b8246025c00783e50256022c0918097026d04ae0128123012e0d6c3aa83a9180e009400783e5007a1554294801b025504de26c800f14d2006c85a4097804a1d541ad812907460ea4160835f00ee4a5c17692872742025c0a68119332e0bf2095c20920a6406c85a8cd7217104a6012875501d9048600797268173036c25f4079817201e206bc13702c9028e01294f3001e1d5409580d7024602b4090993302ca028ccbe4121804a035c00781312d0604840564123826e0092090c2090022559a08dd70f09b102268318e6d03064172025c04b02360484091818301123932091d0d50aca3f82090c197030a04fa08dc11b032e061474f411b9d52060c86d404b833a23440cc804a822b1b0ca85410382623d4207ec05f2c5502de3738179016d031603b8ab7121a2c8a006c00d02bd02ce0b58047016500ce1e0803281670254360408186b60544040409786b6025a043c4e903c22c6202ac32700ed00ce00b80330919012e7f490e70aca438a010ce411f3a05bc7cf400f804a0154043800f00423f0a007c00f2dda1cdc05940218aa2003c37e8087007a13bc2c89743068201cc46d81010c9a181c308802100960bac08e40899d46159475440878aa200f400781030e6e05243f640558aa200f400783410621003e00784ef00aa1d0439b81470b220094ca7861f01123224008872b0e0a30042ef808700e1022602a858b004a154401e8593001e13bc38280fd16ca0bac5b980111fdd021e38286d90d6a045202ac00f004a154401e808700aa25e44b289a113a625444a1908d1319015606280252dda01540914087804a5bb406281230236031401285df2dda0484ca78055010e02248ba866882430094b7680c511e6015208dc11b00ed01560948055001e0a2c64983d91a5d046e0628119220e02b2062d751004900b62f2802c814f066c85f401b8c4e249a004d5eb00360022051c3a506b2276416d844d213d0026090800880370464051808b0eae163c1ad8193018a4e2c2ec80f30b96154cc94811b0912029c00d819e81470464012855506b61d5c05183a527162bd42c7835b0326) (ReplayFast.packedGroup 6 0x59475590e5032a316c86e4003815a003c0188007004201242228e6d013a019400284451cda59e4098809d01fa39e411c8e8300c203b458e8e9b0086099c0af81550316075c0b880c1061e448c0a28ead1d2e00d415c8e2d1cbe03740d0808d0f021df490a80030d06089a024c031000e001406091ed01d66244082810902560cf201fc00520c6015c8304031800e00c48f680c7001e6244b93810b021204441184031800e008400780310326019407182bf23b600fcc4a81290e6a1ce40308163054500fe0c991db1cda04c4008806500921cdc01f4049800a0c740328049087e00dc00c4193857e5c9c118400980120e6a03fc0091259009603f8024831f00246f9418d80122b8a0c5c009296106160048b14830700241f9417f80120f420b9c337004905be00481a8824f049c012416d80123b420b3c0091dd9058e00492c682bf002474e415d91b600920aac00924d5054e56a802482a300241b0414d80124ed20a4c00916c9051eac18024828b002492a4143801216da09fc009311504dec4c8024826b5d24012412f801261c2095c0092fd504a601280092f0d048ebbe80248243539c012411ba9460092087d12f0049041e2ab802482031c8401240fd8e360092077c753004903ae37f802481cb1bf401240e38df60092070c0090319036e00483808173002453040798012297a034c00914cd0196323802480c3002417540578e3e0092029c725004901460048cf4809f002467b404d8e32009201bc71d004900c601291db1cda3a0c1238eab0c8e01448ed948f05364bac0c581308043001c0308031004202b401b8009004a001477684450202156c288843e806f0274821824320c500d6012804d0dfe59e4b9897e715e500860128031006e01840038005006a0afc010810704621444b93855b087d0086018800700a600140308025063a0084024c511022100d685180ad0492476c8254031804a00dc00380050c8e0124029803123b6523c19080352096423c84e801105360bf407597aa806b0afc090823080630094002871f006242142889081001e14c40989087201205c44e44031804a002400280ad20d60bac38f90851bae376c38b861f0202410c01a900901c601943bb800f10d600c40988f6713c205fa024c077015a08ec0028037000e5e6c30f8adb004a002430f871b009e1aac628804919d9013e012861f0d52191c87786ab009e353c52a8cc0809f009438d86810f6e2f84024d33101da04c201bc10f006d00fe4538024806f003c01b803f015a092c122841d20c500de01f8049015a0094072800504960914831904320ba191cbfd80370466416c18783251f5a06acaad806480935c9c003403f888a001a010c557087d001e01280210092191c02b807901b63e0400380fd1c820834027803f015a08fc7b9948f2539001e010804901c201e40f18f7903c23dcc015801d00d23e6406d8f8100ae099c010800f047e03bc7cb83ed08ba11f40038c0d109a495c05c406981b63e0403c80fd1c8201a40f08f73021f08fc05640ef847e039401b80ef097d01a6012804900f203f4720844100ae099c0b9820d2876013c7cb800732ea21343c0877500d23d3a07ec0210856012206dc07901b6457472040db80f2015c14880070042303406d8065004a008402480790c8e52247b9805704fe3de413380ef8ee21f6c0aa40799ec601e40568f81004a0024010804900ae191cc45867b32723dcc11d80e18856390203cc0ad004a0b447b18057004201243238245047239047b9948f238e0a6a02bc00905d63e041048f63015a014600482e11669012601280091f3e008400280ad00923e0477698751e9e229c9358e9d05d618dc5b28139285646dc95082f100f10126120824b048e3dcc72083751ec50086004804900423e7c9208e4100a20384007836b1ec602b41228e9d1f010146007800900423e7c3088f730bfe01249208e4122ea3e841d88d911b2a0facb6483e500a23d8c22e800704760054aa98f810f9a0bac3bf82671099012601280211f3e05cc7cb81951c8201cc01280571f0200847cf81731f2e065472084511ee601247b182390159015e0128f9700423e7c0b9819501dd00860108f8100ae3e5c0c180efb28a390202bc0211f02653472080ef00ae3d8c12480ac804303f4004811b1ec6048c7cb8057076204bc30f800525e2184c3d980210a4a043c1a0412383061ecc720411b848e02b207ec6971f4103be1d8800f07d503860128173032a4d647cb40d780122dca064c0250c3e61d40c740a98012063403386e70e52528400480a90d56006458a40c180120d02019c151006502ae00b8b168153005c55a409f802e279a04ec09d211209241238e7924520f7a04ec23d047608e475592292145025ec1c802480a700241a080048077005c5674005804a001401d9055013a191c03b80ad03fa027a01dc025000a025c012800f000a155c05490c52462107421590b51d1a00ec09990c11f16141c03b80ad013e004c543403b804a00dc00285572182013c0298f191f16036c283806528b600ea054c0251dae0012053c0091a5a02a204fc009015a2a8c1f98a9f212a1a04c4590c6813b0274862814f015902760128005012f191cba44005804a025c002800f013a3a3490b94a30e6e1ce47398138813b0094002800f012e43040ca90b50762))) (q (ReplayFast.packedGroup 6 0x2ee439b8739000a624472b817900d639ea00dc01b0012009c71e8007020e0c3c2978529281239147488e8b00ba03fc0d6813b094247a40178c0f00ea38a47408e5902b23a52017c01b0012001c0838001004e00bc744830f1c7a14bc72280ff0a523a440d6813b0f4220f4a048e8b26420012017c00f2619009e0048001001e009ca2a401f981e018400289e114d1000600d80070a5214bc0838035005e4464004830f01760ff400f83ab00e63a247228e911c7a010c02e81ad01fe04ec3d0814b03ae0764000948f1cfd00d6734802f1da9006e0038107003614bc0179118803700d40038107000a29a40cc81972176013400d4035800e041c0048075082a00c406d8152806314bc003401b800e041ca04939d000a006c2ca812c8037001c083800f0262006c7c3402f801203540c78152804705245bf4009800e041c01180c30012001c0178061003a076c4da402f8046001406180090042033453440238186008c071800909b2303c20a8595004219f405087a513d2338427a806e805701dc014c0ad00d2010405c4023800e041c061802309b200140148001250a588cabc802e804702b40048023006208d411980d500560ff2018c595000e00c407680a10cfa013482c8bef327d00c6030864d2fad00be002817902a2336a014c05f009205e41e98d1a8047001c011843d0c99008e8e38009004604e40a34023800e041ca8c4009801e0022010c209002205bc824401d94d20012004c009002b041c003400981860024035952532ca05e4336807700ce0532004c007026214f47a5814302920024023850f10be225408a8076801b053403b4007800e057400686110c99003608d800d000e039402580e90e6a62540ae8e1f0dae198a006c00702361ce439a80c302ba039400a861108a2523c018800d065e14dc196853302264324036813d00e2001406a82bf078600740438021007e008a006c00702ba184408d873504b208a2003c15d000e10ac00680ad000e012c0ae861f002a1ca40148a9f017201dc3408140805302b4006815d0c3e0d5c00a400d805202b4ab0800102361ce400687370186003c9db802f0142605a017c66d02920642006c00f000e3b74025802902ba187c00a87290412558467388a3113a22b400686810d4a035c2f08602801b1ca45a78ba3016a2cfa003c029006a003400e800702ba187c061800f002a1ca476e82092ac2339ca01817f030a02cc06b4007803a001408d87390e6e1cd4061800f002a12a427080f3000e168c1068af9000202b445c819106a601040a4400d8052046c39a9217006a00343d985a2801b082400780c302361cd40ae87370386001402f92170bf201dc30f80150e5219342ff800d0396061c0179052806b4904014800f261a0472014c0c30052303c002811b006a007400783e5078201840ae861f002a1ca44f08179015a031403b804500f20b5cb468084806b057c01a40298052003c76e82d102ba187c00a87290d0222c4025813f015a00a400a8681219a0b440ae866d0172030cab7836302b61a0430f80372ae600fe2dd8423000900de47388eb0ed620a40c086a8805302b4014804b153d00a603b8041002b02b400a804b0052003c09a861f006e30ec69c8d4f03fa05f428385d2806f2a8c0098076805300540148005084604d2014c015006e012c09f90cd1bf2018413380ad09761a5434890cb001e048406187350052000415c803f042a01fc215841d09865f6c74781f304fe0a448488f1b0bf21e1468b8463183500fe61d890d1a9d005601b80c300c6303c00a4037815a013c071810f00ca014c39a873701de018c007803f05c205e402880e1000a011c0b581c3006e42da01fc04f021e0194071805301de003c03180ad212e379c0b5803e809f057430f80591876013c0568d4f05c219b46f38ece80b3057432680ad00b20004215842311720014061807f0b82064202cd48f02361ce439a808700b101fe03b80131a8d0166104810d0145012e032810e8093068c26c8004806f22e415e8d3a806b03d4892921702d900c6a478e1f01f60b3407581ed01961cd402940298e72523c04a80a72912021a011c5c12045007600e802f02ea3a2200ed0b703323a3a00ac1790009001e00380150c99006e0bc806a800f0054015800704a1005600a801b0a66036200dc01d045600ac01197e70256641200ac0150c2200a4030801a805300ac00a95fd08e5006e060801a8043330c048401b8412047200ac0e302021cd439c8015017e02c405280c700fe01841ea401581c6040408780150a660e6436940158182043a006c31316f2068c79290a12102005482e4007801e63ea001c003000e316c00280c10006006c02b800d000e54642928021088a00a2010c31d0221006e0568007000a000ca8c8167001a00840808c5b0c0e037c30884450c3e00c400d80351cda39e411c8e83025e00da006c021000a000c0b3800d0c9a0402006c0070006003c62d8005000e000c02b8529001a14941fe80d501f2034c29781670182012436c80db067901260029519001a003c1fe80d501f2059c06f94550053022404e80ac801b5024a8c8029003e0ec409980bb001a034c0ab804a807f05a469b4037815a546422281332e6200c402c801a806b0654635803e80633a6c0bb9080804302b40018007001e001407e80372a32) (q (ReplayFast.packedGroup 5 0x6600e8137000234640b581791995005e5f08bc71152493a00ac00500ee00ac3738003015a187c00a872900fa0064010803d016e006c00e8016803301f439480050b1e009c3388019002d009e001801f0b1e00ac03b80ad05c2187c373812680030004019401980020062012c00102e5003e00784168043003c022401d800203b200bc00f17b100560078a8a8013003c69c4005801200140564009801201dc01586e7015a29e400a8aa28013002400b89ec8013003c0158017015a0b84055801d02d6003c0558077023e0024015401d801e01dc0158017015602b408f82e1003a0724004c009152d007600780770156047c001801f0205005e000800f002e1634001801f0c3e00ac03b80ad147612ec010866d003900860fe80030c3e011cb7740178006187c03b802b015a07f400b800f008a05e403d400580ee00840208004804301dc0fe80030c3e005e02385d28027004c05c8013002e27b403b85ff004202b455186810e5200040a7814101da4eda00bc00f015a0b840b88131002e01dc08f80130bfe00240a48f49027e3d543408aa2804300840098aa28043008434087290006187c00980770dce337450c4021802602e200dc00f1a2900060008002802701dc00980ac801b1934001400780ca000a002c00f0009000e03b80290006001c03b801b001a19b4551812505f9003600d8007000601dca1581190019006e65780ae800f4edc03b80ad000e01a405c8729022d001e00780ad276e3b7403b8097000e2a8c16e8066800f02f417e4003801e008403b801b023e00940988edd015a001c0be8a19154602e40c1891d0e5200240a48f531e925bec0b2814f02aa1a6c06884cb0005006e00d80ac804b4edc0108077015a006c08f800c8037006c03b402383121af435f94ba8043003c04f400181fa000200fc05700010076002803b015202aa00dc9ed008227ca00ac7290079002600b800102ce02b403b8009276e0036b3782fc801301dc09182fd010600243fd915f1545001e03b8267000e02b400682d9026201846c381de801b001c056807700d21ca40ef40098192022a003c00d32ca099c030820900ee07e416c8dbd010100060618000800b005c58d4001801e02b403b8001019e2434002400180620054003800100120ccc3088009004a1cdc39c88f3001e0fe49f28af9003e008404d8c84800f001c083801b00120004003801d004a1cdc39c8023004e14bcb5d830302f606340079732804f0ca408840238a4a001a00ec007009a008c076801c80470184010401b80ea105406d40058262008a000c009000e003c08380010036485c8ad92c122ba0dd401280f71942) (ReplayFast.packedGroup 3 0x1000e004c00180ad0e52079454f4003802601dc0028d4f0012000c007866d0045000e03b80051a9e0024001801f0cda02b404a81fd003a024c69240059a9e0014056807703fa0024015805b0006187c170866d0072019c3ea8821115a039c12691832afe03c415c81a10b82127c04782d702c100160028107000100160158001015a009403b801300162a7a000c005001a1ca439580010131003600a8055001a02b4002807700561b9c01e801714f2000c056861f00ee1b9c6578a19002200b200bc119285629e200ac055015a0054002807700561b9c170803d03be005c00c801d1a45)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38218 : (runProg 6 (evenMask 217) (s38218,get4 s38218 0) p38218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h64 h76 h80 h84 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R Z7412 u80 80),(R u1 Z3 1)⟩,⟨Z884,(R (R (R Z4758 u12 12) u76 76) u84 84),Z884,Z884⟩,⟨Z1829,(R Z5340 u90 90),Z1829,Z1829⟩,⟨Z2620,Z6610,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,Z7607,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R (R Z4860 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1961,(R Z5502 u127 127),Z1961,Z1961⟩,⟨(R u56 Z2830 56),(R Z6829 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z4985 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6954,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4369 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5133 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2346 u125 125),(R Z6111 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7123,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7449 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z940,(R (R (R Z4784 u12 12) u76 76) u90 90),Z940,Z940⟩,⟨(R u99 Z1849 99),(R Z5377 u90 90),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u56 Z2667 56),Z6715,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z293,Z3789,Z7707,Z293⟩,⟨Z1126,(R (R (R Z4892 u12 12) u76 76) u114 114),Z1126,Z1126⟩,⟨(R u7 Z1992 7),(R Z5535 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2897 56),Z6861,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z460,(R (R Z4043 u12 12) u76 76),Z460,Z460⟩,⟨Z1372,(R Z5035 u127 127),Z1372,Z1372⟩,⟨Z2187,(R Z5741 u114 114),Z2187,Z2187⟩,⟨Z3118,Z7003,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z713 7),(R Z4448 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1653 u80 80),(R (R Z5177 u84 84) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2415,Z6245,Z2415,Z2415⟩,⟨Z3424,Z7166,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨Z977,(R (R Z4806 u12 12) u76 76),Z977,Z977⟩,⟨Z1871,(R Z5421 u93 93),Z1871,Z1871⟩,⟨(R u56 Z2684 56),Z6743,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R Z7759 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z4927,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2042 56),(R (R Z5572 u93 93) u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4127 u84 84) u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5071 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2254,(R Z5837 u127 127),Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z7064,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z762,(R Z4627 u114 114),Z762,Z762⟩,⟨Z1712,(R Z5225 u93 93),Z1712,Z1712⟩,⟨Z2472,Z6370,Z2472,Z2472⟩,⟨Z3471,(R Z7305 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7557,Z141⟩,⟨(R u117 Z1056 117),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z5454,Z1928,Z1928⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6789 u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z3881,Z7815,(R u7 Z338 7)⟩,⟨(R u56 Z1200 56),Z4956,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2081 u120 120),(R Z5626 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6926,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,Z4227,Z629,Z629⟩,⟨Z1554,(R (R Z5105 u84 84) u93 93),Z1554,Z1554⟩,⟨Z2295,(R Z5990 u28 28),Z2295,Z2295⟩,⟨Z3322,Z7087,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4738 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R (R Z5302 u114 114) u127 127),Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6450,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7372,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7418 u80 80),(R u1 Z7 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1833,(R (R Z5346 u90 90) u114 114),Z1833,Z1833⟩,⟨Z2643,Z6626,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,Z7625,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z4866 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1966,(R Z5511 u93 93),Z1966,Z1966⟩,⟨(R Z2851 u53 53),(R Z6840 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3997 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4992,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2157 u46 46),(R Z5687 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3092 u64 64),(R Z6972 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z687,(R Z4391 u93 93),Z687,Z687⟩,⟨Z1614,(R (R Z5142 u84 84) u114 114),Z1614,Z1614⟩,⟨(R u126 Z2384 126),(R Z6130 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,(R Z7131 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7456 u80 80),(R u65 Z32 65)⟩,⟨Z954,(R (R (R Z4788 u12 12) u76 76) u90 90),Z954,Z954⟩,⟨(R u99 Z1853 99),(R (R Z5396 u90 90) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u56 Z2671 56),Z6723,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z298,Z3825,(R Z7736 u28 28),Z298⟩,⟨(R u7 Z1132 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5544 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6875,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z473,(R Z4051 u84 84),Z473,Z473⟩,⟨Z1378,(R Z5041 u127 127),Z1378,Z1378⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5767 u127 127),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7023,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4473,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u80 80),(R Z5185 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2427 u43 43),(R (R Z6309 u28 28) u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,(R Z7198 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R Z7512 u28 28),(R u65 Z64 65)⟩,⟨Z986,(R (R (R Z4814 u12 12) u76 76) u93 93),Z986,Z986⟩,⟨(R Z1895 u53 53),(R Z5429 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6765,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3863,(R Z7763 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z4938 u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R (R Z5586 u93 93) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z6896,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4139 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5078 u84 84) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5846 u127 127),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3231,(R Z7071 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z774,Z4667,Z774,Z774⟩,⟨Z1724,(R (R Z5234 u93 93) u127 127),Z1724,Z1724⟩,⟨(R (R Z2480 u46 46) u64 64),Z6398,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3495,Z7316,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3727,(R Z7578 u28 28),(R Z165 u12 12)⟩,⟨Z1077,(R (R Z4838 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1936,Z5465,Z1936,Z1936⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6796 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),Z4964,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2091 57),(R Z5632 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6932 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4259 u90 90) u93 93),Z647,Z647⟩,⟨Z1566,(R Z5115 u84 84),Z1566,Z1566⟩,⟨(R Z2318 u46 46),Z6026,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3333,Z7095,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4743 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u114 114),(R Z5320 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z2548 121),Z6502,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7390,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7439 u80 80),(R u1 Z15 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4771 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1837,(R (R Z5362 u90 90) u127 127),Z1837,Z1837⟩,⟨(R u99 Z2649 99),Z6682,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z270,Z3776,(R Z7648 u28 28),Z270⟩,⟨Z1114,(R (R Z4878 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1973,(R Z5516 u93 93),Z1973,Z1973⟩,⟨(R u56 Z2881 56),(R Z6845 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4012 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨Z2171,Z5700,Z2171,Z2171⟩,⟨Z3102,Z6987,Z3102,Z3102⟩⟩,⟨⟨(R Z700 u80 80),(R Z4416 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z6149,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,(R Z7136 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7464 u80 80),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1857,(R (R Z5402 u90 90) u127 127),Z1857,Z1857⟩,⟨Z2676,Z6732,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z307 7),Z3829,(R Z7740 u28 28),(R u7 Z307 7)⟩,⟨(R u7 Z1141 7),(R Z4908 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R (R Z5550 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2937 57),Z6881,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4067 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1387,(R Z5050 u127 127),Z1387,Z1387⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5773 u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7039,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4523,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5200 u90 90),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u107 Z2434 107),(R Z6334 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R Z7522 u28 28),(R u65 Z68 65)⟩,⟨(R Z996 u28 28),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1902,Z5436,Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u120 120),Z6777,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z3873,Z7788,(R u71 Z330 71)⟩,⟨Z1182,(R Z4944 u90 90),Z1182,Z1182⟩,⟨Z2067,(R Z5602 u114 114),Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z606,(R (R Z4168 u84 84) u114 114),Z606,Z606⟩,⟨(R Z1469 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2271 107),(R (R Z5862 u114 114) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3235 u64 64),(R Z7078 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z782,(R (R Z4691 u114 114) u127 127),Z782,Z782⟩,⟨Z1735,(R Z5246 u127 127),Z1735,Z1735⟩,⟨Z2497,(R Z6410 u28 28),Z2497,Z2497⟩,⟨Z3503,Z7338,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3735,(R Z7588 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1083,(R (R Z4847 u12 12) u76 76),Z1083,Z1083⟩,⟨(R Z1948 u46 46),(R Z5472 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6805,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3975 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4973 u93 93) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5638 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z6937 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,(R Z4275 u90 90),Z652,Z652⟩,⟨Z1574,(R Z5120 u84 84),Z1574,Z1574⟩,⟨Z2325,Z6046,Z2325,Z2325⟩,⟨Z3351,Z7099,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4749 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5327 u90 90) u93 93),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2576,Z6530,Z2576,Z2576⟩,⟨Z3545,(R (R Z7401 u28 28) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R (R Z7444 u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z924,(R (R (R Z4778 u12 12) u76 76) u114 114),Z924,Z924⟩,⟨(R u99 Z1845 99),(R (R Z5367 u90 90) u114 114),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2658 99),Z6698,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z289,Z3783,(R Z7694 u28 28),Z289⟩,⟨Z1121,(R (R Z4884 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1977,(R Z5524 u93 93),Z1977,Z1977⟩,⟨(R u56 Z2888 56),Z6857,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z440,(R (R (R Z4025 u12 12) u76 76) u114 114),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5019,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,(R Z5732 u114 114),Z2180,Z2180⟩,⟨Z3114,(R Z6996 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R Z704 u80 80),Z4431,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1639,(R (R Z5166 u84 84) u114 114),Z1639,Z1639⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3415,Z7158,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R Z7482 u80 80),(R u1 Z40 1)⟩,⟨Z971,(R (R (R Z4799 u12 12) u76 76) u93 93),Z971,Z971⟩,⟨Z1862,(R Z5410 u90 90),Z1862,Z1862⟩,⟨Z2680,Z6736,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z312 7),Z3835,(R Z7745 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R (R Z4915 u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R Z5566 u93 93) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,⟨Z1391,(R Z5063 u84 84),Z1391,Z1391⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z5782 u127 127),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u126 Z3203 126),Z7055,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5207 u90 90) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3456,(R Z7295 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3707,(R Z7529 u28 28),Z87⟩,⟨(R Z1046 u53 53),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5442 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2757 117),(R (R Z6783 u28 28) u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z334,Z3877,Z7808,Z334⟩,⟨Z1193,(R (R Z4951 u90 90) u127 127),Z1193,Z1193⟩,⟨(R Z2077 u120 120),(R Z5611 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2962 121),Z6919,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R Z4191 u90 90),Z620,Z620⟩,⟨(R u126 Z1541 126),(R Z5095 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2280,Z5959,Z2280,Z2280⟩,⟨(R (R Z3315 u120 120) u127 127),Z7083,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4734 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R Z5271 u114 114),Z1740,Z1740⟩,⟨(R Z2504 u80 80),Z6430,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3515,(R Z7357 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3741,(R Z7593 u28 28),Z194⟩,⟨Z1099,(R (R (R Z4853 u12 12) u76 76) u114 114),Z1099,Z1099⟩,⟨Z1953,Z5489,Z1953,Z1953⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6813,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z4980,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5652 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6942 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,(R (R Z4292 u90 90) u114 114),Z663,Z663⟩,⟨Z1585,(R Z5127 u84 84),Z1585,Z1585⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨Z3357,Z7113,Z3357,Z3357⟩⟩,⟨⟨Z875,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z875,Z875⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5333 u90 90) u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2584,(R Z6555 u28 28),Z2584,Z2584⟩,⟨Z3563,(R Z7406 u80 80),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R (R Z7413 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z885,(R (R (R Z4760 u12 12) u76 76) u84 84),Z885,Z885⟩,⟨Z1830,(R Z5341 u90 90),Z1830,Z1830⟩,⟨(R Z2634 u35 35),Z6614,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,Z7608,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z4861 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1962,(R Z5508 u127 127),Z1962,Z1962⟩,⟨(R u56 Z2831 56),Z6834,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3992 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z4986,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,(R Z5662 u127 127),Z2140,Z2140⟩,⟨(R u121 Z3059 121),Z6957,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R Z4371 u93 93),Z683,Z683⟩,⟨(R Z1604 u127 127),(R Z5136 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2377 126),Z6114,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7124,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7450 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z941,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z941,Z941⟩,⟨(R u99 Z1850 99),(R Z5380 u90 90),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2668,(R Z6716 u80 80),Z2668,Z2668⟩⟩,⟨⟨Z294,Z3818,Z7725,Z294⟩,⟨Z1127,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R (R Z5536 u93 93) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6869,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1373,(R Z5036 u114 114),Z1373,Z1373⟩,⟨Z2188,(R (R Z5742 u114 114) u127 127),Z2188,Z2188⟩,⟨Z3119,Z7010,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z714 7),(R Z4467 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u80 80),(R (R Z5178 u84 84) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2417,Z6269,Z2417,Z2417⟩,⟨Z3425,Z7168,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7496,(R u1 Z45 1)⟩,⟨Z980,(R (R (R Z4807 u12 12) u76 76) u114 114),Z980,Z980⟩,⟨Z1876,(R Z5424 u93 93),Z1876,Z1876⟩,⟨(R u56 Z2685 56),Z6747,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R Z7760 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z4931 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2044 56),(R (R Z5575 u93 93) u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2946 57),Z6892,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4128 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5072 u84 84) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2256,(R Z5838 u114 114),Z2256,Z2256⟩,⟨(R u126 Z3208 126),(R Z7068 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z768,Z4643,Z768,Z768⟩,⟨Z1714,(R Z5227 u93 93),Z1714,Z1714⟩,⟨(R (R Z2475 u46 46) u64 64),Z6382,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3472,Z7312,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3715,Z7559,(R Z162 u12 12)⟩,⟨(R u117 Z1062 117),(R (R Z4833 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1930,Z5457,Z1930,Z1930⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6792 u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z3882,Z7835,(R u7 Z339 7)⟩,⟨Z1203,Z4958,Z1203,Z1203⟩,⟨(R Z2082 u120 120),Z5627,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6928,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z632,(R Z4231 u114 114),Z632,Z632⟩,⟨Z1557,(R (R Z5108 u84 84) u93 93),Z1557,Z1557⟩,⟨Z2308,Z5998,Z2308,Z2308⟩,⟨Z3323,Z7090,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4739 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R (R Z5313 u90 90) u93 93),Z1756,Z1756⟩,⟨(R u57 Z2515 57),Z6486,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,Z7375,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7419 u80 80),(R u1 Z9 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1834,(R Z5347 u90 90),Z1834,Z1834⟩,⟨(R u99 Z2645 99),Z6666,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z247,Z3763,Z7628,Z247⟩,⟨Z1110,(R (R (R Z4867 u12 12) u76 76) u127 127),Z1110,Z1110⟩,⟨Z1969,(R Z5513 u93 93),Z1969,Z1969⟩,⟨(R u117 Z2863 117),(R Z6842 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3999 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R Z4996 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2159 u46 46),Z5691,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6976,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z695,(R (R Z4399 u93 93) u114 114),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5146 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6131 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7457 u80 80),(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z4789 u12 12) u76 76) u90 90),Z958,Z958⟩,⟨(R u99 Z1854 99),(R (R Z5397 u90 90) u114 114),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2672 56),Z6725,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z302 7),Z3826,(R Z7737 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z4904 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z5545 u93 93) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6876,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z484,Z4055,Z484,Z484⟩,⟨Z1379,(R Z5045 u114 114),Z1379,Z1379⟩,⟨(R u107 Z2222 107),(R Z5768 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7024,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4485,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5192 u84 84) u127 127),Z1659,Z1659⟩,⟨(R u107 Z2428 107),(R Z6313 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3441,(R Z7200 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z7517,(R u65 Z65 65)⟩,⟨Z989,(R (R (R Z4815 u12 12) u76 76) u93 93),Z989,Z989⟩,⟨(R Z1897 u53 53),(R (R Z5430 u93 93) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6771,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3864,(R Z7764 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z4940 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,(R Z5592 u114 114),Z2057,Z2057⟩,⟨(R u121 Z2951 121),Z6897,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4147 u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5852 u127 127),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R Z3232 u64 64),(R (R Z7072 u28 28) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z778,(R Z4671 u127 127),Z778,Z778⟩,⟨Z1726,Z5240,Z1726,Z1726⟩,⟨Z2482,Z6402,Z2482,Z2482⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3729,Z7583,(R Z166 u12 12)⟩,⟨Z1079,(R (R Z4839 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1937,Z5466,Z1937,Z1937⟩,⟨Z2772,Z6798,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4965 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z5633,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6933 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4263 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1568,(R Z5116 u84 84),Z1568,Z1568⟩,⟨(R Z2319 u46 46),Z6029,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,Z7096,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4744 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u114 114),(R (R Z5321 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7391,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7440 u80 80),(R u1 Z16 1)⟩,⟨Z917,(R (R Z4773 u12 12) u76 76),Z917,Z917⟩,⟨Z1838,(R Z5363 u90 90),Z1838,Z1838⟩,⟨(R u99 Z2651 99),Z6686,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z271,Z3778,(R Z7688 u28 28),Z271⟩,⟨Z1116,(R (R Z4881 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1974,(R Z5519 u93 93),Z1974,Z1974⟩,⟨(R u56 Z2882 56),(R Z6846 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4019 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1360,Z5013,Z1360,Z1360⟩,⟨Z2173,(R Z5707 u127 127),Z2173,Z2173⟩,⟨Z3103,(R Z6992 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4419 u93 93) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1633,(R (R Z5151 u84 84) u114 114),Z1633,Z1633⟩,⟨(R u126 Z2393 126),Z6150,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z7141,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7475 u80 80),(R u1 Z37 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1859,(R (R Z5403 u90 90) u114 114),Z1859,Z1859⟩,⟨(R u56 Z2677 56),(R Z6733 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3830,(R Z7742 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z4909 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5559 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),Z6884,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4071,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1388,(R Z5056 u127 127),Z1388,Z1388⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5774 u114 114),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3200 126),(R Z7043 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4527,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5201 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2438 107),(R Z6338 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3449,(R Z7248 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R Z7523 u28 28),(R u65 Z69 65)⟩,⟨Z1023,(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5437 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6779 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z3874,Z7791,(R u71 Z331 71)⟩,⟨Z1184,(R (R Z4946 u90 90) u114 114),Z1184,Z1184⟩,⟨Z2069,Z5603,Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z6911,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4172 u84 84),Z609,Z609⟩,⟨(R Z1470 u30 30),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2273 107),(R Z5868 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3302 126),(R Z7080 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4692 u114 114) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1736,Z5251,Z1736,Z1736⟩,⟨Z2501,(R Z6411 u28 28),Z2501,Z2501⟩,⟨Z3505,Z7339,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3737,(R Z7589 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1088,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1088,Z1088⟩,⟨(R Z1949 u46 46),Z5486,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2789 62),Z6807,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3976 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z4977 u93 93),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5641 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z6938 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,(R Z4283 u90 90),Z653,Z653⟩,⟨Z1578,(R (R Z5121 u84 84) u114 114),Z1578,Z1578⟩,⟨Z2330,Z6050,Z2330,Z2330⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩,⟨⟨Z864,(R (R (R Z4750 u12 12) u76 76) u127 127),Z864,Z864⟩,⟨(R u99 Z1797 99),(R (R Z5328 u90 90) u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2579,(R Z6533 u28 28),Z2579,Z2579⟩,⟨Z3546,(R Z7402 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R (R Z7445 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4779 u12 12) u76 76),Z926,Z926⟩,⟨(R u99 Z1846 99),(R (R Z5372 u90 90) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u99 Z2659 99),Z6702,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z290,Z3784,(R Z7695 u28 28),Z290⟩,⟨Z1123,(R (R Z4887 u12 12) u76 76),Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R Z5525 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2890 56),Z6858,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z446,(R (R (R Z4027 u12 12) u76 76) u114 114),Z446,Z446⟩,⟨Z1368,(R Z5020 u127 127),Z1368,Z1368⟩,⟨Z2183,Z5733,Z2183,Z2183⟩,⟨Z3115,(R Z6997 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z705,Z4439,Z705,Z705⟩,⟨Z1641,(R (R Z5171 u84 84) u127 127),Z1641,Z1641⟩,⟨Z2404,Z6166,Z2404,Z2404⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R Z7485 u80 80),(R u1 Z41 1)⟩,⟨Z973,(R (R Z4800 u12 12) u76 76),Z973,Z973⟩,⟨Z1863,(R (R Z5411 u90 90) u127 127),Z1863,Z1863⟩,⟨Z2681,Z6737,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R Z7746 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z4919 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5567 u93 93),Z2030,Z2030⟩,⟨(R u57 Z2942 57),Z6888,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4093,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,(R Z5066 u84 84),Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R Z5788 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3204 126),Z7056,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4567 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5215,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2459,Z6358,Z2459,Z2459⟩,⟨Z3458,(R (R Z7297 u28 28) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,Z7534,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z4828 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1919,Z5447,Z1919,Z1919⟩,⟨(R u117 Z2758 117),(R Z6784 u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z335 7),Z3878,Z7809,(R u7 Z335 7)⟩,⟨(R u56 Z1195 56),(R Z4952 u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2078,Z5612,Z2078,Z2078⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,(R Z4199 u93 93),Z621,Z621⟩,⟨(R u126 Z1542 126),(R (R Z5101 u84 84) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2282,Z5974,Z2282,Z2282⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1743,Z5272,Z1743,Z1743⟩,⟨(R Z2505 u80 80),Z6431,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3517,(R Z7360 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z4854 u12 12) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,(R Z5493 u127 127),Z1954,Z1954⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6814,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z3983 u12 12) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1245 57),Z4981,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5653,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6949 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4307 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u93 93),(R Z5128 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2342 u125 125),Z6082,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7114,Z3359,Z3359⟩⟩,⟨⟨Z877,(R (R (R Z4755 u12 12) u76 76) u84 84),Z877,Z877⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2585,(R Z6562 u28 28),Z2585,Z2585⟩,⟨Z3564,(R Z7407 u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7415 u80 80),(R u1 Z5 1)⟩,⟨Z887,(R (R (R Z4761 u12 12) u76 76) u84 84),Z887,Z887⟩,⟨Z1831,(R Z5342 u90 90),Z1831,Z1831⟩,⟨Z2635,Z6615,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,Z7623,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R (R Z4862 u12 12) u76 76) u114 114),Z1106,Z1106⟩,⟨Z1963,(R Z5509 u93 93),Z1963,Z1963⟩,⟨(R u56 Z2834 56),Z6837,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z4989,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2145,(R Z5666 u114 114),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z684,(R Z4379 u93 93),Z684,Z684⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5138 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z6126,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,(R Z7128 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7451 u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z942,(R (R (R Z4786 u12 12) u76 76) u90 90),Z942,Z942⟩,⟨(R u99 Z1851 99),(R (R Z5381 u90 90) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2669,Z6717,Z2669,Z2669⟩⟩,⟨⟨Z295,Z3823,Z7728,Z295⟩,⟨Z1128,(R (R Z4896 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u7 Z1997 7),(R Z5540 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6872,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,Z5037,Z1375,Z1375⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z5746 u127 127),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3120,Z7011,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z716 7),Z4469,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u80 80),(R (R Z5181 u84 84) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2423 u43 43),Z6277,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,Z7184,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7499,(R u65 Z62 65)⟩,⟨Z982,(R (R (R Z4812 u12 12) u76 76) u127 127),Z982,Z982⟩,⟨Z1893,(R (R Z5425 u93 93) u114 114),Z1893,Z1893⟩,⟨Z2686,(R Z6754 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R Z7761 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z4936 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2047 56),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z531,(R Z4131 u84 84),Z531,Z531⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2259,(R Z5841 u114 114),Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R Z7069 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z772,(R Z4647 u127 127),Z772,Z772⟩,⟨Z1718,(R Z5228 u93 93),Z1718,Z1718⟩,⟨(R (R Z2477 u46 46) u64 64),Z6386,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3475,Z7314,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3725,Z7566,(R Z163 u12 12)⟩,⟨(R Z1070 u93 93),(R (R Z4836 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,(R Z5458 u114 114),Z1931,Z1931⟩,⟨(R (R u117 Z2769 117) u125 125),Z6793,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z3883,Z7844,(R u7 Z340 7)⟩,⟨Z1210,Z4959,Z1210,Z1210⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6929,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z638,(R Z4232 u114 114),Z638,Z638⟩,⟨Z1558,(R (R (R Z5109 u84 84) u93 93) u114 114),Z1558,Z1558⟩,⟨Z2310,Z6010,Z2310,Z2310⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4740 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u114 114),(R Z5314 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6494 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3525,Z7383,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7420 u80 80),(R u1 Z12 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1835,(R Z5350 u90 90),Z1835,Z1835⟩,⟨Z2646,Z6674,Z2646,Z2646⟩⟩,⟨⟨Z268,Z3764,(R Z7633 u28 28),Z268⟩,⟨Z1112,(R (R Z4876 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1971,(R Z5514 u93 93),Z1971,Z1971⟩,⟨(R u117 Z2864 117),(R Z6843 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4000 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5000,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R Z5696 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6982 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4400 u93 93) u114 114),Z696,Z696⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5147 u84 84) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6138,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R Z7134 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3632,(R Z7458 u80 80),(R (R u65 Z34 65) u67 67)⟩,⟨Z961,(R (R (R Z4791 u12 12) u76 76) u90 90),Z961,Z961⟩,⟨Z1855,(R Z5398 u90 90),Z1855,Z1855⟩,⟨(R u56 Z2673 56),Z6726,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3827,(R Z7738 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z4905 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5546 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2933 57),Z6877,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4061,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,(R (R Z5046 u114 114) u127 127),Z1381,Z1381⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5769,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7026,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4487,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5195 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R Z6325 u80 80),Z2431,Z2431⟩,⟨Z3443,Z7210,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,Z7518,(R u65 Z66 65)⟩,⟨(R Z992 u28 28),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1899,Z5432,Z1899,Z1899⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6774,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z3866,(R Z7765 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z4941 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5596,Z2058,Z2058⟩,⟨(R u121 Z2952 121),Z6898,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z599,(R Z4159 u84 84),Z599,Z599⟩,⟨Z1461,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1461,Z1461⟩,⟨(R u107 Z2269 107),(R Z5855 u114 114),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3233 u64 64),(R Z7073 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4687 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,(R Z5241 u114 114),Z1729,Z1729⟩,⟨Z2488,Z6406,Z2488,Z2488⟩,⟨Z3500,Z7324,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3732,Z7584,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1080,(R (R Z4842 u12 12) u76 76),Z1080,Z1080⟩,⟨Z1943,(R Z5467 u114 114),Z1943,Z1943⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6801,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z3898,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4969 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z5636,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,(R Z6934 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z650 u93 93),(R Z4267 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1571,(R Z5117 u84 84),Z1571,Z1571⟩,⟨(R Z2320 u46 46),Z6030,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),(R Z5325 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3533,(R Z7398 u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7442 u80 80),(R u1 Z17 1)⟩,⟨Z921,(R (R Z4774 u12 12) u76 76),Z921,Z921⟩,⟨(R Z1841 u35 35),(R Z5365 u90 90),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u99 Z2655 99),Z6690,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z287,Z3780,(R Z7692 u28 28),Z287⟩,⟨Z1118,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1118,Z1118⟩,⟨Z1975,(R (R Z5520 u93 93) u127 127),Z1975,Z1975⟩,⟨(R u56 Z2884 56),(R Z6847 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4021 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5014,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2175,(R Z5711 u114 114),Z2175,Z2175⟩,⟨Z3104,(R Z6993 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4420 u93 93) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1634,(R Z5155 u84 84),Z1634,Z1634⟩,⟨(R u126 Z2394 126),Z6151,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,Z7146,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7479 u80 80),(R u1 Z38 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z4797 u12 12) u76 76) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1860,(R (R Z5406 u90 90) u114 114),Z1860,Z1860⟩,⟨(R u56 Z2678 56),Z6734,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3832,(R Z7743 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z4911 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5564 u93 93),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4079,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1389,(R Z5060 u84 84),Z1389,Z1389⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5777 u114 114),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 Z3201 126),Z7049,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4531 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5202 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),(R Z6342 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3451,(R Z7293 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R Z7526 u28 28),(R u65 Z70 65)⟩,⟨Z1024,(R (R (R Z4821 u12 12) u76 76) u93 93),Z1024,Z1024⟩,⟨(R u117 Z1905 117),Z5438,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2746 117),(R Z6780 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z332 71),Z3875,Z7803,(R u71 Z332 71)⟩,⟨Z1187,(R Z4947 u90 90),Z1187,Z1187⟩,⟨Z2071,Z5609,Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z6913,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,(R Z4184 u84 84),Z615,Z615⟩,⟨(R Z1471 u30 30),(R (R Z5088 u84 84) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2274 107),(R Z5915 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3303 126),(R Z7081 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z811,(R Z4731 u127 127),Z811,Z811⟩,⟨Z1738,Z5261,Z1738,Z1738⟩,⟨(R Z2502 u80 80),Z6418,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3509,Z7348,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3738,(R Z7591 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z4849 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1950 u46 46),(R Z5487 u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2790 62),(R Z6808 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z3977 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R Z4978 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R (R Z5642 u114 114) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z6940 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z654,(R Z4287 u90 90),Z654,Z654⟩,⟨Z1579,(R Z5125 u84 84),Z1579,Z1579⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3353,Z7103,Z3353,Z3353⟩⟩,⟨⟨Z869,(R (R (R Z4751 u12 12) u76 76) u84 84),Z869,Z869⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5330 u90 90) u93 93),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2581,(R Z6535 u28 28),Z2581,Z2581⟩,⟨Z3547,(R Z7403 u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7447 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z935,(R (R Z4782 u12 12) u76 76),Z935,Z935⟩,⟨(R u99 Z1847 99),(R Z5375 u90 90),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,Z6710,Z2661,Z2661⟩⟩,⟨⟨Z291,Z3786,Z7700,Z291⟩,⟨Z1124,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1124,Z1124⟩,⟨(R u7 Z1986 7),(R (R Z5526 u93 93) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2891 56),Z6859,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z450,(R (R (R Z4028 u12 12) u76 76) u114 114),Z450,Z450⟩,⟨Z1369,Z5029,Z1369,Z1369⟩,⟨Z2185,Z5736,Z2185,Z2185⟩,⟨Z3116,(R Z6998 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z707 7),Z4443,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R (R Z5172 u84 84) u114 114),Z1643,Z1643⟩,⟨Z2409,Z6209,Z2409,Z2409⟩,⟨Z3420,Z7163,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R Z7488 u80 80),(R u1 Z42 1)⟩,⟨Z974,(R (R Z4802 u12 12) u76 76),Z974,Z974⟩,⟨Z1864,(R (R Z5417 u90 90) u127 127),Z1864,Z1864⟩,⟨Z2682,(R Z6738 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R Z7747 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z4920 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2038 56),(R Z5570 u93 93),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2943 57),Z6889,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4095,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1393,(R (R Z5067 u84 84) u114 114),Z1393,Z1393⟩,⟨Z2242,(R Z5817 u114 114),Z2242,Z2242⟩,⟨(R u126 Z3205 126),(R Z7058 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4587 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5216 u114 114),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2461,Z6359,Z2461,Z2461⟩,⟨Z3469,(R Z7298 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,Z7541,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4830 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z5452,Z1924,Z1924⟩,⟨(R u117 Z2761 117),(R Z6787 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z336 7),Z3879,Z7810,(R u7 Z336 7)⟩,⟨Z1196,Z4953,Z1196,Z1196⟩,⟨(R Z2079 u120 120),Z5615,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6922 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,Z4203,Z625,Z625⟩,⟨(R u126 Z1546 126),(R (R Z5102 u84 84) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2285,Z5978,Z2285,Z2285⟩,⟨Z3319,(R Z7085 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4736 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R Z5276 u127 127),Z1749,Z1749⟩,⟨(R Z2506 u80 80),Z6442,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3519,Z7365,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,(R Z7595 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4857 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,(R Z5494 u114 114),Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6816,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,(R (R Z3984 u12 12) u76 76),Z387,Z387⟩,⟨(R u57 Z1248 57),Z4983,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5656,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6951,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4311 u90 90) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5131 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2344 u125 125),Z6094,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z879,(R (R (R Z4756 u12 12) u76 76) u84 84),Z879,Z879⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5338 u90 90) u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2586,(R Z6563 u28 28),Z2586,Z2586⟩,⟨Z3566,(R Z7409 u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7417 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1832,(R Z5345 u90 90),Z1832,Z1832⟩,⟨(R u99 Z2642 99),Z6622,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,Z7624,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R (R Z4863 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1965,(R Z5510 u93 93),Z1965,Z1965⟩,⟨Z2842,(R Z6839 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4990 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2151,(R Z5686 u127 127),Z2151,Z2151⟩,⟨Z3071,Z6965,Z3071,Z3071⟩⟩,⟨⟨Z685,(R Z4383 u93 93),Z685,Z685⟩,⟨Z1606,(R Z5141 u84 84),Z1606,Z1606⟩,⟨(R u126 Z2382 126),Z6127,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R Z7129 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7455 u80 80),(R u65 Z31 65)⟩,⟨Z943,(R (R (R Z4787 u12 12) u76 76) u90 90),Z943,Z943⟩,⟨(R u99 Z1852 99),(R Z5395 u90 90),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2670,(R Z6721 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z296,Z3824,(R Z7733 u28 28),Z296⟩,⟨Z1129,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R Z5541 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6874,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4049 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1376,Z5040,Z1376,Z1376⟩,⟨(R u107 Z2219 107),(R Z5762 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3121,Z7022,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z719 7),Z4471,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u80 80),(R (R (R Z5182 u84 84) u114 114) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2426 u43 43),Z6286,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R (R Z7192 u28 28) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R Z7502 u28 28),(R u65 Z63 65)⟩,⟨Z983,(R (R (R Z4813 u12 12) u76 76) u93 93),Z983,Z983⟩,⟨(R Z1894 u53 53),(R Z5426 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2700,(R Z6764 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),Z3862,(R Z7762 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z4937 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,(R (R Z5580 u93 93) u127 127),Z2048,Z2048⟩,⟨(R u57 Z2948 57),Z6895,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4135 u84 84) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z5842 u114 114) u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7070 u80 80),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z773,(R Z4651 u114 114),Z773,Z773⟩,⟨Z1723,(R (R Z5229 u93 93) u114 114),Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),Z6394,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3489,Z7315,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z164,Z3726,(R Z7568 u28 28),Z164⟩,⟨Z1076,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1934,Z5462,Z1934,Z1934⟩,⟨(R (R u117 Z2770 117) u125 125),Z6795,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z3884,Z7846,(R u7 Z341 7)⟩,⟨Z1222,(R Z4960 u114 114),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z5631 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6931,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4251 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1560,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1560,Z1560⟩,⟨(R Z2316 u46 46),Z6022,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z7093,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4741 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R Z5319 u90 90),Z1760,Z1760⟩,⟨(R u121 Z2547 121),(R Z6495 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,Z7384,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R (R Z7434 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1836,(R (R Z5351 u90 90) u127 127),Z1836,Z1836⟩,⟨(R u99 Z2647 99),Z6678,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z269,Z3775,Z7638,Z269⟩,⟨Z1113,(R (R (R Z4877 u12 12) u76 76) u114 114),Z1113,Z1113⟩,⟨Z1972,(R (R Z5515 u93 93) u114 114),Z1972,Z1972⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6844 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4011 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5006 u114 114),Z1341,Z1341⟩,⟨(R Z2162 u46 46),(R (R Z5697 u114 114) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6986,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4415 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5149 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2390 126),Z6145,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z7135 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7463 u80 80),Z35⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1856,(R Z5401 u90 90),Z1856,Z1856⟩,⟨Z2675,Z6727,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),Z3828,(R Z7739 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z4907 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5549 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2936 57),Z6879,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4063,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,Z5049,Z1384,Z1384⟩,⟨(R u107 (R u99 Z2224 99) 107),Z5772,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u62 Z3181 62),Z7033,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4515,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z5198 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2432 107),(R Z6330 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3445,Z7213,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,Z7520,(R u65 Z67 65)⟩,⟨(R Z995 u28 28),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u117 Z1900 117),Z5433,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6775,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z326 71),Z3868,Z7787,(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z4942 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z5598,Z2061,Z2061⟩,⟨(R u121 Z2953 121),Z6899,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z603,(R Z4163 u84 84),Z603,Z603⟩,⟨Z1464,(R (R Z5083 u84 84) u90 90),Z1464,Z1464⟩,⟨(R u107 Z2270 107),(R (R Z5856 u114 114) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),(R Z7077 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4688 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1734,Z5245,Z1734,Z1734⟩,⟨Z2491,(R Z6409 u28 28),Z2491,Z2491⟩,⟨Z3501,Z7328,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3733,Z7586,(R (R Z189 u67 67) u76 76)⟩,⟨Z1082,(R (R (R Z4843 u12 12) u76 76) u114 114),Z1082,Z1082⟩,⟨(R Z1945 u46 46),Z5471,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6804,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3973 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4972 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5637 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3019 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4271 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1572,(R Z5119 u84 84),Z1572,Z1572⟩,⟨Z2321,Z6031,Z2321,Z2321⟩,⟨Z3341,Z7098,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4746 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u114 114),(R (R Z5326 u90 90) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2561,Z6526,Z2561,Z2561⟩,⟨Z3534,(R Z7400 u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7443 u80 80),(R u1 Z18 1)⟩,⟨Z922,(R (R Z4777 u12 12) u76 76),Z922,Z922⟩,⟨Z1844,(R Z5366 u90 90),Z1844,Z1844⟩,⟨(R u99 Z2656 99),Z6694,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z288,Z3782,(R Z7693 u28 28),Z288⟩,⟨Z1119,(R (R (R Z4883 u12 12) u76 76) u114 114),Z1119,Z1119⟩,⟨Z1976,(R Z5522 u93 93),Z1976,Z1976⟩,⟨(R u56 Z2885 56),Z6851,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z436,(R (R Z4023 u12 12) u76 76),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5015 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,(R Z5716 u127 127),Z2177,Z2177⟩,⟨Z3106,(R Z6995 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z703,Z4427,Z703,Z703⟩,⟨Z1637,(R (R Z5156 u84 84) u127 127),Z1637,Z1637⟩,⟨Z2396,Z6154,Z2396,Z2396⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7481 u80 80),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1861,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1861,Z1861⟩,⟨(R u56 Z2679 56),Z6735,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z310 7),Z3833,(R Z7744 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z4914 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5565 u93 93) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2940 57),(R Z6886 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4089,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1390,(R Z5061 u84 84),Z1390,Z1390⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z5778 u114 114) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 Z3202 126),Z7054,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4551 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5203 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),(R Z6343 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,(R Z7294 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R Z7527 u28 28),(R u65 Z71 65)⟩,⟨Z1044,(R (R (R Z4824 u12 12) u76 76) u93 93),Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z5441,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),(R Z6782 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3876,Z7806,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 Z1191 56),(R Z4950 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2074,Z5610,Z2074,Z2074⟩,⟨(R u121 Z2961 121),Z6918,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z618,(R (R Z4187 u84 84) u127 127),Z618,Z618⟩,⟨(R Z1472 u30 30),(R Z5089 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2276 107),Z5947,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3306 126),Z7082,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5262 u114 114),Z1739,Z1739⟩,⟨(R Z2503 u80 80),Z6429,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3512,Z7349,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3739,(R Z7592 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z4852 u12 12) u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1951,(R Z5488 u114 114),Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z6810,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z4979,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5646 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6941 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,(R (R Z4291 u90 90) u114 114),Z657,Z657⟩,⟨Z1584,(R (R Z5126 u84 84) u127 127),Z1584,Z1584⟩,⟨Z2336,(R Z6062 u28 28),Z2336,Z2336⟩,⟨Z3355,(R Z7108 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z873,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z873,Z873⟩,⟨(R u107 (R u99 Z1802 99) 107),(R (R Z5332 u90 90) u93 93),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2582,(R Z6538 u28 28),Z2582,Z2582⟩,⟨Z3550,(R Z7405 u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7448 u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z938,(R (R (R Z4783 u12 12) u76 76) u127 127),Z938,Z938⟩,⟨(R u99 Z1848 99),(R (R Z5376 u90 90) u114 114),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2666,Z6713,Z2666,Z2666⟩⟩,⟨⟨Z292,Z3787,Z7703,Z292⟩,⟨Z1125,(R (R (R Z4889 u12 12) u76 76) u114 114),Z1125,Z1125⟩,⟨(R u7 Z1987 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2894 56),Z6860,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z459,(R (R Z4031 u12 12) u76 76),Z459,Z459⟩,⟨Z1370,Z5034,Z1370,Z1370⟩,⟨Z2186,(R Z5738 u114 114),Z2186,Z2186⟩,⟨Z3117,(R Z6999 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z710 7),(R Z4447 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R Z5173 u84 84),Z1650,Z1650⟩,⟨Z2411,Z6226,Z2411,Z2411⟩,⟨Z3422,Z7165,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7490,(R u1 Z43 1)⟩,⟨Z976,(R (R Z4803 u12 12) u76 76),Z976,Z976⟩,⟨Z1870,(R Z5418 u93 93),Z1870,Z1870⟩,⟨(R u56 Z2683 56),Z6739,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z4921 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R Z5571 u93 93) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2944 57),Z6890,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4119 u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1427,(R Z5068 u84 84),Z1427,Z1427⟩,⟨Z2253,(R (R Z5827 u114 114) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3206 126),Z7059,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z761,Z4623,Z761,Z761⟩,⟨(R u65 Z1703 65),(R Z5221 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z6362 u28 28),Z2463,Z2463⟩,⟨Z3470,(R Z7303 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,Z7555,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4831 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R Z5453 u127 127),Z1925,Z1925⟩,⟨(R u117 Z2764 117),(R Z6788 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z337 7),Z3880,Z7813,(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),Z4955,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),(R Z5616 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2965,Z6923,Z2965,Z2965⟩⟩,⟨⟨Z626,Z4211,Z626,Z626⟩,⟨Z1553,(R (R Z5103 u84 84) u93 93),Z1553,Z1553⟩,⟨(R Z2294 u76 76),Z5986,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3321,Z7086,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1751,(R Z5292 u114 114),Z1751,Z1751⟩,⟨Z2507,Z6446,Z2507,Z2507⟩,⟨Z3521,Z7366,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R (R Z4858 u12 12) u76 76) u127 127),Z1103,Z1103⟩,⟨Z1959,(R (R Z5498 u114 114) u127 127),Z1959,Z1959⟩,⟨Z2825,(R Z6819 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z4984,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z5657 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6953,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4343,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5132 u84 84) u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2345 u125 125),Z6098,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7120,Z3373,Z3373⟩⟩,⟨⟨Z882,(R (R (R Z4757 u12 12) u76 76) u84 84),Z882,Z882⟩,⟨Z1818,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1818,Z1818⟩,⟨Z2613,Z6594,Z2613,Z2613⟩,⟨Z3568,(R Z7410 u80 80),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38218 ok38218)
