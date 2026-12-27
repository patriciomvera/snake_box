import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85770967105564) (lf 972891879862042662) (lf 155653)) (node (lf 90068884532267569981440010) (lf 954848888547098652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 105559827677238) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 118758396878886) (lf 2007219) (lf 2007219))) (node (node (lf 774704907278172292) (lf 11543863340) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040583343) (lf 102259682132008) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 8486484160886587736122) (lf 136904298930389) (lf 136904298930389)) (node (lf 140753462083774) (lf 1769504) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 86871553228934) (lf 12483354682) (lf 86871553228934) (lf 86871553228934)) (node (lf 12684992669) (lf 864785692227010604) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 9150639012831959007304) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309867) (lf 7453160222693544607756) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 119856096297046) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 1053944574500094004) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 128657491050586) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 999917874599149590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 981870489734168604) (lf 891820490707484740) (lf 1335435)) (node (lf 26941055131661) (lf 8634031075386093895708) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 136347495530550) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 1044939575409836094) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 119855827861556) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 6711509032) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844702937114) (lf 105558888251456) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3449251) (lf 107763280150566) (lf 3449251) (lf 3449251))) (node (node (lf 102815008792731) (lf 954873081494143048) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 94563771973676) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 15033172044) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 7010501415318493364236) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 1053962168901124186) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1053952271081603124) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407546245323) (lf 136354877866086) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408231) (lf 7453250302382673575962) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 8781587036667273412678) (lf 13221666949)) (node (lf 130303739125925) (lf 94561624227880) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151123) (lf 15033172022) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185273) (lf 82473304375316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 5100716043) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 123152013983784) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 123158187999296) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 13154844740) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 9060401228) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1116987273641639980) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 9150566961834990714964) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 7453376395475658784780) (lf 3440961) (lf 3440961))) (node (node (lf 55528894341157) (lf 1106020) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766045380) (lf 119852807929908) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315693613) (lf 16443064362) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 1044925280483049504) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1269899) (lf 1138728) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 5771788328) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 954865381221695546) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 111060741341206) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 442379) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 1008900880973856812) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070879) (lf 9150539933640156676168) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 127556637229126) (lf 3211553) (lf 3211553))) (node (node (lf 8117414155484147122316) (lf 981901276328181844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042021443) (lf 109955995058228) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 1117012562409111638) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 8560172037099036901396) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952352403462) (lf 85765396955164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 136347495727156) (lf 59928820162629) (lf 59928820162629)) (node (lf 958563) (lf 765688910721662988) (lf 958563) (lf 958563)) (node (lf 3506557) (lf 7010555471708161441828) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 864776899422322716) (lf 7453277332776530870314) (lf 286739)) (node (lf 129204227498147) (lf 10469425180) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 109956934729782) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 105562176487476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 102261292744744) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711885013) (lf 12483067962) (lf 16711885013) (lf 16711885013)) (node (lf 2105537) (lf 96768029491236) (lf 2105537) (lf 2105537))) (node (node (lf 14564139157) (lf 900825487650652224) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244527) (lf 105564659515436) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 1053958868151468108) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 6493947545257412608012) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293661) (lf 9328951382) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 954868679756480564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249672) (lf 15033204832) (lf 15638249672) (lf 15638249672)) (node (lf 3440993) (lf 909811792090497050) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 1044943977549987910) (lf 1597603)) (node (lf 26941055082509) (lf 1116978477548617756) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751240) (lf 14227767350) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986798647) (lf 1044946172479602762) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 126452897726516) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 116554004594728) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066955) (lf 1035933474257207360) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 14496874534) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 981894675969933323) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 1053936877918847020) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 136347495727180) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522871) (lf 972868788372684812) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1117012563415990362) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 5771984948) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411962027) (lf 134705744666728) (lf 131407411962027) (lf 131407411962027)) (node (lf 3441003) (lf 7453277323980437848090) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 116553870016523) (lf 8781695128555888640080) (lf 188423)) (node (lf 130304007577741) (lf 954857684640038952) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 819254) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 107762072190996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 5771804683) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 819240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 126456722931776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 14899675230) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 123154631229516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 119858310889516) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1035944469373681748) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 972891878117212172) (lf 3211591) (lf 3211591))) (node (node (lf 11544076450) (lf 15436144742) (lf 11544076450) (lf 11544076450)) (node (lf 129206509461699) (lf 136347495612468) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 16443277380) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 114361557975072) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42334217805837) (lf 837764092583575563) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 426024) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1035930175722324026) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 90170288537626) (lf 1810621) (lf 1810621))) (node (node (lf 10537312403) (lf 864793387331960843) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 94563100704812) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818512) (lf 8634058121173113978952) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 127556905664586) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 116557293060180) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 119852807667764) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266164902) (lf 819286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 693636808134836246) (lf 3490133) (lf 3490133))) (node (node (lf 126455515504774) (lf 981870486713860124) (lf 126455515504774) (lf 126455515504774)) (node (lf 12248998395249496195084) (lf 16643981364) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974931) (lf 101165137092630) (lf 974931) (lf 974931)) (node (lf 102263641554955) (lf 8560145024297365651492) (lf 102263641554955) (lf 102263641554955))))) (node (node (node (node (lf 1138821) (lf 85770967285788) (lf 936849888971980842) (lf 1138821)) (node (lf 129205167022243) (lf 864776897073512476) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 1053952271081603126) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 1103509463866605616) (lf 2007157) (lf 2007157))) (node (node (lf 1433745) (lf 109960491499572) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 105558888153128) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885001) (lf 136351925076026) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 114360215797796) (lf 3162371) (lf 3162371))) (node (node (lf 14497022102) (lf 105562445103168) (lf 14497022102) (lf 14497022102)) (node (lf 11732417495893935505438) (lf 8043681230626878980140) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913024035) (lf 704588) (lf 6913024035) (lf 6913024035)) (node (lf 3178801) (lf 7453178237092054122508) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 1138774) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 12885426228) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 128657893703776) (lf 1925227) (lf 1925227)) (node (lf 3195235) (lf 7453223280784909303834) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 1044957171689521246) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 123155772080156) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322158224) (lf 126450683002934) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 9395503116) (lf 2023655) (lf 2023655))) (node (node (lf 3288604689) (lf 1138740) (lf 3288604689) (lf 3288604689)) (node (lf 102266595197074) (lf 1053958868151468072) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867162) (lf 954868680830386240) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326221) (lf 96768432144426) (lf 3326221) (lf 3326221))) (node (node (lf 8043492070650799079562) (lf 109957874253835) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 954857685714108460) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 16643981388) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 972874285930905612) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 1053965467167572064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 622644) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071986469458493610) (lf 9933119508) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3309935) (lf 999900282681540634) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 119856096297000) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1053936877918584872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 1117021358502264886) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 14496727060) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 119856096297014) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1117021358502264872) (lf 16644571321) (lf 16644571321)) (node (lf 52232909938767) (lf 109957874286664) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 108864805060676) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186381) (lf 622603) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624729795) (lf 123156845821996) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 126458065109076) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 7010456383720266088468) (lf 3342663) (lf 3342663))) (node (node (lf 11544076420) (lf 15704580202) (lf 11544076420) (lf 11544076420)) (node (lf 1053955576127045770) (lf 1053962166686400564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943847) (lf 13556998218) (lf 16040943847) (lf 16040943847)) (node (lf 3539321) (lf 118760543928352) (lf 3539321) (lf 3539321)))) (node (node (node (lf 86321394720901) (lf 94567328825388) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702695) (lf 116553870131240) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 8265096210403906191418) (lf 52232641470487) (lf 52232641470487)) (node (lf 17248805055) (lf 111061009776666) (lf 17248805055) (lf 17248805055))) (node (node (lf 14295474325) (lf 954865384644313146) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844155546) (lf 1053936877918666796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025212113) (lf 123158724870216) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 14899937374) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 1053958868151468043) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 128649974431796) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 15704342614) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 6493992586751244533782) (lf 3424599) (lf 3424599))) (node (node (lf 57727649128487) (lf 1116978477548240924) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 981886979388424246) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 909811795379175450) (lf 1007667) (lf 1007667)) (node (lf 85770966990876) (lf 8560226089090658467876) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 1204359) (lf 954848892238331932) (lf 909828291610361904) (lf 1204359)) (node (lf 8633913990596238000266) (lf 109961632350236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 6711509046) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958517) (lf 122058139721822) (lf 958517) (lf 958517))) (node (node (lf 1695883) (lf 116553870114827) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 109957874253864) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905947) (lf 900825485301841984) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 93469628776486) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 105562176782400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575611) (lf 8633977040986658373676) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 14630469708) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 765688905285763084) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 119855827943514) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 981894675969933364) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 58830516477995) (lf 15704342628) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 6494019610548032061466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 3489988619) (lf 972891881875308612) (lf 10000375941)) (node (lf 97318390292621) (lf 128653330300956) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 119853479051318) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 12349177868) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940557) (lf 105562176487478) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 704552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305051) (lf 1116998268757917760) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 111062486171696) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 13422911560) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1008900880974135340) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076771388835266596) (lf 981901273710936148) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 999900281742016524) (lf 3309887) (lf 3309887))) (node (node (lf 29140078370853) (lf 1117015861950873696) (lf 29140078370853) (lf 29140078370853)) (node (lf 972891882211819716) (lf 1035944469373550644) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315742821) (lf 1007648) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 972886381498515482) (lf 3391859) (lf 3391859)))) (node (node (node (lf 221195) (lf 128652189450280) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 102258474123304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308434414017740820) (lf 8043645209526441345082) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 93468555034646) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 126452897726518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 94563100688428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195679) (lf 954873077937373256) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 111063962566726) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 116554004594699) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 128654404042796) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 119853479051350) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 118757188173844) (lf 3457357) (lf 3457357))) (node (node (lf 56628540137507) (lf 16644104312) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 1053965465221333044) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 16443621486) (lf 16040911023) (lf 16040911023)) (node (lf 3391869) (lf 7453250307880231714852) (lf 3391869) (lf 3391869)))) (node (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 128649974431784) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672326) (lf 102261292974138) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16040845503) (lf 11811553312) (lf 16040845503) (lf 16040845503))) (node (node (lf 47832446984211) (lf 981886982408585274) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685107373) (lf 8633913990591875072044) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 13422592072) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614550798358) (lf 14228217940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 954873085387358340) (lf 954865381221548084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273269289) (lf 123159932829786) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 855785094336987158) (lf 3440987) (lf 3440987))) (node (node (lf 1333122667527872550) (lf 94568469331996) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449747535) (lf 900825483422728246) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 101166076616740) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 774704907143184412) (lf 891813892429758502) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 155659) (lf 85765531074571) (lf 8560226090190170095654) (lf 155659)) (node (lf 102816082665643) (lf 981870486713974812) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 12885426230) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1044926381270302758) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 9060139060) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 954865381221548072) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 8634058113476532584506) (lf 15101272277) (lf 15101272277)) (node (lf 135255903944894) (lf 15570108448) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12416376981) (lf 12482723851) (lf 12416376981) (lf 12416376981)) (node (lf 864795044787617948) (lf 8043645201829859950636) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564909264) (lf 136352864600136) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326251) (lf 6051225687487578062860) (lf 3326251) (lf 3326251))) (node (node (lf 14966579351) (lf 123154362794070) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 12482723892) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 9150639022727563657306) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342687) (lf 747682203089240090) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597579) (lf 981870486713761803) (lf 909834889216999492) (lf 1597579)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 1008922871206674486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 1103509465208782916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 119852807651339) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 128649974612008) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 981890277923455040) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 109960223178824) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 981879282807177260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1053968771877191842) (lf 1117015860944044108) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3359031) (lf 972867688861040652) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 13422362676) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407546245291) (lf 136355146301546) (lf 131407546245291) (lf 131407546245291)) (node (lf 3457383) (lf 7674611231267590848538) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 5100601355) (lf 1044953874094161990) (lf 13221798021)) (node (lf 130303739125901) (lf 837764092583575592) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586579) (lf 1117015860944044086) (lf 6107586579) (lf 6107586579)) (node (lf 136904835801273) (lf 9932374036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 116557292929078) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 15033172008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832803997) (lf 1035933474257403968) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 13289062470) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635348) (lf 9328836684) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 8265123224305089069100) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 8634085149367948017748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 972886380558991372) (lf 3506497) (lf 3506497))) (node (node (lf 55528894275589) (lf 819211) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 123151745466420) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 16443113520) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 118758396182560) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400971) (lf 136348502523944) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 119852807651368) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 102260353368122) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 114359276273686) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 1138742) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916399583387) (lf 1053936877918650412) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 1053952271081717832) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 114362765934666) (lf 3244321) (lf 3244321))) (node (node (lf 990895282651824268) (lf 1008922871206674443) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 46734412161093) (lf 5100716084) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 15033172054) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 7674737328758622568468) (lf 3391829) (lf 3391829))) (node (node (lf 95668720124038) (lf 85765531172892) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 15435874356) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 1103478675124649996) (lf 958547) (lf 958547)) (node (lf 3539325) (lf 972874287541518372) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 972874287944171562) (lf 548883)) (node (lf 129205167038635) (lf 1116978477548355612) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 981894675969933366) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 1103490772168654896) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 105557411659787) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 1053944574500093992) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930377) (lf 126456320278586) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 12349374500) (lf 17249018081) (lf 17249018081))) (node (node (lf 12349259924) (lf 954868683179196480) (lf 12349259924) (lf 12349259924)) (node (lf 35738356211759) (lf 900814488574951468) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 14227767372) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 828747003226963980) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293649) (lf 126452897726550) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 105558888153140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 1117015860944076896) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490145) (lf 118757590827034) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 1053928081825431563) (lf 936859785516154954) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 8634058096983858167836) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 1117009263874179126) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986667575) (lf 1044949471014486096) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 128652189450292) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 981901273039798312) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066907) (lf 12885524544) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 122056931524646) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 1008916277022687304) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028256) (lf 11543347244) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 15435874380) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 7453250294686092181516) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 123154362826848) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 119852807847988) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411765419) (lf 16442818572) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457387) (lf 855785094605422618) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 9060401192) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 94563771711528) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 15435874358) (lf 14698569923) (lf 14698569923)) (node (lf 9445854496202495295672) (lf 108861583835156) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013707411) (lf 9328836662) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 136347495727144) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034767) (lf 128655746220096) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 15570763880) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 128649974611975) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 9150566939844758159404) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1053958868151599188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 5682272796012252938260) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 15435874315) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 1008926169741606964) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503516619794991923246) (lf 16443293766) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 127555697704992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 80999653353768227677749252) (lf 94563100622859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 136347495333928) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1053944574500241466) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153055660864929980) (lf 91269800181786) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14295408787) (lf 900822189115768890) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 94563771793452) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818464) (lf 119860189937736) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162407) (lf 130855440597066) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 116554944118795) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 123151745204276) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 136347495727190) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 828747003898052630) (lf 3539285) (lf 3539285))) (node (node (lf 1035923583015338118) (lf 85768618180636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 102259682132022) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974899) (lf 118757323137046) (lf 974899) (lf 974899)) (node (lf 109960223064075) (lf 8560172045895129923620) (lf 109960223064075) (lf 109960223064075))))) (node (node (node (node (lf 1204357) (lf 85767007469579) (lf 999900283755282474) (lf 1204357)) (node (lf 6862972516324592599178) (lf 105563585773596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 13422362678) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 108864000188486) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 5100699659) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 105559827677224) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454554312) (lf 900825483691229248) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 14496858148) (lf 3187075) (lf 3187075))) (node (node (lf 14497022100) (lf 981890280943468608) (lf 14497022100) (lf 14497022100)) (node (lf 11732412989545260630046) (lf 8265042159511796252716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181459523) (lf 136347495612492) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 972862191302819852) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 136348502523990) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 109956263641140) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930565173323) (lf 9150639026026098540640) (lf 59930565173323) (lf 59930565173323)) (node (lf 3375461) (lf 6272640667264605274138) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 1116978478555529244) (lf 1071984267011932264) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 1053928081826021404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159329702032) (lf 128649974693942) (lf 123159329702032) (lf 123159329702032)) (node (lf 2039929) (lf 90169349013516) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 136348502523956) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 14227767336) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253801626) (lf 116561118134336) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162383) (lf 104465013653546) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 1035937874518523976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744825) (lf 8486457131592242069548) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280644) (lf 1053958868151484500) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 882806691430170636) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 1053965465221333003) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 136347495530548) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062978719843958954) (lf 16442900502) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3342703) (lf 7453340374375221149722) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 123154362794024) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 11543085096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 16643981366) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007725) (lf 122055723565076) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 123151745204235) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 16643981352) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 1035937872303718472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 114362363281476) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 1138764) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 1053936877919043628) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 128657088397396) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408201) (lf 972862191839690772) (lf 3408201) (lf 3408201))) (node (node (lf 1368103) (lf 15704342539) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 14630469684) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 16443375696) (lf 16040943823) (lf 16040943823)) (node (lf 3187075) (lf 6272640672762163413028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95117487743109) (lf 981879282806915083) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243183) (lf 5771804712) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 954865382295502906) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847519) (lf 11006148640) (lf 16577847519) (lf 16577847519))) (node (node (lf 14295408773) (lf 954865381221548043) (lf 14295408773) (lf 14295408773)) (node (lf 846779546229620890) (lf 11543167020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179345) (lf 9150593976835685220424) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408169) (lf 15571026024) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 1053958870366240852) (lf 4228112407) (lf 4228112407)) (node (lf 116561655931074) (lf 442420) (lf 116561655931074) (lf 116561655931074)) (node (lf 57731273498665) (lf 1117021358502264918) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 8560027923010472411158) (lf 3490135) (lf 3490135))) (node (node (lf 57727649128485) (lf 774704901304713244) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 102261292744758) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 96765278027808) (lf 811091) (lf 811091)) (node (lf 85764591550475) (lf 972870989140803622) (lf 85764591550475) (lf 85764591550475))))) (node (node (node (node (lf 1335431) (lf 85770967367708) (lf 999900284157935664) (lf 1335431)) (node (lf 8633913991695749628042) (lf 9150485866255372320796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 126450682921014) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 134705745166440) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 116557561364532) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 13422362664) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909840411) (lf 8486403099391829803072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 96768163708966) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 12886007872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 109962706092076) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 1117012562409111628) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 855760899175350284) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 119853479051275) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 1008916274136809524) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 1117021358502264932) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 828755800259641370) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 3624206347) (lf 1044953873959944260) (lf 11074117765)) (node (lf 130304007577771) (lf 9150638988642703196188) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933443) (lf 14630469686) (lf 5704933443) (lf 5704933443)) (node (lf 206716307144808) (lf 108861046964236) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14027202705) (lf 105557411676171) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 1008926169741606952) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853205) (lf 981890278594658368) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 14496956464) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1117002667811340360) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231151792) (lf 94564711579692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304034852) (lf 8486484175180238897236) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 1044936278015803404) (lf 3350935) (lf 3350935))) (node (node (lf 55528357437477) (lf 126452897726564) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747652) (lf 1053958868151468084) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742797) (lf 16443015204) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 972888580521803802) (lf 3424627) (lf 3424627)))) (node (node (node (lf 352267) (lf 327687) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 105557411659816) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685190164) (lf 864793389747929146) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105565) (lf 12349259798) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 128651921014838) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 954857684640104492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321423) (lf 954873078876897352) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 114362497499206) (lf 3522845) (lf 3522845))) (node (node (lf 990878240020267148) (lf 116557561380948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 9150638997438796218412) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1035947767908483158) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 8560027921910960783380) (lf 3490125) (lf 3490125))) (node (node (lf 56628540203047) (lf 16643981323) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 15033172020) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 76973665943564) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3416479) (lf 972870989006585892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 702640716170477700) (lf 1008900883859898412) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 442408) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 12482953274) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999085790) (lf 1507360) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 47832447049751) (lf 981886979388424203) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 7379562415175108132908) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191888) (lf 1117002666804543560) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 102260353220660) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500738633) (lf 1053962166686482522) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 882806692101259286) (lf 3473755) (lf 3473755))) (node (node (lf 1400875) (lf 954848888547082268) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 105558217064502) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 909817292937314340) (lf 2023669) (lf 2023669)) (node (lf 85770967089180) (lf 1044936279760633894) (lf 85770967089180) (lf 85770967089180)))))) (node (node (node (node (node (lf 286731) (lf 85771235541020) (lf 8781587019075087368230) (lf 286731)) (node (lf 129204361732267) (lf 85768618295324) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 1116998268757737526) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 101166479269930) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 3624304651) (lf 385041) (lf 385041)) (node (lf 35737416622121) (lf 102260353220648) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762026697) (lf 123157785346106) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105593) (lf 91270471270436) (lf 2105593) (lf 2105593))) (node (node (lf 14563860629) (lf 12483387450) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 981901273039798348) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375405) (lf 6125012663782550487052) (lf 3375405) (lf 3375405))) (node (node (lf 14966841503) (lf 123154631229526) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 900825483422728244) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080093896) (lf 136354072559706) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375457) (lf 765696601867157530) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 1008892084880637963) (lf 936856486981271620) (lf 1335443)) (node (lf 59926403964965) (lf 85768618557468) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 116554944118838) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 118760544362566) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 119856096297012) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 622632) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350219) (lf 1008911876090331200) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 109960491614280) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1008900880974053420) (lf 1581121) (lf 1581121)) (node (lf 57731139264581) (lf 128649974808652) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408183) (lf 8560027917512914272268) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 14630469643) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 1117002666804314164) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900137643) (lf 134701181263908) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359083) (lf 8191120065332397817882) (lf 3359083) (lf 3359083)))) (node (node (node (lf 882795696851353733) (lf 9328754728) (lf 972891882277961802) (lf 882795696851353733)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 126450683117622) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812360920) (lf 91269397528596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570256915) (lf 116553870131211) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 1117015860944044072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008927827197329564) (lf 1053947873035321408) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227927) (lf 13557497930) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635340) (lf 119852807847947) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6644359235) (lf 981879283478380588) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 123159530176596) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 8191264172823892541452) (lf 3522881) (lf 3522881))) (node (node (lf 88255274378863047984037892) (lf 1138788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 6711590964) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 2007224) (lf 15906726061) (lf 15906726061)) (node (lf 3375481) (lf 909823886718533664) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1663115) (lf 94561490010123) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 123151745187880) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 981886979388571706) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 14496743446) (lf 1941725) (lf 1941725))) (node (node (lf 10182836931262867980292) (lf 136348502523958) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911276715) (lf 11543150636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 13422477384) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 14497169482) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 1008922874092453972) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 116553870131252) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 1117015860944044118) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 8191246162823429537812) (lf 3424597) (lf 3424597))) (node (node (lf 1035923583015338118) (lf 864776894657396764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 15704342580) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007735) (lf 909804098797781004) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 936849888569327652) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213133323) (lf 855785095679164458) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 837755299309240348) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 1008916274136809526) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1103496269726875696) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 109960223064116) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 12482723880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272265) (lf 128655343566906) (lf 15101272265) (lf 15101272265)) (node (lf 17249018049) (lf 104464611000356) (lf 17249018049) (lf 17249018049))) (node (node (lf 14496743572) (lf 954868679756480523) (lf 14496743572) (lf 14496743572)) (node (lf 35738356211743) (lf 7822320301741961707564) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 1117009263874179148) (lf 7181492323) (lf 7181492323)) (node (lf 3506477) (lf 7010456379322219577356) (lf 3506477) (lf 3506477))) (node (node (lf 10625612834976808796176) (lf 126453166162006) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 113812943986883) (lf 981890277923356724) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355080093896) (lf 126458870415456) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 6272631660065350516762) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 10470088732) (lf 1044949475108126800) (lf 1409392645)) (node (lf 59926672416781) (lf 9150566931048665137180) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912791167120) (lf 119852807929910) (lf 114912791167120) (lf 114912791167120)) (node (lf 2040055) (lf 122060287205470) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 1105972) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1008922871206674472) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 954868679890862144) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 127554489745446) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 109957874253831) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 1116987273641558060) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430971973) (lf 15704342604) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 972870987395973132) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 123152013983755) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013063) (lf 6711509044) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071986469458690250) (lf 9933070356) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3211631) (lf 909828290133966874) (lf 3211631) (lf 3211631)))) (node (node (node (lf 581639) (lf 5771689995) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 981879282806915112) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1117019159478976566) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 111060607123476) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 119855827861558) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 15435874344) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690001999) (lf 136352327729216) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 111063425695806) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 128649974611979) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 1008900881242652716) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 14227898452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 6125012668180596998164) (lf 3260743) (lf 3260743))) (node (node (lf 11074289796) (lf 15436177510) (lf 11074289796) (lf 11074289796)) (node (lf 129207314768067) (lf 119853479051316) (lf 129207314768067) (lf 129207314768067)) (node (lf 1648378493358686254) (lf 13556949066) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3473785) (lf 909831583300042784) (lf 3473785) (lf 3473785)))) (node (node (node (lf 81000833945388945089052676) (lf 954857688062918700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 102258474139688) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 12482871354) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248936159) (lf 12349292570) (lf 17248936159) (lf 17248936159))) (node (node (lf 117108525670547) (lf 900822184887795723) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221098) (lf 1008900880973873196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401457250336) (lf 1008916274405441608) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 14497218640) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 116557561495636) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 6711328820) (lf 55531042021381) (lf 55531042021381)) (node (lf 1908841) (lf 15435874390) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 118757322391574) (lf 3359063) (lf 3359063))) (node (node (lf 26940786663461) (lf 1053928081825529884) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124496039062568972) (lf 954865381221548086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007715) (lf 1044917585177280534) (lf 1007715) (lf 1007715)) (node (lf 123154362793995) (lf 8560199067492894195748) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1335429) (lf 85771235721244) (lf 1044936280029069354) (lf 1335429)) (node (lf 8633859947400709554314) (lf 900805693153017884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 116553870311478) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 16443441336) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 9328754740) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 12885426216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 7822320312737077985344) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 122056797306916) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 981890277923356683) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 900814490185564204) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181459491) (lf 119853479051340) (lf 7181459491) (lf 7181459491)) (node (lf 3309873) (lf 8559982881516640485388) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 1008926169741606923) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 954873077803057204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930565173291) (lf 136354475212896) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391845) (lf 828753601236353050) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 999917877283504190) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 10469802012) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 704566) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 91268860657676) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436219409) (lf 102263641554998) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1117009263874179112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 105559827857472) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211535) (lf 111062083518506) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 13422878792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171377) (lf 8634031084182186917932) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280612) (lf 14227783764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211583) (lf 909828289194442764) (lf 3211583) (lf 3211583))) (node (node (lf 29140078338083) (lf 15033491552) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107668906181) (lf 981901273039798324) (lf 128107668906181) (lf 128107668906181)) (node (lf 1071985919098699946) (lf 10067337238) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3482023) (lf 8560172040397571784730) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 9060515880) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1116987273641295912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531287650685304900) (lf 864793388137316410) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 208915397509228) (lf 84672461881366) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12013756563) (lf 9060515894) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 94561624293420) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 13422395464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 14497120324) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 136348502523980) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 11543543852) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 9150639019429028773972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457353) (lf 765693303332274196) (lf 3457353) (lf 3457353))) (node (node (lf 30239724216359) (lf 15704612970) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 1117012562409111604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 2007256) (lf 16040943791) (lf 16040943791)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293082253) (lf 981879286095626284) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 6711328808) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 8634031091878768312378) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577847487) (lf 11140382752) (lf 16577847487) (lf 16577847487))) (node (node (lf 117108525670533) (lf 102263641784378) (lf 117108525670533) (lf 117108525670533)) (node (lf 855786745484361882) (lf 1116987273641377836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490641) (lf 1035937872303915080) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457321) (lf 127558247841886) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 136347495350324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755017) (lf 16643981398) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 828753600967917590) (lf 3359067) (lf 3359067))) (node (node (lf 10920940892388331929636) (lf 774704904525938716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 12482723894) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 14496522272) (lf 811059) (lf 811059)) (node (lf 85771235426332) (lf 7453277330577507614758) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1597575) (lf 85767678558219) (lf 972891880533131312) (lf 1597575)) (node (lf 1417261) (lf 1053928081825824796) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 128649974612022) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007253) (lf 127555697860712) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 9060401204) (lf 1433735) (lf 1433735)) (node (lf 105564995944592) (lf 116553870311464) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 109964048269376) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 12349390886) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 12885426187) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575583) (lf 9150485875051465343020) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 123152013983820) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 118756651302924) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 1035947770123173978) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 109957874253876) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 16643981412) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 7010528444612839030810) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 102263641554984) (lf 972891882009526342) (lf 13221601413)) (node (lf 103915460059301) (lf 136349911810076) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 1117012562409111606) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456473) (lf 111060070252556) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114361021636748) (lf 109955995058183) (lf 114361021636748) (lf 114361021636748)) (node (lf 1387172460461588500) (lf 1053962166686400552) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853149) (lf 8634058116775067467840) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 122057602613296) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 116553870311435) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096901296) (lf 1053936877918928940) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 8634058127770183745620) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 7674728317161321299980) (lf 3375425) (lf 3375425))) (node (node (lf 55528894308389) (lf 128649974808587) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044953874296258756) (lf 14227767348) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742765) (lf 16443031590) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 8560199061995336056858) (lf 3473779) (lf 3473779)))) (node (node (node (lf 614411) (lf 1105960) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 5100699688) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 105565599039546) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105533) (lf 107762206408726) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465171) (lf 128652189450294) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104749883086422042) (lf 94563771777068) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321375) (lf 8634031099575349706824) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 14497136710) (lf 3490079) (lf 3490079))) (node (node (lf 990895282651873428) (lf 981901276059746388) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 42336097181763) (lf 136350985551916) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805324288199) (lf 1053962166686400598) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7453277320681902964756) (lf 3178833) (lf 3178833))) (node (node (lf 88858040197222780681601030) (lf 16644137080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 128649974808628) (lf 59928551710789) (lf 59928551710789)) (node (lf 974965) (lf 76974068596748) (lf 974965) (lf 974965)) (node (lf 3441021) (lf 8191120070829955956772) (lf 3441021) (lf 3441021)))) (node (node (node (lf 774698310208405636) (lf 1053936880133685292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 136347495350312) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419007622332438) (lf 8265123232001670463546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999085758) (lf 13288128544) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10256632915856606773254) (lf 102261292744715) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 864785691555921964) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 126457259802696) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244331) (lf 972858892767887372) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 119855827861590) (lf 12819095707) (lf 12819095707)) (node (lf 116561655931012) (lf 981886979388424244) (lf 116561655931012) (lf 116561655931012)) (node (lf 66527500738601) (lf 14630551642) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 891813891356016662) (lf 3490139) (lf 3490139))) (node (node (lf 58827831877675) (lf 85768618278940) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 105558888153142) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 1044925281758674980) (lf 2007267) (lf 2007267)) (node (lf 85765396856843) (lf 7674737338654227218470) (lf 85765396856843) (lf 85765396856843)))))) (node (node (node (node (node (lf 548875) (lf 837755296490422283) (lf 999917875672891430) (lf 548875)) (node (lf 102815948431523) (lf 1053928081825644572) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 109956263641142) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 1044928580293558314) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 102263641554996) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 981886979388424232) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368585) (lf 1053944574500438074) (lf 14564368585) (lf 14564368585)) (node (lf 2105569) (lf 93469494558756) (lf 2105569) (lf 2105569))) (node (node (lf 14564139159) (lf 1116994971229945914) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 864785693166534700) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 116554944118860) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 6272586616372495335436) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293663) (lf 9060515926) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687948871) (lf 105558217064500) (lf 56630687948871) (lf 56630687948871)) (node (lf 16644907238) (lf 1053965465221365856) (lf 16644907238) (lf 16644907238)) (node (lf 3408225) (lf 855768595756744730) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 85770967482396) (lf 999906881764573252) (lf 1597587)) (node (lf 59926403964941) (lf 10469687324) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085524113) (lf 1053958868151468086) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 1044943973456347206) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 6711312395) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 136347495530536) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 105559827775552) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 114360350015526) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 981894678989979720) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 94564711497772) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520133) (lf 819276) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506487) (lf 7453232280287582666764) (lf 3506487) (lf 3506487))) (node (node (lf 11476983971) (lf 14630871130) (lf 11476983971) (lf 11476983971)) (node (lf 12101532530700077023300) (lf 116553870311476) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407411962059) (lf 16443179131) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391851) (lf 8781415875692177211418) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 116557292929064) (lf 1044953874765250640) (lf 1105927)) (node (lf 130304007577765) (lf 94563100622888) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 128649974808630) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 104463537258516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 9060401206) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 128649974808616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 12885721152) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 13960151120) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 119856096297036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644392003) (lf 8634058105779951190060) (lf 6644392003) (lf 6644392003)) (node (lf 56631493189671) (lf 9150593983432754987092) (lf 56631493189671) (lf 56631493189671)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 136348502524004) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 704564) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906717868) (lf 16443228222) (lf 15906717868) (lf 15906717868)) (node (lf 3408249) (lf 108863999754272) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 94561624227851) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 6711312424) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 102261292892218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941693) (lf 10335027226) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 864793392096739386) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 1116987273641361452) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 981894676641169480) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293473) (lf 122059347443786) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 116554944118791) (lf 2214846487) (lf 2214846487)) (node (lf 42336097181701) (lf 5771804724) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076843046387410583718) (lf 128649974808662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 972891878654083092) (lf 3473749) (lf 3473749))) (node (node (lf 126455045701766) (lf 954848888546983964) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124497688531386436) (lf 1117021358502264884) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 1044912087619141644) (lf 974947) (lf 974947)) (node (lf 85770966892555) (lf 1044936279626416164) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 1106053) (lf 900805696709787676) (lf 909828291207708714) (lf 1106053)) (node (lf 129205167055019) (lf 102265050841116) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 109957874253878) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 118759067967536) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302673) (lf 109955995041803) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 954868679756480552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711950553) (lf 9150639005135377612858) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 111061680865316) (lf 17248821441) (lf 17248821441))) (node (node (lf 118759605059732) (lf 105562176667712) (lf 118759605059732) (lf 118759605059732)) (node (lf 34638576148527) (lf 900814489246040108) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 128649974693964) (lf 6913024067) (lf 6913024067)) (node (lf 3522861) (lf 7305604284502109274124) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164884652048) (lf 1106006) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007083520195) (lf 105559827677236) (lf 127007083520195) (lf 127007083520195)) (node (lf 16644907208) (lf 9150621011627589025888) (lf 16644907208) (lf 16644907208)) (node (lf 3539297) (lf 6493992588950267789338) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 1071971072872398928) (lf 2483134469)) (node (lf 59926403915789) (lf 1008892085149630492) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751184) (lf 6711590966) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130791) (lf 1071984262918291560) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 425995) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 116554944118824) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 8043735284817523802176) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293453) (lf 130853024677926) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 109960223293512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421881) (lf 8043735273822407524396) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 1117021358502264908) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7453277316283856453644) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1035951068658057312) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 126450682921012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458690218) (lf 16442884116) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3285391) (lf 936849887898239002) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 119855827861544) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 1008900880973791272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981901281160872082) (lf 15704342582) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 114359142055956) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 119852807667723) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 15704342568) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 981894675969966152) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 122058542137406) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230805) (lf 1105996) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8634085127377715462188) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 1117009263874310228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 6272586620770541846548) (lf 3293511) (lf 3293511))) (node (node (lf 94569074278532) (lf 1117019160485757030) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 1035947767908483124) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 16443326538) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 1044942872669356064) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 105557411676200) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 8043735281518988918842) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248936127) (lf 108861986488346) (lf 17248936127) (lf 17248936127))) (node (node (lf 10537312389) (lf 102259682131979) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221082) (lf 94564711317548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556703776) (lf 8486511190180933402696) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 127557308317776) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1035944471588290644) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 126450682740788) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1117019159478976598) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 6272631657866327261206) (lf 3408215) (lf 3408215))) (node (node (lf 57727112241189) (lf 10469310492) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531337228) (lf 102260353220662) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007699) (lf 765696606900404250) (lf 1007699) (lf 1007699)) (node (lf 136348502523915) (lf 972891879727824932) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1597573) (lf 954848888546885643) (lf 972891880130478122) (lf 1597573)) (node (lf 8633913991695816810634) (lf 8486403079600620503068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 5771984950) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 14497022075) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 116557292929076) (lf 1433739) (lf 1433739)) (node (lf 105564995961004) (lf 1116998268757737512) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905995) (lf 8043681241621995257920) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 127554355527716) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1008911878976176192) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405471) (lf 8486403088396713525292) (lf 106115691405471) (lf 106115691405471)) (node (lf 106993846205060452603936802) (lf 1053962166686400588) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375413) (lf 8781343810401557757964) (lf 3375413) (lf 3375413))) (node (node (lf 6644080675) (lf 119853479051271) (lf 6644080675) (lf 6644080675)) (node (lf 1035937878814244998) (lf 109956934729780) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 15435874404) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7453232287984164061210) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 9060122664) (lf 972886384317087812) (lf 4630814725)) (node (lf 97318390292645) (lf 126454307012636) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 136347495612470) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 93467883945996) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 102258474139659) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 6711590952) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999919527894007962) (lf 12885606464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 14496907306) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 13422362635) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545776) (lf 116559775957036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678058756990325784612) (lf 1117009263874195540) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 936849886958714892) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275619) (lf 15033171979) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107668971721) (lf 116554944118836) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 2007072) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 7453376403172240179226) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106507) (lf 6711214091) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 3624304680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531287650685304852) (lf 7822284280641524072506) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105589) (lf 10066591766) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 9328951350) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 864785690750517292) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 1117002666804346952) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 127556503011396) (lf 3440925) (lf 3440925))) (node (node (lf 121506572181645) (lf 116557292945492) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1116987273641754668) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 136353669906516) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 855765297221861396) (lf 3391821) (lf 3391821))) (node (node (lf 56628540153895) (lf 1117021359509012586) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 123152013983796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 16443572328) (lf 16040911055) (lf 16040911055)) (node (lf 3375485) (lf 7010528450110397169700) (lf 3375485) (lf 3375485)))) (node (node (node (lf 95118293049477) (lf 1008900880973791239) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 126450682740776) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 116560715481146) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577716415) (lf 11408850976) (lf 16577716415) (lf 16577716415))) (node (node (lf 954848892909928580) (lf 102260353220619) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 837764093791649836) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961617) (lf 1053952271081832520) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522857) (lf 130856782774366) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 14227767307) (lf 6375858207) (lf 6375858207)) (node (lf 109964384813188) (lf 102259682132020) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500754985) (lf 8634085152666482901082) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 8560036930209727168534) (lf 3391835) (lf 3391835))) (node (node (lf 1333122667058085924) (lf 8633850931400998748188) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6376005711) (lf 1116994970222805046) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1103478676735262756) (lf 679987) (lf 679987)) (node (lf 774704906874748956) (lf 972874287675736102) (lf 774704906874748956) (lf 774704906874748956))))) (node (node (node (node (lf 1204363) (lf 85771235803164) (lf 891817192172601406) (lf 1204363)) (node (lf 26941055131685) (lf 10469605404) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 622646) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 118760007491646) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 5771788299) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 5771984936) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 954868679756578880) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 104464745218086) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 1116998269764829248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 954857684640301100) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 1053965465221333068) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 6272631652368769122316) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 1053962166686400523) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1035937872303685684) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 128658296356966) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 7305676349792728727578) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 105557411561483) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 95119232770189) (lf 94561490010152) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 1053965465221333046) (lf 5839151171) (lf 5839151171)) (node (lf 136905775456441) (lf 14496661516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675923) (lf 109960223064118) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 14630469672) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305045) (lf 1008911876358930496) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 127555160834096) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 116557561364556) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 11543429164) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 119860995244116) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 972885281047347212) (lf 3408193) (lf 3408193))) (node (node (lf 29140078338053) (lf 819207) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044953874766045382) (lf 1117009263874179124) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315693645) (lf 11141079078) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 765702099425329184) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155211) (lf 327691) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 116553870114856) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785941) (lf 109963645616186) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007277) (lf 108861718052886) (lf 2007277) (lf 2007277))) (node (node (lf 46732801122323) (lf 1105974) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559963) (lf 981879282806980652) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 116561655005256) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 122059079008326) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651873420) (lf 981901273039798283) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55530505150531) (lf 102258474139700) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 14630469718) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 936849887495585812) (lf 3342673) (lf 3342673))) (node (node (lf 88859811084653856798556166) (lf 774704900767809564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 819252) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007733) (lf 738667312957390860) (lf 1007733) (lf 1007733)) (node (lf 3473789) (lf 828759099465662500) (lf 3473789) (lf 3473789)))) (node (node (node (lf 774704907479523466) (lf 11543085067) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452263) (lf 864793387331960872) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493385) (lf 981886980059775034) (lf 123709622493385) (lf 123709622493385)) (node (lf 140753998954686) (lf 13556596768) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10256777031044682629126) (lf 1035930177937129530) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 7822284272944942678060) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 128656283091016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260715) (lf 5682272791614206427148) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 119852807929867) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 102261292744756) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 126458467762266) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539291) (lf 1044936278686892054) (lf 3539291) (lf 3539291))) (node (node (lf 90068884478223274941366282) (lf 10469408796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1008911876090232886) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 882796794684669990) (lf 2007251) (lf 2007251)) (node (lf 85771235524636) (lf 972886382303821862) (lf 85771235524636) (lf 85771235524636)))))))
set_option maxRecDepth 524288 in
private def p28651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf520f3c05103cd079602881e483d301440f4421b80c6086a109c063042508560318214842f018c10b4ff580c6417a10cc0630431191630d864488cf18742334fc580c6418a1cac05307290406027810080f3017c03c407f80be01fa236c61d08d911a630e846888cb1874232446b8c3a11aa323c61b0c8d192630d86489ebb018482a413180c204c2097c061025d04d60308134872f014c1cb439980a60e6239ac35120f907ae02881ea8e031a1c33546e38502441a268c4d11d991b46371818c89a3134439a8fa91fea402402c816f05aa09a40cc82010e021e0436890191f8a44dc0818f5ca26f0164060813b02311cd639a8eb4a23f147c01551198e3a1c2e3da870a8e6b13447528e710e6a393486ec1031d891cd612f819901821bec0adc13b1cfd05660ad866902b11abe02d82d504021c043c086af0df6000403546fb80b605bc16a911902311b2e02d86e50dc21ebc3ea86ff0d9644da362c16f00960b0488f46b580be087403e40898dfa1bec3e187d50d8a1ad404480fe89a33b3426890dd1d4913467388ecd09a23a921cdc05307351346134816f00b23ad416a819904021bec3ea8735062502262688088a2331b3c100511185f20bc2367d1190d9d43761608e608e731e0439c46c98fa61b220f0d0dd03c11bbe00691110ddd03f605f80fca29b095c8a5c0b705354526013837aa28f067c13f90eca0c3018c830512b809644aa8a2c48d0a09450e05d8409014d450613a829a8d831ebc36046b38172058a349c0890d261aca89fc091085944f6031826f014d44ee02183768e2b022438a80fe87af01941eb51398126029414c51378402002408c51358c564192899c5490b9944c6049829aa1ff43fc03546bb8d760222897c08f01420a62896c6b301111ee63ed87b90bf11cde3d78736a257030c0b6805b05aa0b0408c911f21cb43cc3664695801a02248728694a2531e0438050e980c643a2893c1a104a91d4639d8750a1ff43fc0445125807608fc0d081c6a2471ad404450e78112439c08c5121816e0a5288fc0c301f9447621e84c9093d436602890d8a22f028488b511b850e0cb2396c7db0e5944663d786fea22f023c14d51158e021e0435751138f921d02888c7810d35078e13881e28c6f18dc887c6550f8e1f6c3ec510d8e3a1bd63da86f48d471a8c3b450d984e24362219c43309d51dde3ed8776a21743cc37e47c98f961f2235cc6b901111d8e3ed87628e57186415182b88d4f0ca4353872aa2130a8c15b51078816029a882c1ff0112439437d46f98fa61be2881c13b03190a3e192828ea1f31f9439543d380ca0f4a389c619056e433431b428b8df61c4c14546ab8faa1aaa832c5f90caa41943db50e18bf243843c946ed80b6012c0cc90f903fe1bb4880c7d50df543fe35987d30d5143f6056822905151ade35b8088a1f702241c586b70e971f0c3a550f98332077a87bc6ab0e271f5438950f580ca101405350f38f861b1238ac6c50f861ada146c0890d720a3434ec69d0e291b0e3e986c2a1e306f457250ef84fa43b602881e2a1d71ebc367407b80be01ea874c1a10435439e36590e58faa1ad2871c6df031d04ce0308132a1c31f943db41d180c6074283dc06520f5437e34e86ee8f4f1f6c3d350dd8dde022434e86b883a309e410b41c9839200540e8413780c2033c09b50db80a209f486cc19f03c5435e0298349072d435600b8029038d1f5e3eb8654a1a7018409b4729882613ea352c6a50e5142ee85d872a835706a40d5860ea1a3186c24285830c890ad606d81b305691a8e35187cea19f036c08650ada15a1caa866c7c70e331f6c38c46a18f921a843a083288ebb0a0c19446938d261d7421150cb8c4e0e0c23c50c98f161a8c3a1832a8e7b41fc01546a78d4e1cf20e5c03b0395431e19582c7218b1cf4391c7e50e45430e27490c18ec61f6c3c350bf83120caa85ec0f102b91c6e38d832b0d421d0285dc7e50e2d42e615c90818caa420438d46398c2618e285bc2a103ae0b123ddc7bb0bf11d963e587648eeb1dd43f286d2a16b18b433e50b3807e072a858c77d0f1a1cc2857c7e50ee942b63f287c4a15711e43b0876d8fca1db2854c2ef05e20ab410a50a78f961c6a291c025004e148a852c1af04f60852851c2ff0cd5428613c8212a13f18d484ec4e908671f243e58788885310a40498432a1371a1432350998c2e10dc22a50978026009c1ba509583460684179509386320bba838c35120e11c4677683a31db91bae14586eb0fa61c42848c2f905e5423e209818309c54236344908b85fa19aa1c9c053072542263a686c78f5e1b1a2aec5550aba183a843c1830201421604c809f0055420e32a879721031f2c3ee507f83460694307507d80a610341c9507b881e0f5a83cc0530c8a18bc1cd5077819a113a325c68d0c9541d630d862d0c9141ce31686310b0941c6032840d079d13d627a84f10cd541be032834b080a0f3a836c65506521f643ed873ea0d7193c1e285bb20d31274833c6550eea41963f287d6a0c7168c830c27b042d417e0d38212a0bb184c31b853520b71f1c3cac7db0f29416632a870b0f6a1f7a82bc64f078a128a212c425084e029a82ac0d70261414e30986250c71414622384490055413e32882a7060e0b620f5c1a704ee07aa826c64f099210f424e504b83ae07d231ac6130c69) (ReplayFast.packedGroup 6 0x1ed4726420183323b3473082d50d8a442c100415b82b6393237cc4390939063e05b818e8003000475a46cf81760a6a365c08f06451abe0278181014d063e12290d0823b010c1bd40c5a18a0ca2004c03900f90006752818d000239c41318199018a023c05b8e3d1cfe04f40b2811d1cc23b1408180091c9a0b4c06086ce823b059413982630332030c36782d306460cc476240c59dd23b12004c18104e60cc419140019d4a098c0cc805b0096063406280b7017639c47668e7f1c7a1be477182d5027a1b2c36782010012063c00091010d52448c20e806c818b39c475282630332016c0258ee70df23f346e68dd11d9a39fc16a86fb0d5e1b2c10080c5044e063c37f910121d6448c3eb907902393f3609e8e7e852b09d414a4eeb84ea0a62773cea504c6066402d804b031a3f3437c8ecd1c7a39fc16a912b00be1b2c1008e61031e1bfc880804f09ca43ac891811d07e212542658ee70306423c0538ed904ea100c7754fcd9d4a098c0cc8ecd1cfe0b5409d82011c9a1bf487986c521ba398237cc16f02ca3f32364c1850645002616a82650d921be483a8009040141d616a816f02313ba6198827305350c5e18b80a68dd309cc0c29142838b06540ff86e903893b9628c85b2818f031c08046e38302013c37146e1831e01b435586e09d731f741bc4e8f88260e6a372c413073106360c68ec489a3104c1c9418d9d7206342688ea51cfe1b947384dcf85460b62372c6e51d691e16857878509d11b963728dcf1c7a398401681031c991b960cc825d0096030c02c80b11c7a088409e86e503fd373e0cc825d1c7a1b9e058813d04421f820c6c18d1d711ad6203839286670adc38c873f06510a3e2ac839a849b190c2c7418d9d6a134402d825b1d4a012c0cc818d01720a3c0f681f11d1e3ba401d8e7f01621b9c7728333049a07fa199c03b01721ad2126ce7102063984061803b1b9e0ccc125807902721b92125c24d049619aa772c0b902ae01ea373c25b1ce2393409d80c101623a3c01d80b900b644da36fd0f90fad063675281990096134477280a9051e07b47478e711dc639fc0b2803b04b6016c8a981ff043a41d412d805b22a607fc143818d0dbe1b9c3a3510386920e4a852c02906ed3b9675281990096096c02d805f09a20a3c7388ee31cfe059405a90a50e8e1ae477286df225204240ff8e4d050e440a147c28f1ce11bae37581dea1c71d1c871428f9cfe3a94268828f02123b92852c3f107ee0fd41fc8ee71db23bac0c2805321491f4e2fe85b2851f05940cc825b0fa6393409d80c122a20a3a3e9c0b10332012c12d805b1c9a04ec06087d31d1e00ec89bd1370dcb059437f910121d61b94891811b031e0fc424a84cb09ca3b9c8abc18509c5454e88091230dcf0fdc1fc9156851f023c04880b102ca0c8c192818d011e024412d86e70dbe1a741479152a23b447419146c18d821a628abcee70cf23baa8aac3490735454e0cc86f904020b4c191515185a61b3e08c86cf0401453e83f81cea26f1ad40ff512d8d3e1c5a88ec2810cf50d061a0838aa22b101c1cd5109814a0c8a129c5c504a1093e1298667049d1f4e0cc825b043e1f4a868c03b00f9429614080a6a10f096c3e947db817201ea199c3330fb541e685784cb093941d609c80808fcb02e403e47e38b8a09523f0c06b222a07fa3efc6550e8a0caa3eec34f069a183a3edc64105a11f6634290748fab0b1439187168fa70a2c0ff46e98dd21bf23e5c7c10f1613a23e1c3e70f7f1d6c3e047bb8c8616323dac0c10df502260ba80888d5f099435746fb84ca1bea3d9c61b20f103f60b380fc8ddb098c37647b1809e421a2cfc64d0b3d1676326859c8b3719342cd44a18c9e128224ec64f093914de30a85368a73185429c411980b204620eec04b03b901be02b806e83ff016c0ff411b80b2046a08fc059023d0e2e026838a80d7015c0354389809a0e2208ec0590239077e02581de81ff012407f406d80ae01b215dc61905750ae630c82b8857b186415e445b8c2e116a22cc61708b1115e30b8456856f186415b420180b6080216cc65105b1128e32784a2893f193c24f42dd8ca20b7216dc65105b518ee309863a88ab185c22a453b8c2a14ea299c6150a6514d630a85348f5f1f2c3dd47718f961dc23cbc7cb0f2d1e363ed87be8eaf1f6c3ab47078fb61c1a36ac7db0da91a5e3e186968dd31f0c37446bf8f861afa3a3c7d322591a463e986908e8b1d1c3a247338e8e1cca390c7470e411c3e3a3870e8def1d1c37b46db8e8e1b6a0bcc78d02f11e2e3c6878a8efb1e343be47738f1a1dca3b4c78d0ed11d6e3c6875a8db31e3436c47ab8f6a1eaa3d1c7b50f451d663da87588eab1ed43aa47998f6a1e6234fc7e50d3d1e963f287a48f3f1f943cf473b8e761eca3c1c73b0f051d7e39d875e8f031e043d846e58f5e1b9228bc7d50a2d19563f186548f831f8432a47bf8fb219523dec7df0ca91ede3ee86548bf31f042fc47918f7e17e236ec7bd0bf11a7e3db85f88a2f1e4428b41798dba05e2006c69f00191a6e34d800c8d331a6400646978d2e0032348c6910019428626190bca137059489b41e380a2078a83ec6192211418e327911ca0bf18bc868505580c6429280cc0632141402630d909a8c97186c32543cf80ca0f3a040c05f010101f602f807c87a301941e843d580ca)) (q (ReplayFast.packedGroup 6 0x237412b42d580be01840ac88311df23bec16a86de91bb218431285b70b8a275446e8947837a22c246ec50b10c215f482e48ab80be018c8f7824e913714d4428c7990e39211615082b8838f071c482480585fe478a3fac0db02c10cd63c086b8865f11fc27141c7859e277400f805f00c6018444d832f038e1fd477c91e723fa2144422811700d23c1a0e3c021043a00440e3833500c63a1a19ac097004243b403183351d32017c03188ab1cb238dc1988eb31cee0b0409e8804866b087404b808b00be018c03083351e0d2166430857d13890cbe04b821d01160a6419747ff9dfe3c141608f0c8dbf017c03086df1df50cbe19782cf13ba008410e80110ffe196c334889b067607f4332821d00ca018c0308f4b10b216c42d986790c1212dc4a348ab83da3ac2452d08120f90cbe00f82cf13ba226c19788a5115620c477c811723ce47f44d348ab843a025c0458f4b11560a6474648ab83fa216642c88dd037222aa746ce8d128f477440a8117128d3a36032806300c212d425986090b6a1a2433c833a91bb23743128639115623463e3871920f9229610e8011004222947eb87ff8ffe071c78148a5812e0874045805f00c601847838f4b1f1a0cd611482991f310cbe02f806300c20cd4746832f1ed21ffe02f80610446087c784432f865e0cd43ff8117114a234477c4e8d865e0cd43ff821d002200840e38f03022e3c7c45288d185aa3bea3ffc21d002200840e3809721da017c03188050fea1ffc0dc8f031ede0b5479082211fc1229610e80110042071c19a832f012e43b48f391fd11a2214474688a49e9f142c29a4f1980ca018426b84b29df3018c7a78ef9027a04fc7aa4ef99e9e017c0318ef902763c6278fc05f00c63c7c09e8fbea3bb269c418805f00c6018408b80691e063c2410f8f069faf08748ef489b85fe017c030815902be036c07884bd11361cac38f87210ed23f5c49f91ff128d3f5e32886132405226e3288613112a226c45285c323b93f4e1e2859a9d1b018c0dc8f031ede0b547464f6f9fae3dbc1608fd2a407170c32a5201878a12728ffc43908ad47f6032806109763d328fdc50b03fa0f142cf51f988ae3e3e15c8f838e421daa7b4cf0704523e62781c05f00c601847818f8d04423e3a7a6c44509693d2e0088021038d1b7e36f82c11e963da40a08efe803f025400f81009bdf154c30746df80be01847c18f4d02823c1216ec65100c6018416e8def0dbd47de17e805f0022018c01091f5839a095a8f9c7bd0f3214ca7a7c05f00c601847838f8502823d3a8f8c255012e022c14d51ef802200840e651eda2ba16728f5d1e90c693e1e328878c9eaf27542de88809ea327142dc89d49df7017c0308efb1ea13c6e31291ea9df73bec7ab813f1e353d467a88f86a3b31c848ec51eb858e18e48f4c6a50fa1479e00f801101ed235e2e088d6a3cb0a8c85c51e380be0184260815ea3c31a8c22b51df812e022c14c51dd887245ae8b587b6a3b7462422a51d98fa218d27a8cf5102823c3277dc13b027a3bea78ec13f1e39475e01e807c845f186438c878d045e0af28eac1ad035e183a8e9c60f035e0bca8e8c7e5060201ea373c0310dcd473e047842ea39b02ec21746918096064c3484e31815a02c471851cb86a60e6a8e4c4150731471e137829885af194416b87b899fb15ec67e51c58aea15bc67c505ba0b618d28e1c50b0a714706887905285970f3c2da42c3858617ac16551bf84e60c8a8dec78b0f8146ee0318279014d46e606a90d28e2b012438a50e582da046487280fea36f010c0e651b58d0e19ea8d9c17b2363033c080437d881a0df28d7c17d05d209e4191429d849202dc03e4297853a024414b51ada14e1d028d5c4ff0a02123421651a997d2469e534857d17bd468e8d1833ca34b41341ec84e8a3471ba428251a18a1214d28cfc43708ad46763cf8792a337123c8ccc4c109fd465e346866aa32b12fc2325193819204ba8c8c6d50f0d463e2228464a31b02e4217437d86a20e521b9c373002e0df28c5c2a10e420ada8c4c7690f81461e25d844508cd46162dc911ea3071d8c3ca85330be611528c0c36b07d945fe222846aa2fb1ef43d5859ea2f71e9438251798e5e429c3955177841642428bac4bd22e145ce36c87c0a2e304a4258516f8ed245b63e78638a2d71d9422b51698f8e18e28b3c445095d459617c866aa2c7444c195516181e2119a8afc0e1028d45763d587bca2b743e43695159841616ba8a9c10902b9454632a85e50c7144de3eb82a321f20b72895c20b05d944a63ac877aa2470a8c16e511f80ba016c83c510ba21e18e2880c67705dd437602c8057218b06240a2508fa0c61de43e48638a0f3142c2cf50758872128a7e6c05f02bd0ea61a483a907253d1e2a687a30db93ba601e807a8d8700fc0e646a98d861aa2773c5190b593b8e26081629d9b3d1c2a48f409d6b09d4738c40b0bb539862558f5c8a07123427ec5030cb613f2726c27305311f8613181990fc102be057803107c601ba6e8c12f0266035c2574dcd8532029421647b581760a6237dc521223d1b1624a84e286ab151c3dc4201898619aa0c6c35506a6183a000c0011d69056e13983310d9d0216052842e800339c4000818d010a3b1413983311cfe02cc3678ee2810b3a94000815b1d8a0214081820082b73a940cc815b1d9a) (ReplayFast.packedGroup 6 0x782363c35b0a0e14644d589b10b7214ca218c39d013e02342728f21134e10c472740038e9a1d2c36386b7000603fa4d3c4e5134d218e0eb886283ef1c7437a81f69da70e8476949a79e420e7404f808d134e042404f808d073a3c842188eec9d7f142c2dc85349d5b3afc7564f579066062448f4f558a1214ca2b4c719057915962b486030ac93d4607b810a9e971f1c7a3c719056d3cf60e085c10a753ce6860845a9e1718b4804492f837a24ba772c2fb1dc9214e4298f0b092226d449a8f21883e253a786c437219539260298e4b073e3922784cf09108d0de600e800f06f13c2e3ec82cf10ba02740468051001e006c0e68ea91d2607b47854f03859e1f62199c2a10665235646a81d71375214e4298f03013a0234007801b05360734786885d1e3f3a4c0f68eba9e33214415b4f0d811a027c028842f20013c2e14d8eba9e1325bc0eb88c29e070b3c42987d89dff262c46381d710953afe0f68ebe9dcb12f44e6c12902b91d1e34889cd0e8d3a1e15c90a70f11277617b833a93ab12f433549c59f061caa429c491138a1224248809f011a0144321885308623a9a4e6c30b0589214e429809f011a003c00d81cd08623a440f78eee90a7214c4258841108e13a43c3876321320da442a49c5813e02344d3c4311d8d268604f808d0861264633191f482df05b40b790c6931b182430681b093130be41774985897a058a4c0c4c308c925ce00b801d004600a48288468872b10541ca496d86960f3a39dc4ab21a51c0e0d590ec862705dc13683128de30d6430745cb81a60402144c04d0a9201742cb81990512077c2e586f085130a240ff87030b971cec2e5428985120cd42e549658602057c77180c921a5258666485d11995256e20885a706b20f424a4c6230c4a30d24a3c7bd0f56166a4a1c7ab0ef524fe30a87170e421a7c3e885250c6924e6027810c92571f1c3ca85328eeb1dd40a2492585ee19aa482c6310cf5238e310863491af170c1f3487b8b7e21ea465c68f211522961de9115078122561b488918a1614ca440c5e90bd647e243ec4c10a0121ee1b2857b0a6521d63338659067521c62f984530a710026333866502be00240ae48598b8601a440fc7bd0eb20fba407c01322911fe62e081bb050e08d2323c483230d15e603280631dc9125e2bc89050002071c24b86468c97186445244978d1a1944032806311c621844e682a703ae18a44e286150c9614242e2862d0b62125c32485c90b1212147a38991086e25e2325c9c5139a21847a8864b0f26251c8d0464b939a27542868099012e176c4e286150c5221840eb868d0e461e7c34f854f216a0c1416684731321191e2c38579012e008487681c711c621844e681d71ff515e6323856d038e21844e685770af2277449c84910c95191e318856d038e125c42c89dc892f1a3432342dd8f6e429c15b41fd8d1a12243244001920a071c000868f03fa089e316848f0c9107f646589dc803f18a428690648003232c4ee87f900023ac417f865110e2256c46b805f00c2007c21c880f1301007e30b805f00c21f043b4815901b6115a000c0010ff2071c00f91fd03fa207a00fc7f9103e1fe400f41fd81320254030898109c621ea00fc1c700be008c008862d10e2256c4488925128601a41b183751e6500063fc81c70132022c02f80230022131c00091fd0c5a20644388985103e256c44883750856250c492806906c6107c79e40018ff2071c00f81fd130221d4032806100c6000424d805f1e1621c4743881e83fb2604438806300c207f440f81171f35007e0e3887511c6007c44a84c3092e3d5c11389a711020a9c032806303fa403c0fe849b05b9089e04b806500be018c010806110fa25cc4d080010c2e126c11345538b7647ea24bc8950cca071c34687f910ea238c032806300c216442d885b3000218b4323855310e2235c24b489585fe1a343fc862d098e186c471866b0b6e2254495867b0ba2125e1538651130226344c484970c52142430a906492571a3430d89218b8e19aa44ac61b0cd621d4032806300c200042c885c69033019403084bd09651fe63fc82ff038e1a3404c8095011618b440c84e30cf63bac19e481985fe017c030880f897a057a3fcc62d0d1a071c3248489038e026404a880f09c601843fc881912ca24844b0487b822e3ec23fcc1c7101e1fe4448868d01320254271843710f6225426489a690f7017c79c808b00c6404c110901b1dd619ea43ac097004243b23fcc099012a138c030887b0ff221d4490c11709923ec2407c1c723fa18b4440868d0c920264045805f00460044448842b06ea203c40c8965127e2484034841f1e7a0d944b6480f91ae194440748959256185c32888d712920d8c8ed48918d1a1244324480f8c2e462440748158562183a407c437233e1154248889101c220541b1880e912322541b188909df746f42754227854e19447cd8f0b1ed6089c32a873305b60b048768f949df3036c22c47918f223ace3b484549d630bfc746c05f00c2130c0af4e8780d2250a72cc4e30d01232e44086130ca2232c31286390f8e1e3446bc5c11389232e30988d70f1a1f1c31c862311950b5625c8f18838f007c16789dd038e241416a888091bb0384418c6df05710b564558097004243b416a88e28dbf1c843e8863885ab0cc416a82fd00be018c01089c50d86))) (q (q (ReplayFast.packedGroup 6 0x484e38b82b6a423143489b47118e223bca907d1830f8d48360de8ad0a2270cb48898634a417005c0e652098bf619aa7c5cf8b0221481e00d809d043548161498258a1971a2486551978c36465a00fc2a1003d480e89190bb20f947ee070919ea3cf15ac2b1858307251b1e3639052a3a31c844225163a2c6414a8e1ca3d01c2355a8ded0a7057145f63098617177d45c68538844a26f19348be488d833a223288fc7c70c69439630a8fe0828706240a150cb8d0219fc3188f6ea16b18b433f5093819203da82aca390b7228d27f0c64d0b723f82809c457201317dc15c4ff58ca244da7f0c50b22f93f76887863a93a327442dc89c0970319443268b809fb32f7c2dc8be49f1b06243f6428984b60a224b2c4c112c91b9e12d86e69cbb15bc72e49918cbe26427b1c5b91ec53b6e2e28eda827f030409f406f805e01ba44ac5b9112933f62b78cfc9cc3030c87249f3897a46f227bc4bb201106a60d481e684e309c44f9406d82fe13da016c02d00d937ee2dc91c283fb0b3c0fe4de58172474207ec04901f9378617b90928e7705fc39d4dad8d0a36b24d9c17f1cc126b62d4905492c71a1485a493784ee3fd243cd17100ae016c43c89ad1fc226ca0e5d11f23ce01f20a2c8af0c3216dc02e805700b6432c2e2887f13860704119870f12c605146f28654828b258c86589c3115e254402b805d0b6e016c2e2887f038208cc386875b07da0d9449b836b12ee1c1487c9149120642bc2c8805903963e847ec81450076131c04084a1025226920e5c9632196270c457805700ba16dc02d85c510fe0704119870521f24524481870f0c3208440e58dfb0ca9258e86589c3115e015c2db805b0b8a21fc0e082330e1e18642d289631bc219524b1d0cb0b4a270c457895100ae01742db805b0b8a21fc0e082330e1a1d6c1f68365126e0dac4bb870521f2452448190af0b22199c02c8145098e12844d284ad1f1a42540e5414580ba015c2db895100b621fc119870d0eb60fac20d870521f2452448186d90e1e18648098963028a45ec4d2864f0ca9051602c805700b620bc04081450076139c7ee51f587a60f44222834b08d545c643c81c1135908661e983d100520d5c8b88218a3cf005400b8215014a0f428eec6650cb219ec340860505d212c28e2c5f3094546f609484b2a2f7199c332916d82524576258860d05e5452602c805b2245404e33286592025447e0488093042a00a41e850cb93a6432c4575115882e09ec05350cb8c3219342db89c322ba447a863c6190ca21ef2845c60705d9406e0e0823292c7254433285b700ba015c02d89b30b8a21e44d681c104661c24382870d214e42bc3ad83ed06b60dac4b1901b08d6036c15e501b80b2017421a844509462652809c47f09f5403e3e48634a01304a47704fe1846645ec88f4fd7863219f27dfc573037617048d04fb184e207a2379c7950de53e6e012801303993e560cf81e69f17031c0894f6f882209ec2d585da9ed71a1c33f4f69807e03da7b2c76308ad3d8e1b591c29e433c746cc85bf1a593c762dd85b91a4d392e7258f1d1f153c4e25f846699eb33ec8e28cf48e77035c39d41dd832609a40ee4ee1888a12c21cac559072927d60be91b093e7156c0f449df93be3b844f981bd13e93b860dc81bb13f9277e4ef89eb0382278276dc20b04a13b4e17f8ed18d120ce2732c059018605b434a4e638b7e14ca72ec6210a1224ac31a4e5385424192728c42f077136c6046800f00f936be21c84548fdb46f4277419d801e0e740ce801d06ed13de2568130849b13dc27c866a833b06746d8839d1b5e09343f647f1908e1fc407088369c97050409d8f12833b067406d89389c930cb4277878b0e85391631184790ee645b26d8c19d0d57036c027810a80d71aac035406d828202ac036413f805a04fc07346cd81ce1afc36647ed80a607860f08ed11db60e9477041e19ca23b5c1cf8eee833b39141ce805303c23b0c760839f033a3b1a0f0c7ed00a607840848e4a83c339140f08db11c9139461d18ed29c930e740278e5d073e0674731406f845201ba723c7cd0c7539161ce8e43803a003c1bb46a38d4618ea4d5c72105791fb67218019001e1fb426084bf01ee39424c1c6230c711fb63f681e11356131c27e89829c8707842638daf1356260c34384fa9c8318d486682b89b6311d44c74983809e3a047768e6509ce11d44c149ab80a63b72218c5c103820af41bcc8510a7507861bc843103c2014c6d78edd073a3bb41cf8ed50d0e26ac2824daf873a06726d6c62d0c8926be8ec884493570074007846306e90de621881e106f213cc0848ec886f3078421889ab135e0424241839f06f23b024dcc09d011a0a624d7c9af03c126c62e283d0935f042476349ab83c2014c0848ec2934f1b7c3954431886226d24d0c5eb05711b1e3e38719108907861ce8053003a003c0f086c71ec60ddc72446c780a607847b2804f0d8e1fb61ce89a08d8f13cc086419d813e0234216419b833a066c34f41e19c86394c027810d03c2013c08684f31c9e39242418379873a0de223bc6a30c6907860278e4102ce36c40288e451ca636b46d78431073a027c04d8053008e214c3f6898309c626e4249838308e611dc1c08445097626bc23586311342393c1d180b30c6a1f1c3ca86c70c1e15ac14f86790f72391c0ce82690582) (ReplayFast.packedGroup 6 0x2af29a3c3c50c3219343eb87a50f821df432a87210a1a48442cd85c924f2258c2638305093a41b42fb821f056d4d1632a872116b22b3c9728c4ea6870d8c8ed52ed804a00a422750a9a15204a4976515d97762d9432691c0a1530c6485441cb8f1a1e1c09484bd05f613a4263815f22ba072c2595341881e0f4223bc62308ee426299fc36321314cf609484bd05f646f406d815ca65b354c9968c28a67719343c65339a63648e45e05337a3822dca99ac5c90cf54c068e08b708a2b0a8485c451383424c020b8c6190c9e1edc853927100660a843e0877d1ca61454327906b0f5e415c0b885130233030408c530f893a4c3c251533388720f14998c363083e4cc422a531d878a4c7482b533187ce4cbe3ac8766a65b1934971413f8c32195439090b9056e06d4111859f01821b0409f4119823243ac34c509da13a18e2995c43920ad442e3b1878d0c9e17bc326932b08a935de327864d1aed17ae8a88721056e17c42f5910aa657345c1b18ce89a7b193c3268d3ca6530a1c1945327a6160bb2992c0f109124284991d1b302194bb6316831925f6258c20b84e3012a4bb23c2d06309921e12990c3d3263f103c2089278a63b1274987c115261d4c6e327864d17a14c66312862316cd4c5e3128636a62b29a42bb8be2a627184c7ee531185de0bc4031930aa61f131c929530d80c2018c1784935833a24d2985c2ad055e00aa984c06100be0582983c63917fb18943118bfca1530bc417780630c0e42a285cc6192171494e92992faa60b0c6419c53038c9e19346c151518fa24542980c26f04294bb60bf92eca1531a2418c90a905e24bfe13d867ca5fb196433e52fb8d120c6433f52d389864b4a85ec115217949a626487852099499e9339268a5f3107c67552f7a4d216ec68c52f5898603c4243846ca5e703c40b152e9886a17dc97452f183720ada977c41507254bb6050818521514bae06d8830a5d348d423552e783661c4a969c48925a51fd630c87b70f7a429c38582bb0466019c3fa52e5837249c2971c62524954a3e327928ea5c31cfc19652df83124b340a44d2f891234ba96ec22905794b6e23c87710ef149e63429278a50b36642bd8cfea1970bdc865868925094b66311924aa37b46f42f285f110613d1e82e87c70bea3d1a96bc5eb1e314b562df87c0a4d7070493552d381e211b2968c0db259f12248c352cd8c321b5c36d90a70caa17c415c52c78b824b1a965c43d09394ade0e092b6949f07040de8a4ea59303c423552c783824a92962c51d0c1d4b0e0e081bd14a94b0617982ef04f208528dec61323794afe309910aa57b107c274513785e207ec89b46378c2618da889c18922254aee30582eca57310cc31c52b78f6e4aae853879705764aac29c52b58376491a959c4bb088a11948c3834b256301041bb52af81b62112956c069218946f692587b70bd646f2560c1b915814aae1ad80db08d54aa62438466a54f12ec2228043007e11aa952c61924d5352630c8d49250e2cca94ad0a724e145ee5988a490b724a5282dc1c122f51a863508634912316e482d88909a6f10f469b52a38f362242759c369112a1e6e759879aa54310e46b0c4371ac14a7e0e081bd14894a760a98256a537420c448528b8e424a2a94cc36908a94a5e30b9066a52b142c0de8534a52716f43e05291822a07ec179528f8872476a8b4c2a10f7245a2946c36b23054a2e2f582b6a51315b4943c1c1248d47762fd85fd0ac10b7630c82dca2f706e455742198cca45ec10c841123b94a1618c908a88b73e3c22d454b870615d42a5528382560c8425886050cfd487621b921c8a97152c31c479f8f3e1f122a5c7cd0f46152a940c2a10c521a7a5b7c62116dd1d76182875ca4ff214415e527da43a21128edc61723b549ee0e08f4b9e96414a937c2fb025249ba93cc62d0cf549de78c8538a4eb17242cd5273838249c615082b6a2db12f417d916c8de30d5c37849ab93561952933c5b924cd49be25885ff0cd549b60e08069046549ae8c58654a4d349a42e085bf165149a65a985c31a49499e2de85bb164d499630284b0a4c7038490f526183121f7a92ec79b0f3a1c843b4925d0575497e141825091c715bc471521f9102487a92ec5f708b1496e2dd85b91a51496639182c4a4af113409684b0a4ab06f48d052538c0e3782928c40507a1493e38f87210ed219542f78458a3a303848e8524d8b7e3972804d00908b1492e30c910aa42316ec9085189a312116a845d08b0cfd4196150843d20c94926168810aa48f193428585b9248b420c29a4f4b85423d2a4a3c64d0a1616e44a352438e560ae41508bf2a32f0bf48cb52418f521e5c448523f8c2618545f05163860e458a91ec685216924ee0ce893a92130674484523b8c26186445952398c46442a91bc26f043548d606d82b8a46710dc3d752318c361a2c33550798b7241e2917c35b0ada2242916c5e70c6948ae3438904a4531a2433d5223886e357a8f2c6510c3247928e2c7690f35178e208827b2445167e8e285e10bc6167c4a184a2a38b1f5c89b90af2389489e8339074a44b18c42b55223843600a41eb522182760caa067c17b019e04c290fc63920271f1c38c8763202548767c18456a4373d2c31d50cb8632432a90cc7c70c7526863c687b70f8e429c4d08634a42f06240a45173a2e6052290ac6431cf5)) (q (ReplayFast.packedGroup 6 0xa8421e862b225a49c24cbc685216a06fc27147f583820a843fa4931898624c23d7c2a10c561eba4b3c2a10c5648ca4a3c11502b924c60fe8605124124b61ad8538924303c424484668b3b142c2ce47ed837a1fb246bd1d3258122f6326929a8e1f070479e82330e1e1e723f6d27110a23d3a3adc64f0c9a2d1a269c1c108873c647a7441d8c9e19346c043fd8c9e19346bd43eb84f6258a1b3d06720c50d760eb854c8433418c3be9292837f1a144b18417216906d620784e2827f250c2cd401f85f642a400f9267036a06fc09f8bdd1a4a2d4c6238cf71a96107c15084c30432193c6bd8129088a13dc25a84c709be47d427480db1d0d086630c87b7214e49c40e5c1b9158d04fe0df81b5003e0bec30d864d083a499c34282190c32110c20f813f07fa499c0e58d38827f1864326841f0f821d6c3eb83c526920f9c1f5805906b60d9c1ae92d30c9a2cc44b38c25054204fa221c61924ce24c210cc64d083a2edc261844304322f32221cbad083e0f149348bc4883b499c5ce8b15181e186455042cd856e15b444d42198252111425a8489256506fe0da801f24ce186c342863305f606fc10c82cd09a610742f685f108860d943f688958d0a186c17d8b8c8fdb2d1c3e1c1c124ed110e6848d17098604a422284b51a5e4aca20ec6150f821edc3ad90a70f2e107420f836507ce0f0c2218b4708762cd2269c6850c362c3a166c6150c9e0b343eb87b7215e429c3cb841d083e0d9440f806708862cd426180f1167a058408a90628887070479e92710ada1e0c613441d965249cc60e42cda64a2eea10cc61505f6337458c84c30c9e19ac674821902521114133c4df096a03c48fa41bf8c2a06d400f92670c9a06fc20e82cd083e0d9422187b70f2e37ec0e081cb04ce2cba221c41f0c9a18543db87970396099c5da443b898604a47a6441d803e06d40df864d0c2a499c17d87b7214e1e5c20e843b025212f4133935325122c3221dcc0b24e62c4220ec64d0c2a1edc3cb8267172906fe326861524ce06fc166841f06ca0f143e142cd8c9a18543db90a70f2e099c5d38c1524e62c7a133c48925a648bc6d641bf837e193430a926705f604e416987d70f6e42bc39187a5214e461458583c519864d247f08947209a0a7c08a81fb0b92099c1789279060a131c83585e908863984166878d0f0e13a477d80b3083a061c87342cd80960b3445e41bfa4ce0bec0df84d308751e0e2448dac89a7193430a92670f821edc3ad90a709a6107c1b283c507cd134e57e927317f510ee342861b17120ff62618920837f142c326861505f632545c28c9315f62fe426181c105421edc661860d255506d600f92670c361a1417d8895036a349467b8363251e2e346bd41b5912a2e2c30b92670c361a1417d813905a619344968b2717422e3430b87b7214e1f043b4875b0f1a1e1c4cd8c39168a265c68a82a124e2107c1b182b9037e06d43f684e923b6235c84c80df030e0ff4269843b0f0600325d0d267179a2eb420f81ca964f499c5ce8b15181e2a863db90a724e22a660dc8a98925b193430b8439125a4ccc5d6893198322c9c55087b6925b19345ce8cd1126224b460783c5054241ac3eb90b9098e1e940b892790bce49d25c5c61724ce33148228c990c9a072c65d4895a4ce186c34282fb180e2e2c44a8b8d0c2e442c5a34b0f85f62e345e84895980e185c3268b0f1742107c44a87b703961e5c7b181c1169122565d0841f0c9a185c3e087b703961da43cb8bc1112a15b46d64ba186d2193430b87b723b6429c21b932917512c3e32686170f6e429c3cb8b0b1ec60dac8ed8437172e07045874b8b8c36499c603868505f62e2c65e8b8d897a24825c5c6170c9a30441b48ba11716420c17d8b03025212f49a98c9716012e2e17d8b8d025212f49a98b8b192f15b421b92a297430bec9af8ba11945304617d8b8515f6325c9438ba1825212f42b693529633304458c926b1741301e8bd864f0c2e1edc8538b0b06d64a3a585cb0b180e49cc5c9517b86d24a3a64ccca719324ccc66250838382420a822cca71a93107c64c4cc38c2a0f1432787d71fc24a449a4401f85f642a430d868505f612446d6856d0b06171c33584c3097a007c6c08cc3176a2cbc9b08d389987185c933864d19864da46be864d26c9330e5e68adf256a298a00fcdad0ada007c6a9864f24ce4d8c5de86191a924da43db93470f2e45ea00fc64f24ce185c00f934517c9007e21c86170c9e4c843428dad0ada499c9b39369078a007c3c6906b0e7e131c85a9279060a0c7c2ed832b0816139c822401f8c2e4dac600801f19854dae30b928716114da69338b2b250e1edc60c8aa19542429c97253678c9e2ec45ef93658c2e0dac94d5135854210f489a536399622e2457f93618c2a4a1a9afcca715fa4a1c5c3535d831a0e6a923c615248d4d2685787a52691420e8418f62843312f4094821909654a4e3269292a11f188c847442b814610aa5e0c49117324cfc5e0477b8ef21dec3e487ab0c6a179c2ce535b882e138a72cc6891cb14d66318867c87a7103c1e95357a15e127a9aac363083e430e8618daea6a73c2c8a98daca6a34b9458d534f898e4d36182923ca69700f40b05349878a415c25085f3098e166c2e49278a6532c8460b92e5153d442e68b910b19d21cfc3c3841f09d2131c91e83052652) (ReplayFast.packedGroup 6 0x38439542278d0e089a896c04106e9442e26e8500a1cf19f413d821905e203540984f1389063c4a85ec31d0636029a43ac687063619f413a8874a153120c27f508389ae1402832c2f72609415e0c484eaa08b496c6d1500b80ea48127fac06100ca12d26b0ced51ac23bca7f0c1592366042a7eec2ff1dc53f6e222844921a533a62618ce900553d36015812526213cc6078848309fe056439d84669e5b087c1944f2380c2018c17947bf8cba058a022c0ef00890f9e20f933107ce17bc3df4bcd80ca3d32110c22120163cc41118fe28443088410f82291e59088679182211fb5049e0938bcc9ec709bc13a85ae8857023c2154f4f82fa434a7a6c34b00553c6605f80fe9d0f09e410d4e6186ae0f3a723c48308d937ee26192c89b370c1438dc71b056d126639687b909320b6a6c7c61922f9360e13e81e49ac30e8476e4d41897a11340938d41268212d26a0c4bd185a12c41e88127210934de1b38d611a8134be09184b099d303b417d812502b933760dc81f499a306e483e4cc3807a1f9265eceab03e23af2420c19d1081326620f84ee992f130c828802b01da119a64ac6191fe9314615887dc987f13049184c3d819603343074c3989221912619c4c302c530b625e84ae984f0d2c607c411079d302e321902497cf2b140eb8d8e97bb01d40af4bd9814e01d44b24bcd889a12c25e5c0e902b92f265d8841f17450c5e2608700862b0c5418b4bc382420bc25ddc5c50982232a5b8c30100ea0a4c12a4b6b88960f425adc2750cf92d0e20983be967b15f45294b3b8872259a59cc379056d2ca609484b49633142c2cd45718ae2368257ac57b0afa2a6a578c43924452bae3118636925b0dac4964ae39f0636ba56ec4d722e92a865ae81c117d1259e9ab87d6928718bc345848b127f160c322492d86d2335a43cc71f0ed242621b3c4391a6d086618f92ff05d9072e261846682e3250c82b401f803e05c410c8d9b16a6311c5ee81cb1e95086693382190c9a05c46b482678c2648e210ccbc902e3007c133817117b22ca46c9417184322a841b385b904ce0b4c43c892d15da2d0c0b88b38925b49ec62042198432099c5508367053e2dac3128bcb0a16193430a86390f8e1ee421e8bc286cf007c6ca8267843224b44b3826706ce24fc14f92670c2a454439082b703821d6c578493f89860a7c306812922ea12d4207893f01b620c4311862518650d9e133892d003e2d6c10c8b3b12ce130c3068aa126060d9a133c92d04322b8c2e0801f17ce2dc44b3860d0c2a099c98d91c0925b259c2618aa115ea142c2dc864d04320a7c3068add125a2cf45754add92ce2a8457a82fb16322b7456f4b1995422bd458c8bba9683166c4a184a095eb007c5e6850b0b72193410c861518162bd45a0862b181e41945a54c0f92ce130c14f860d09ee04a425a84df127e036c85c4c0b979a259c261850b0b72193410c829f0c1a2cf630a92b695430864306896704cf130c27b812904cd24fe26191f48433086449f8d9090ef4b5c29a417190ee04e40b88b24927f142c32689671816086455048d78c4a24fa10ccc27181e235c59e821895e34b8c5784b3d8c9e2ecc59e926725b12ece30a85c11765309e60788d7043216e457585b918392bae32792d925c62baa60ec615176530464a39062981f235c10c8615181e2b8c2e0864f2601303e46b8b1904312f4608a908e95bb130c56e8ba9a17a423a58cc5b90c9e2c625d0cba10a69235e46b89670432302c97b892c968b3c646fd492d980e2eec3ad924a91af259c6058bd286cf18540e083670f6d1fd6263933486cf1e5c85382bd056e036c2fa892d08d5086646b801f179a086408a87f48433193c24a8b3b0c2a0d9c10c81c1168210f45a24367967617cc28583671ae508663278495167618543db929504311fd600f88d7179a193c4b384c31676185417d82f303f61fd42858ba903822bd489a8b408feb2cec5ad87f518a12ea65e6864f003e2cec30a87b7214e2ea49388af4975318543db90a71751235e46b812917a1235e4b3801f11ae3612605c12911af0bec177861d088a13dc33b88d6952315f45484c078c4618946164bf9a15e12825e8c01f1b092f3600f8be8967717042dc8b5a92cf2f344b38bd116a619343098bf916752f465e6896717a12fe6933923897a33664309864d0b7a47045b692d9185d2f364b38bc9803e36725e0c6150bd61e34947852f2431108e05a84229777170430a9339176707042f54ba997d249cc6294ba18f32391a5c6c5d708312e2e2be8a70970b49042ce493f8c2a0a8434f8791127e1f1415b852f0c692d3e312916886cf4c0c30a8b450a160d9c6c14b458f6e1f043d7877d20c630f2594cb4f24f630fa4b3d2670c2a259c5948b450bd607043ad9239167d2d164b38b290c2a007c98d91a91fb92ca699e8be50c9a2c6630a933692cf007c6d1801f16322ca430a864d0a161edc8538797168a07045a0896715e92d1600f8b191ec649c46104b2997922f9c21b864d23b62c9e1b58bb29633007c6ab92670c2a4cb48ae421998a22bd461b821918792c3e7c18458961b4d5c38b4b0b86d60da466a4afb86c6426499783ee95432a845a842cd859a36b244ad12907cd05c632682a1217210f43158170803f007c6c4801f1b22007c44a8b510a161934550c615188235e45ed8d630382)))) (q (q (q (ReplayFast.packedGroup 6 0x13c92443118c721f1c3b1919f10620a8446142bf809e121c0a08801021a0a8497541df931e01e430f804f111222e448482a103be242c24390cf1061077e31986390f8e1d8c0cdc04f233e05d606d92488283130c8b0407982ea0afc91785fb136a027c04d868900f2138c33b819b03be0c4430f86390f9e1e2c046800f00f613ac46f82a1106205044164311894e24920efc6670d1201e433b922f057e026c04f84e303360cec0ef85c51371077e33386650c0e181404f809d0136007400c801b07a212d409782ed042a08ec19d419b8bf60bfc34484bd0cd6187c31c87c70e32181c302819b165224042db86131f0d066e25e82ff013e023400e800f095a3784480872b01b605844d8807c80f3187c91789b5057e18c431c87c70e5a1a240ba85fb0c0a077c03c819b097a30b42588925022a11bc3408305071624020cdc0790c0a026c0468019001e04bc25884b70cca19a425d807b0c3e18c431c87c70ec6066c463883710022374461419b8542006400780f70d12013c7a588310366042c3f881b90336096412b83311ede1a020cdc86d01c21fda03cc61f0c721f1c3bb808d001e0c4417e82ff00f2066c46388cd116a20041a1c11720c5066e30f86390f9e1e2c275809b0032434c3e2876d054220c40cd83050282208440d843d08f60b042a8414180a2013c09d81410ffd066e30f86310c721f1439187cf0f161f1c23884e90166066c33a8ece8623187c31886390f9e1e2c3e287230f8e184c18883050cea13a427580b308e2066c32787770e5a187c30188c7116a10f482682a31b9e1ee41e1859903f616d446d419b8c9e1db439187770e5a1c64309804705420b141638545131623fc21e904d20c61cac83e8dcf08f2066c1a183fb0066098c732454580a63b7c2a48ef688e323344ce82a10a8a0b12188c6890c3e18c431c87c70ec61c64188847111fe22d441e81d70aa111c630f865120fa4afc2a884710a62235442a455180a23aaa188c04f0c721f1c38c8339033a0c44086848711d62104497907c88e33bfc84c8f088623014402780db02121cac8038f81206a0b0445a41df8d1218c417b831921161a0418c82f70d12027c04e808d06763bac10585da82eb0afc4da922f03be05d430f86310c721f1c3b1871908e213242638613062223644ce855111fe1d34328907d12de2d3c84c852b1375154631888d90c0a1cdc8ba84bb105225bc23ec0e110890c4630f86390f9a1e8c3e3847108ea132434484c70c260c442a8847d0e9a230c47882a10ca21ee428489688e9b181404d804f003212ec258812f01e2043423584871c8511f630f847d0ca20a8c3dc8509133115460ce86050136006492985510262249c4ae8749898603c495445518d120c6434085c90c62187c39b84bb108e3c242bb85508e6f18141a2d0cb095d0c463b1919f01c20d1418845178fce45248ba87e8862317ec30288cd100212f48ba82ff0cd622d42db8310868b1cb4302834503ae48c21a2c4510fe2213c25e9175096220f4918811505820e2a0bac6890c62187c302898b118e0a8431c87c70f9a1f1438c87630f461c8c2678957033a231c4c58175098e212c77f8577058a0c1434085c90aa2153420085f3068a115c1c490891e31133e0ce8923090e250426792af08d1133e1ad924d130d11f647a84c911f10e2e15182da8623194413342c3890e461a0efc2bf245e187c31881df118e262c150884b1dfe15dc8f582c883bf1a2431884c7057e26d491786130c3e133c266888711b20a844c18f1b0f8e1f1418287190e461a0416482c3064a22a4134876d033a027c04e847d03361a7c1a2838b0e921d343a7873721be0c440ef907d037a145c2c885da9153013c6da4887a45e0afc309861f009e0b0c31c87c50e461db423e88df05420b242a38db5169d20de34485fb0c0a17c415188b505ee45d440082670b6e19ac25d91fb118511be04f809d0b42176a161c46f058515160eb884e8587014c0278e5e857f227415f922f098e1a2430f86390f9a1f143d18723106e48fc44186311152187c16482c30bea0c1434085c90a8a153241bc61f0c6222a444184c708ea48cc31c87c50e461f343d18837060a0c644438dbf854e0b1241bc6890d0217242a885458aee20da15fd22f113a187c0298051247e0afc7ff888d1306121c3e288970eda10dc23c42bfa45e48fc441863111522274309861f00a218e43e287230eda490423d8dbf1d5619cc33b8eaf1d3e151415f869ea48317dc23982c8a47f220c31888a92467075c41b523180a60144751522f8c5a2762911c4c32145486604f808d00a610bc1df492581360064492866b05fe04ba902c65105461a7a8f0d1e10c69474e1538307058947060d981fb04a145663e38763213144ae17c912a8ddf077410592ba83bb17148ac419383261bbc0ee50658d12419258cc5b916312ca625e8b289243130c490459d8b72167276dc68f10f9178e2d585e2815b0be476d406f815a01ba8cdc68b233542d634290b4824f12f4093518f8976463a8c4c619247d394e30c8e5285170974145416f82ca05ba044c0490111000e0248002845f4624116c653045a08bc97051898f1a1edc39f90a725ba0cb28c2c617231145f61498291014d420e34384b9210545ee28d8392a16b18b433d8281216945a631885d90cf9457675a8680a26b) (ReplayFast.packedGroup 6 0x4b124ccc25704b2481c89e498f8af6188c44848878afa221a491c3011245262e10582f9015a261e12b80b700f50a9615280dd057125be5938bbe92db104425749418c02198c01080630022017c7918991000124ee31291d924e124ce5328bd703762b82497ca4f15822d32493c5f5056d249630d858e924745f419d45518172154248fd10f11c5236e2e088da9233438429949138a1247ca45ec5b91179243e6a6856f1aa1207e2df881e921715f46b449098b760f145a049018b8a14642d7435d8c520d7247fd10d19b923ae28c85d10b5d239e183904f065207ec92f48dd8c3a0c0410043d786ae12a41eb48db83820e1a46ccc0b207123568c1911e917f081c84848b98ba21582454c015214922363288636911309f43814887837a0e1a43bc5d124f121b620b840f1dcd218e31885d10ac521560eb8dbe90a73ab474b484f8092013472f416582da059472b484b8cca199c0af48478052008400d801505f64c9a420c61d097619aa374d2790dd2258a41ec6230992427a41bc6650cd2095215fc4c3057d20d601d87e490630104232482da13210dc8554829887a4802036c5c504160bc4176860b01aa01b42d940cd8192033425846bb898611aa0b4c16901661aea410c5db082e19fa404c27b0435200631481d723a51a9e82783070d4d1ffe34490bd0cfd1fee1b28e628fef185c3c647f19dfa3d4c09e8f588f231eec3c88ad28fd72b2c53581c114a91f9e0dc81bb17c11eee3dd87e715911fa63f48b6d03722bba3f4c1bd03762b523f3c56f15991eee2bb857d1b2d1e466ce85731b411d362bf8d9c8e8f141405d84ff081210b239bd07f0d85046e061811a8d7b0bfc0af46a9a3aa084a34bc6230b0218d486692f08d27103c4b64691892a04c22ccd1d520311656319858e8aa31014216454f8c4a188c6044547811e028c21645458d1e12fc24184ff021a119c0c185ca88e312fc2384517804e004c1bb44ed854e0b6a267c17f025d11c6241850488df016c02c8f06888300a40138c5084ef1a2c28241a7834e09dc8764351881a0d441cd443f876a1eea164c04900960b221fdc56f0a9d0fde25c84d7096109fe13f81e8870f0e1c2f38876870f3d1c31a4385899213aa1acc619169d0d5602181ce8623182425884b506b24d02184c40f079d0afe8288464844b0f342574217854e431418386d321f20b6a0efc0431799076e858849e838b131c9a6832a835f15242a09028835706ac0f3419d80c6017c127883481fb085c10981af0b5900b601686a901f9066e25d8ee082ef12443ec4175a43a1caa0b7c1bd168903e61318595044a14a40e240e78a32077203cc60d05dd00de03c80e702de214c91d88b3033a05d442986050c3e26d40bb8631139e24ec47282a1033625ec21b8385070e1fbc028804703be3d5c0c3818b057e1c943b7830903b611ec07c803683b7214c472861f013e026c02891d3120e0b0c2718eaa806f0a840ed81d90a8e1a542fc8791006e462a161c6070c0a0b0a184c6070c0a193c32889a9120e0b0e094917505f6440215fc2a1009e1c643b192710572426406d810b021a0afc3c6864f0ca226a448384bd02520bec8a942bf8a62271a0efc43709d61e243c787710e8a11ec19582c11ce9066e42989b500a2013c24381411eae3db42758fc31bea11cc1aa878682eb039c0b7885300f224ec302819b01ce05bc42988b311ca0a8403c819d0c3e013c4bd843708f21dbc38c817505710676073816f10a6264a0b7c0e702de18b44c9416f8c5a039c03c8631139e1814168816e833726d4029848702823d5c7e8416f91ca26d426489a9098e027404d805300a2013c0cd8f7d1ff20b040b7832322ea3d5c7e3419b80a2013c23a88631ee905de316891e81cf01e40bb888901ce131c30f86050336243c45c89090c721f1c3b182a11e9620c406d819d0586242a0cec0e1213220248ba88e70ca2099c2988918833726d448984c9121d05de07389b50c3e181445686390f8e1c643b1863102ee193c264924b118e262c93884cf12ae36bc298898682ef05dc456861f0c6601e446682a11062036c1fd417780f205dc25d84bd0c66006400780f707f505de4da80e7115a187c03c8605098e12c408a817702d6062c0c4819b054211bc418419b936a1814263861f0c721f1c36a872d03361c640ce8613008e231c26688bf1002077c8ba82bf116a230c188865105460e2c83e8309224610dc06f80e30d6e06543dc850f0d2d05de07381771159077e31888d882ef187c4da86390fa21d1419687cf0f1613bc05a80470656097c0bb83f70c0a131c3e386d50e5a066c2588115033a1a4c0ef882d218a0f946dc924a83bf187c31c87d10e8a0cac263860522ea237c18389008337437428b416f80a6013c7bc8475203d039e31889b50c3e18e43e7878b03be415c4c787c50eda1c8c3e38719033a18cc027819b111a22fc49987eb054249c441880db017e05bc21f80e708a2124c086443f8fa21d143e7878b031613b40bcc0b5065905be0c380fb061a05bc0bc40bf817e110423d40e78066014c028804701ce1af423884791d4610fc3484471870e0e143a3419b936a187c31c87cf0f16077c82b898f0f8e1d8c03c860508e21fec0cd8749112d066e319819a88e326d430f898f03be181403c86390f9e1e2c82b82bf062211be06d863307f7)) (q (ReplayFast.packedGroup 6 0x3b9c235835b007a0e9c6788d951b12358c4c78d90874f28b444a83a70c4610f426484790ee61dc43e787890c6a4af42bd8d26874f344420f8d690af60e9c3a987550f2a1f346f048959e42193c44a8d6b1a2632e430a841f1f1a058c51448959a62368c264841f112928b66818f210c9e184c3db87c904ce414c604457580a6121c1c9809901d6104c1cb92ef0e6a181c34189050cb23b9c24387350726104c23780a3014a0e5c97786070c1a0dfc91489050cb2196c32e846b06b615d242cc0a3014a0264985832281d703ac079802a8aeb1224243848306ee010c01e832305ca0b9c5ea825702be35e45cc8575145a2d2c68d930310b115d65cc8c070aea18e43e68755074e460e2bd8d7ca00f146480351738b7e4a32036c2f900d9108e1fc84229a8300946a0500b85fe402a866c4bf219945ae3479062a2cf1a3c8cc429581760a52431c51910c54586202918c9efb1a1c7be446f8976459a0bdc05708dd04de0bd8136a2ab02e477444998ca212628a9c4bf1c8d439e18f90e687cf185c1f351518c2e48e22cfc64f0b3d0a2e0f9828a9e9b0bec7a644438b72110a2f5c6190bd52f063278bc0a27b184c8a851238c2e493a88fc5b92545152e311854aa23b18bc8f34d4180263502798c4c11e6116f60788c3289a716f426947af8c321eba387c5c10e1d406e2e0901a8513100c1444b858b722e1288cc4e12505444625e926ea21f0d241a9846aa21b07240e681a1106d2f56309861917a93b3e2568ece8e7b00fc39e5107807a44161a5837689f712fc240868b09f509f613e81e891ab0dac46a4e498c26127243dc6130f6e18dc3cb85e710f53786916887a893b10e43e0928f0efa3bfc24e476d8f2a184c43d85bf0bda1e32368d20f0c751afe0c48e488957183430292fb09563782219c62910a907e62198982817f15dc0eb81f8806b10dc311863925721f1c3e287cf0ec61db43c5919f213211ec05f84e9006a059c07280b30d7e1b42880c6370c6a17b449550e1878245541df50df888a1d22866c48108cd42c625f8481215b172c06384669bbb1a3c26082ff23463772855c36f08c942962418140a13f045c4b35089898214124a3c0db128d41b6284835ca0c712fc854505da54e453a82cc65b0cb216cc2d886090cda12ba81ed035014e13843ff503589be174c914423580d2416411a5029837206ec5ef50078ba23b9c2da85c5126d336e30a861719b53ffe28c851d04353fe602d91049fdb26ec0c6459ba4fe46820b8c3c502e2166a0fec62d03f93fa630b916a9fab06f47e04fd18ca20a9c3dc4fc18c321ef432a87990e42249a7b9c5c103821e5438c8927924e14d27adc4c302c6056417d8fda805b3d6c7e08f251ee63fb47f883db00593f1e1db84288bf3142431385f896730a8c59c4f818ab609fa7bec63109b6175c33d4f758ade18843894135825e04d40bf84ae9edb06341c94f5984fa1b227abcb9d17272e4c1b58b949ea718c433f4f47a23a19fa78cd07107723c2620283ce9dff0f641ee87ca9deb028c8e74eef82be00e40ae4cf5807e00ec0b04ce78f6e17b429947db80721f6a667c03900f5309e0c6839697334be468c4b11984e16ca2bacccf1622339c5cc85c3183915c667a85710af615d46cb45718ae23672755c4d91a5d3a9e0de8edf057939e67398e7903da39d274ac2e90e753a462e2820b05f2095a549c61920d907be77781ef1ce63a542738e9083df2a4c0f78eab09ce3a9a777ceef1d06139c77a416f86d605ba77ec36b1cc53bde2f6905c9dd717a42f2916a9dc30c040ae4edf90a214da379c6f31d7d3b7668c85bf1af93b3e0bf81b49bbb1a3c17f83389907320c76e4ddb9bb637748b948958b760f1444a88289d5f08c488c82b69d5b42049724ea3886e0dac22a4e9f8b8a082c2d9420185f618741004b3b8c9e185c59d4cfd85fe0cea3dfc65b0f7d33d667a8cfd1a053a6e05b8239238d3a5e168864302193a2e0cf91b69caf09bc72b434187ea0e7c1a0439586920e52732c5c504b1262605d8e64901316ac40442158436262410a4e898cea16a43074e858cf6180c2d64e6584ea441a001c0030711397e8ea821a9caf08dc14c43d789520b2c1eb4181830204026f7d1790715155e2ab8dee872b0eac1ca4e4b860201d40b14e4388ce05048c94c839daa0e7c776479f8c9a320a1fdc8e30f3e14241fd4c0b85f2302a181c3030cd534be25e8d2e9beb10f409f4c838c9e19446414dcf807203da6dfc04101ed36e620a839a9b6b186c1688dc48e2b186c1688e1a80171c54001800b071133767658e9d03de3a2a628c48f0c89302e848817d05d92f867b98fd505823fa2549c1ef1ce9035606a812e90a7214c6058be118163a2252dca5b253e2a4a605c85303e607bc74d4be183e23a12119c5c304652f5e2df926c969f0e9481e42f580ca018c03082f105ea19a430684b4969b038485c4b45a0a642b482747f19c961fc25a0c05f00c61f8a09fc3c50b7604fc24e4b298c1216ca593c56d15df12446d645798b8a15e2570c06907dd000617e82f70001025604b809500020c8a56ace990b2e3aba560c06300c2273a527c06300c244424e7c2f705e122e631885191171271e14d824e83ef07dc15d49bb8052009c15849b98b76193430c843d078a1ebc3d4859a936319342dd878c8fdb16e43f6499d8c62) (ReplayFast.packedGroup 6 0x6400788b3112e220c45090530f8e1f3c3b1878b23fe227484784c9070a04ec01a4019813e023402984871272118c728400f91be26d4027801912f626a400787170e3e42bc3b4878b0036036c4aa810d24d636bc26491a4803747fc4bd400f813a006446f8037013e026c007872b0036241a007c019001e0274472897b003a1e1c3b7872508c20a8497889a908721fbc46f80370cb626d4192809f0136013c02380db021a49ac271862b09920e1433f92fb08f611e427480b30662241c07d83f503aa0a3475e401d803225544d4864f12f6237c91d89b5009e1d8c3bb801d01b604349358daf209a132477f401d8ec6467c4c9401991be118432d866124760064028401b89c64bea00cc037013a007400c801b098e19fc97d844f118e0c1415886390c1e1f1c28382d90c9e22d4151849885b323344ae897d11f210dc7e840519346027423088df098a003c01b86610cd2196c332809f0136014400e80190036193c271844f118e19fc97d8639060a0cc415887c71de232f4307872d0212141c8db8db1116a0a8c16c91c111a122d647888b511ea10dc1ac400f88c2003c04e809b009e3e2c0859065090e036c934481b886e038493e400fa4da121c04e88c70c721f1c3b1804f001e042c83284bd01b6496444b89a711e11d564ab889d24c6206a230c8df12d227644a7804f090e3d442c3925f13a2043400e809f24be0f4404e8689006e187404d801901b603c4230917309c61d5418c867d0aae0a7c45690b90bca193472089d6a2e7027400c801b25f648a415885569ea3237c4a78487013e02340298e5092d3253c46f896893b3253c46f856d12d3121c90c48c39186225c7a581bd12d127060f68dbc801f013c00c800f1ea125d673d8ec909ce3b1a210c4210d29253e4ec88df118e18e43e3809f011a014c00e800f085e0dec1dd856d12ea27048b9894ea4d322cc4bd899302ea241a187c5c50b5d075615381d5061e0b1246fd26911bd49be3278636a4d3123449c80db13b249a43e38719108a22b2934c6250c6a15f44e05259a3fe49a28bfc4bb22fd3cb61838f2d209d37960ae8de502b13d6e2c38852813b027449a49c98c9e1eda48dc0f1021905de2438f5b0281027604e828311be044448d8051009e003c00d926f02ee160c74b81cd01b622b442e89c90542211473c862903ae1c5c1939258a4df49bc6d68176a4df044424882d0813b044404e808d05360b442488ebaa4d712444c948d58d0e4d62355c5bf11a905de168811182ee49bc088895713061f1c38c804f0216036c44b88451185044649a804f090e04420bbc17724d61aac4595275860e0caa355c6ab24d62272355c43713061f1c3b186ab08ad49ae027926b01b6042a937c17713b149ae0bb926aa4db013c088526ba43e264c8cf876b0e4221144725269a33e25f20bbc1771269497e029805123d31464825c5d12449411e10882f2a08701049a546018b8a082c8bb82f10c02182c335866f03b93d762228f5c918f188c31288c6a077137c0cd4fe38c42189453b46a98b5a16cc13d86a88f1309e43c44fcf98be107c6364fb59fbe190c7f14f618ae6412a61ec4c308d924ce30e8c3d08c21cf242ac30710aa47a46b5492f925e24ca7abcfcf1f6a04ec7b04f11a50a368a730cf57176e0d8c5d6474d897212fc22745818e9a2bd467c858115911d36681874d15a52d3e914832280170e845a74007a076410c1cf90468007002c00380028b9b015c02e8f1087f312a42078e6084c30fe413085cca4b70be4176524f9b3235a46be88291a4d49366cc8d7d1a9a4cac6935241850e2d7291fc47f097e11b291cd05108d5207e1b5881ea1f7013420190faa45b48b42715231889a48c2919c4c11dc148c6225802aa45f314c6668307192148b6343867ca41f1a1c27f52079d3e10440ee520180760732733c08f0122135c19186809cab44d46a64c958b7e3252131cc9d1432062467841ff8332098c0ff416582ca399c0b38e54a3f7171429082090b5d47ae17c820b0fc54456031911481ab05f417380d4a3cf147c29080ea91a3234431a51cf86322f8617b82ec805b2f840164f778092012c7bb51c78a3e0f342da4137826e05628dbc15902c612f47a74137930a04da35bc05b04b61ada891d1230571468e33286590a094666344831919f946362e085bf1655462e1808a3ca2e33db42b550f78e46200285dcf8323fd3e36327865116f9031618380c5100122f630a88bc84bf211485d8b4a80df097c03790f721f9268630989a09bc3131c82b4d798ba23b9a43dc57b0b7e21ea6b5c6210aee18d2351c57b0d464a6268dc50d06b9043e168810e9973017c12747298cd219742038728980f009c00b80f697ab31b42df8c88961b045c586872a83b7076c2764b99a12e36fa4e2c9c523fd1f7e32883070fbd0fee31083fa96970c1c2764a2d8546110e0de84429453062477d498fa2e21b5a44accc70b72332a42cca3517be35349318d9c8f13181c3b9c6010c1a397a3b8c0d103011d4e2e882ca81330ab404c860d00a603ac985875308d11d5609a84b48ea70abc04c804106e20e4c05185758202043204cc053090e0e4c977841301320054303922910b21a0a1d3c43d25b620a204cc57500a6121c1c9809901d61cd4209839725de122424186070c1a0dfc9148683120a216432c865b0cba))) (q (q (ReplayFast.packedGroup 6 0x2dc8e782990c0e118247ad1670c0213743f7428d89ae0a32300c4c10c0123c677d934f24c11bde0dd8fbf050e1e7437b8f60801f003c49948e5801e48e246fc00f22291cf6007873c81d7003c07548cd801e3772463c00f2079230e00790f483bf003c0ef48b5801e2622459c00f12451ffe00787fe8dd3003c37442bf801e0afa456c00f264d2286007917c913b003c85e4897801e3d32441c00f19d121760078bcc862b003c18a4833801e325a413c00f17b1206e007930a9023003c8dd47ef801e450a053c00f014d109600784248057003c01547c3801e41423aac08103b91bee26481f88d6b16fc66a46018d0e14122f4c4d707ee2dac25945df9ba212ca23dc00f1db6262400e44018a8e21f2107c20f19bd0fce8ed85e9257d083e67c8cdb0006335410787b70eca3a8c672434b801e18c47be87fe868b0dac35585e70bd21e6c731433f837a1424150928124250bae247827685c714c4296921a85b3003c768831d22fa0cf2158c437223d09b645c886320e2401a132c2fd0679096e28c85d10b69089631885d125fa35e2111c0b90859083e2df8cf883ab0be430041cf84164aec74f412b9ec64482001c00305b1026e17d89d48007000c66f809b025505ce2f780e108f5026e0018cdf0562026c5d182fb097a04a43008ce5163633e466a8c1324e63e0c751412b8be217bc50c8ba301c247e2079cce1125a33ea063c00f2462089401540a98972135c3048603095e169c262409993e644442d2916c80070ac422284bb000611ac1ad91fd0c3a075404d80a9018e02640b980f3039e083c1bb834b19f23b9423784b50256285c26381151936334c82b91912559083e58a812b162d073e00786310a32174430782ad055e4c2c5e691c705d612d2079c09b0562187425d8445000611ac054809902e6461c24480f3163905ce2e2820b22ca441482c40f38562000c8c38489174a0ac40019187091233ec22284bb08d60d6c2f886530bda1f0a04cc0a90562000c8c38489088a12ec235809b254e00f4748809919ae2e9467d8b1d0382377c0348a1b05f604a485040998562111425d800308d600f404d80a9254e3a443298099162a2e7454c85ea81330ac405484450976000c235835b01e604ac5cf8519013104ae32985ed11c615bc495409981e6026c15880170152000c22284bb08d60d6c8fe861d0ca617b4318860f01322d8445c90530ada24aa079c2b1088a12ec001846b007a026c05492a71d22194c60e8b1a818f02a400182b1088a3c4c8c38489097611ac04d865319e633b406392a7007a2e6c7488c1d1625031e00182b1088a3c4c606800f00060ac42228f1319da461c2448cf3015212ec235835b23fa187404d86530bbe414c72e87c70f9233bc3ca8ce70c6214642b6860f1172443c98540a980060ac48c384890c9a340467189830c9a33dc15884450976000c235835b0ca6177c3e387c90f2a3c4467340038562026c00182d9001e18b434284890976111432291fd0c3a479c959860f096a0b9c1a289628103003c37d40038562000c25d84d70d0e42a2001c0db056212ec222825b0152000c04084b48153003c15891fd01b6096c8f384bb088a026c33380a9096a0b8c2d940a9801e026c15891fd01b6096c8f380f3088a18741e680eb2616267430782b120e64acc2b881091d95020600782b123fa036c12d91e701e6026c0958129088a1874326800308de3a7c26f820f0c1e0ab417382eb018e41642da842908c2174404081cf0ae2161405381e51bda38ac6fe8e071bce388471480a91eee05cc1f9819504ca088c7fc420f801e0ac4001846f09be47f48f380f3013604ac09686070c6219dc33980c707320bb42d6820f042207ac0a290730ae2029c0158e2f1c0638846f68e2701520cfc13681730a9243ea001c00f056247f4079809b079a03ac985821105da000c08492b284b719343298be5237a3402001c75501360c8418282b10bca194c70b8d03227a18e43a287210f8e0ca419587630fde206c70c8003092612e48419257020237a412d84751c261cd435a844b095d096e6048b97142a11f466c40039c3205ac058809b06420ac40ea84bb24ae066c2378101235e1cd46f48e051c26204412d84010005206e3aa83050ca644f43a2832b0562075426b82629023386423784750e6a384a3f7c09b0be217bc77280db0572115c0788b948eab075464e40e78ba2039a262c4d72369126677e91c51d4511ee22b90c120ad11e60c48df288c30c7c2ea867c868b17442c441d58c9e33ac04d9065059e340c00781d509c2137c04d831915820bdc3448653227a1c8419d917d18262e8c9a88a9a85b3193467f41d581360ac4146809b06321a2491e86811ea6472492991b305ee422c0f581d5092638b470f8e011c4a37ac23a82c118110ac63278cea851b4bec30284b906890756865846e82231744482409f89ae483a04ec5c50cd5026e3288c5e811b43242774053801e45b48ba82072461014628c85d10b5e1964482404f8c9e41a2007c09d001e0b3c08840478bca17bc8f0403783663d2a007c00f10b900d62df89c8803b1a3c17f833c801f003c49a401b8836427200cc5bb1fa5003e230800f097612f400c88e5116625ec419881b132500664638755118618e43e38763086e1154456926310220dac413400f91be027423089b5064a) (ReplayFast.packedGroup 6 0x39277dc1811def1ec433f4ef1887a384a62fcfd926250b1e4858ef118bd03ee18680fb058d3bc632685b926253bae1ad917e9dc3135c9154ebd8cba0bec4954e638c4a193431b4b53958e4b945a94cd999b2352a728cd4b156239360de92709c8b0a1c59f4e4384ae48dc12c4ad7a53e296c0dd8ad69c0f49cc7034a21944228ca717c90b1af60d1468b4e2d8b76307a715c075014d0e5e1cb835308c9136625c84d88a9f1a1c2a74e298c324812713c2ff02b925a618c896880a720640294bdd85fa2f7242ac62110a90f5e2f283d686af103c1ab4e258d1e4222175c4c105d5073e17c81ce9a83009c6a045cd80b217323c4c2e50f11247e30c891e845f18641174e218ca2427a70fc64d23d92c4658885ae99cf185467341938096064a2eec5dd1dd531463458c509c33028487343e786c60f9a0b8c5bb02e117e630a85f887af194c77b435786ae0f5a70bcfdb1c85262e2e2898a9c271864940464b8ca2192a456d30d1159381e7968c869ab30d8c99f8daf1ab124d630289349443242c50e86ab14413816485879f2625380e3ee8dfd80820dea630c36906ca3182617c6130f6e18dc3cb85e70c4618942998c2e9beb1a246f9c3190f2537b62608fdd01921af2645cc8b0ade32226f5c0f109863b8262fcc5f17bd2c6e0478b1a9bd3196432e82509bcf019c1f74ddd81e21512485cddd1215379606d86c69bbb37743268ddf9e42099a485c90b157129ce3128a729bbb36642be8ace9b63123434785049a030384326851491af10dc46b4cff89da2dfa67dc68906323d4a67cc64d1b3133de3e58bda99e7457419d4c4b989629ea678cc490afa29ea677c40908162d3a676d2e318912bc6578845499d70a8422d4ce98c4618946174c4b8aee312a672cf5d21212fd61508bf499c7121c2338487215603aa670c6250c42311266fd07d24e22fca66dcc7f099231e21c7c3bf07820e3c1bd4cd98b7e3422087c0db021d2a2e328864d15152dbe3128b6e986318846184cd78722138a66ac487231d334e15080e106d6448a5c5cb8b184930c631186251861116e070845a997b3d2c53d4c9d8cce468c6618ee2993706e47a54c9988820dd264bc5ef08a9317e312864d1e3a492a60ec1090671304e21e8e4495f319443268af8981b36e4747867a981302dc6674bd991420bf419d403b807600fc0b14bcd9956170c5844ba589821a3c8514b9f97622f941e28bd2810b024404244d989b214025cec5bb17c92e6e0c48c98972f03847f4483386de20ca5cac50b1be92dae25c866a96c3004c03e49d78ca2275a58ec2ff25e52c6e17f84bd02462c5e777807d0d792c5607e85b0930b0bfc4c24b13807a058a28ec61d0c1d146e28e86090a3603ac23345658aca158c209917a961f09449008254906320c423349d9888a276254cc4071ed9286e0c280a682ef03c40bb42358b8608d250cc48d0d0e153c212c4250a09027e25c809e89ab1a1c26084d4942f13742124a158d0e130424684d58c02153c21243c789aa12bc76d83c7079649424f9c5d90bae029a4ecc61d20b9275e3268c8693a318cc42c46ef85f21bba4dac2a125cd26a606d86ba934f10e4587872a93470f342d6499d8d1e33f2466c805119a459a478c61523e5239628b88e48eeb1874911454f89ba13fa131c7750945083e107826303fa153a3c9c8210cf91ad63c987a50b39098e131854f1b5a15b40018cf917462a6c35a8fd488d712fc04f4263993a083c67c854f0d6a120423586150006267413188f119e126762358a189243466418c8ac1133a1af447cc121114111ae490846b05fe083c261861d0d1219ac4d185c725e623e48cc49a388d6248417f820f09861874344866b25e62676124919887b7393419c43d9933a268c1ed83d91e65268e81183e31e69267679b902b07be40924b4c0951139205626e85db0d0111ae107892108d60bfc261861d0d1219ac2e380f105fe130c30e86890cd6058c40a86050c061aec454803d220e475c14e809119fa084c33a85b4902b130c17f815d0d122054222844912d1205626182ff02c64c2430e86bb1152145c01e8081102911ae10780f108d525a67a7873b0cfd11ae49082ff041e130c30e86890cd611ac30286bb1dc2058c03b8249220e0ddc19d80270cee11bc7a7446b92420bfc10784c30c3a11ac22286bb02c601dc4b4446b92420bfc10784c30c3a1a243358ee102c6092419d831d1e9e3f6c013846a9327434c35e498989b613744bec31b104d255e26e88a09243083c4ab854f0d0a08042db800319f218544908b1b18261edc85392731745248610789570a9e1a1467c861519ca08042db80030b8a33fc5d1850b0f6e248460984350f5d1ace98480a70d6618024bdce4b014d10ee2618129087640ec0ea91f492bb03c42618687090613fc2828e4b09b610b24abc20f0986153c244892101e24b4c6d6844706b615b44ab8b1b18be33e45d185c103822ce24abc30112ba1cec4ab496988820dda4aec62d0d0a48f44968f468a9f153c67c4957a0860dda2a7cd030006153c35a92be92ab1744830446b81e2130c23583010b7a00f41bb494fa29a094249cc9bb1ed924d6304860d22e124ce43e80a701723b8a496c17d02b924ae2618f31214a03c42418c3d0a0a13fc01e873b1bc9248e18c868925f64d6c33e49078c0e473a47cc6891d36)) (q (ReplayFast.packedGroup 6 0x83a028c05107f2096a78fc0a307a13c6e04286ce9dfb102c20486809de727c4553806914a93bae9208ccc9dab15b443187ba9b73162c7794d8b86a2362a6c9cabf1572423c56146b58d6a3afa605cc0b0261362e6dc85b09acb41c47848d4783c20eec1074cd799ae2a32691c5d50ba6029a66bccd914e62232158cd471b16364c6b28d2305610e4631885d1022219f41c891568597136c3018677133a3a6c14e80170595158631889050cfa15840c28cd69d871e3439288009d5714642e286310ba234f46bc90710ad531366268ac89d5306ec9234ea58d120c6c8b44e819d0610cc7404e839a5616fc6cb4d3d8ba2069c4808d3c9d0335bc6244e6995e6170c60f44a58c6217142e884a51af1397e34486310b8a17446bc81110cfa103c18e84e2894b12948464a738c4629ca1c8c5d10a320e442079007244939462df8d0a9adf16fc60f4c4d8b7e2a9261bcd6f186e189c6264d6f8c5218ac6b74c6f94a6170c5524c658c6a18dc3e3864f0bda1944687879518de3bf46324e2f8f863c4a252c4a52451381e18e812e902b1a2405080a3063a2052691cd4706d6348a598c163166205726e6c6870ba2240408888d5040a37325a1cd3d10c513365a190e081e713340794cf399e634c26efc3c50b3d3166327865118b1373626e8322991f19443268c8e83a341840e8867c9a6712f43028ff50c060c5c26b8c2d018e16940d842138426406405080a50baa48b434145a38b4634ca6bdc37122fd35de2d785b10a3e0f3a6b3c13302fa05fc33f4d2f89c234ba6b0c3c91abb174c2d64d4b931600e47484d219b1216fc69043098ce60c242d643bd877a358410749a395f2018c04089a30055350e1ad8f549a2f179c68b4d3d8a321744318893700a216bc7ac92fc9917193c32885e51a1e31bc64586ab18c934ce2cc867c966300f459842a7854e0c1c78d49138c2a244a694ceab014d3496176817d05e5332e6658b5c8e531ca41cc4d078bca4402598c16300fa023c8694b1f825212f422583cd096921c66838d9c80171ef48c291db0f3221c2003c00b000d0e8e59885bf0b822c7a005c00b20720e8c81b4d1f81463e2a683c5bf1a61261e4c38250899b133468f8d4e96632cc42e18d06921f243c6ab4d1f86c60da469444cd86ca0da46864047808e133268bc6152489343e327865118fd34266a691ff1af933ce1b58d5699b346345aa85c31a4d332e2e08d9c98eb093c12c85c51cbd30be1b28369163d2fb61b98ad497d72b0c20f8aa497831efc8db833a874b3b5477683a51de52d4e20a9228968f2274679439f873e083a465c4bf11952cd609e8e6884f709ec1094af98b5e16c4032808095ab078410741e383c643bc19d4a2b9e3e3aa2510cc310c6d09362e3824c8a2708dc2894a1d831a42147b649f795aa3a924a6c40909fd252e05d8dcc873f3b0c1cf8ec68b2f40bc81585972021235e37291c924f117a625c85e88eb7107c698439f873e3b022eece83242a3a02299c027025d14a651a81171af913362ee8636858f3bac21d40e581ca0b1c627436197da2fcc1a28bea858f03943268e2d12164c4a072c6251996242c31a87c70e3203941638be5054224ec72080db06c213342948a3308fa352c24184bf0c8e11b41fe835b24ce30ba294c2a11216189472080db0c6a1f1c38c861311b627dc23e8b35090612fc3238f1308da1d6c21a835b0f7214a461744cd899a0a8448586251c82036c31a87c70e321f247728b531216184c46d8b4724ce27221b0c2c701ca2f946659267099a007c1b044cda4ce242c49d86250c6a1f443a287c70e5a1c64703890b15f24c5a21dc7c70f921e54673442180c6017c8f843859c9a27b21b6c651262d039607282c706da189448586350f8e1c645f28a2108fa39421b6c36d0c4a242c31a87c70e320b1c5f2884501b6120c25f864708da0d6c312890b0c6a1f1c3ca87c91e42242c6178ce707f90db607282c719963c841b0c625121618d43e3871917ca211449d80330f8a1c8c15082c90fa21d143e7878b0f2a1f241b08a21054a11f44b88d431a9634cc0c490bf19ce06dc07d84eb09de0c2c266836d1a110d86312890b0c6a1f1c38c8be5108a036c3e7878b0f2a1f241b08a1d1a3e3494687818919ce0e141ad917f1a2d0d86312890b0c6a1f2430989c90f8e1c645f2884501b61f3c3c58795262e17b41b0842122fe461c1ad84870a66083c5cd8d868843189448586350f8e1c6415293170f92184c4e48845127600cc3e2872305420b243e887450f9e1e2c3ca8d5d1aee35ec4cf80fb031242fc82b8ce7036e13bc18584cd06db0d7c2104361946628ac7758ce6855317cc22c40e58876189448586350f8e1d8c09c82c70c2631d44a68d251a1e252c21b909906da0d845e086530a4e235c07282a90f712f06312890b0c6a1f1c3b1919f01b62f9469292e3178219447178ee518d531d621d8625121618d43e38763058e1aac6b3919f01b6377c4eb8ee507f910ee163843b1a6633645f28625121618d43e38719108a099c06d86511a7a3b9463a443b858e34b479080f10c4a242c31a87c70f2a1f2498b85ed0876339c3fd8f2c8877275c21d83fc9e5b0d6c788d2f5041d332e1638cca9dff062493a46c180c6017c12b42ab98ce31e463f8cdb10510aa615582a90d8103963b186250c2610dc8cf87b90556) (ReplayFast.packedGroup 6 0x4c7a742cb85fe1a2467e867d0d0244bc89c85fb09c621d44c982cb062d001e21d82c70d12001c2e38775201e17ec26285a3803e335c66c8881110e415a269cd7904b6197c2d144cd8b0e40aa003c43b058e001c266831919b20bfc26986770b6a290c82b45b5897a2352269c319012a12f417f8689022248a4093827d0c0a181c2fd8603095e403c2d283cb036225a4063807101de058a266c319060a10ec5ef8ce90c6a1f1c38c872d2486036c25e82ff02ba04541c58c88800f18cc21d82c709a61a2467e9139239a1a2433e86310b0e180c3408ed30b6a03c408484cd0dca001a2dac4bd05fe26140ae8e9b1d9e16d2269c4bd16360bfc344880509ae13140888681024e181430385fb04fa0c6c1e38d3301de24ca1b6c9af24ce26e4536836d09a62ac24dcd267110d26be3cf926717ca428c7548a6314ca29747248a5e91ab187422290df206e37ea440c01f24ce2352281d265245110ee344863312161e4476a86310ba214640d3867d00a216bc32f888887af3c844ab8bd50ba206f41518f751d050b1e16383d7189a140c21d881593721944546443b989a29a417e8689063242ac21d8a790c9a26e221dcc4d0c4a18d43e388150c4a26bc98b843b01b6193c326835b15792056309933b1561140e53389eb14ea498c98b8aaf0ca219345448d4b158d0f5e1638503102a22040de83d7151635bc7e04a8b858e140c40a8881037a24ea440cb73058e140c40a8a8b11022e044ab9316951722041638503102a0bf434493190b8a255c30986350f8e2a2c7a888411f1a18da545c6130f8e0d145b548818d120b1c17e831921563c842818815110e0b1c34482fd063242ac5f2864d18bd205640a88811e4223564eb88d491030bf45ef881520ba1a242e288411a1e220446acce90c6d220617e86890b8a2f7c40a905d108234845ea8edd0a52423c6b4481585fa1a2418c90ab1e4231247318d988a070b1c2818c4d102a220446a8a8b137329cc31b48d5989a205444082fd0d1217144658a730c66319446a84d70222161a440ca6905fa1a2418c8ac1051a42ac86085c9157e29ec5528ab9159e142c4dc4815989a299c53a90bd0c4a223454445039102140c40a89490c6a1f1c0de871920fa2f5444348159102255c281881517023d825b5cf8716ed2056319888112ae205428182c705fa1a242e288cb0ba2161c98c88d492af16fc5d84815858e140c98c88151e422e0431b48158ce60c1417e86890b8a232c8fd90ef102a18c47738519209613148384815a63218d43e287230c66161c40a88d58c6e31946d48b6a902b3a045ea467391aa125c8604503858e0bf43448633063242148558291102a255c2c388210bb63ad4339841522d6140c5f6495786322b044ab4881858e2f7c85e8ce90c6a1f1c44088cb1e42275c31b48818e32184c72a8f871101430617e86890d02136c26e88a1067542f617e868906324214560828d102a17248558d27189235a46be8d99137214346cb89579efa255c67d50ab841601b4845481586322b0434486ef11aa1a0440a84db11410b1e7a68cd92156221c46d8a41148e18944d783450c6a293406d82c7149142ae8558a68a1472b641a28ada9487428c46d836d94860db452050ab95ca42a60dd8d16a147336484fc8871e9929667f1888d14b129b615082a314d9293646d86370c9e293256fcd170c6e06ec3278ade956f31bc55b4f4d99d22b245ef8cd91e9a2d52844d3170fd2192a842c31905ee1a2419d4ab79512194431b8623156d31ce2e888d4910328344408c729743142c2dc8ba0a0d306f43254d719b2235c48478d80862b17140568e912016017c03b88f9062a481c3058081024a45da694c80509820f1c6944d4b8416262c7968d4b0026005c8bf90610c16302c8bb50619d3e481c1e7505d946a498c6a64e5597aa395451a48cb8c3a232a558caa3068a2ac282ccd2d068a354a47cc20b039e273c377841111f1415e5d883451779232e2e288ca9a2f0f5c68b8636a0a32ebc1b58bb8967b2cf45aa485190a23cf281ec36b176140ee1b5853aa06f11045898376a05f09f47ad502b84fa3372811c853034e079c13f827d002a009467e865915f1404e4dd86f0a023018403284b2a01f0bfc4ea4a9b97d62a6a803c1b91fbd011603b80449ce31a1c33d8e7110f92c4e0778b12929b25342824b418ec62d02714c4371c5111fe23f84249bdb130c07a8162963b130c58e4b6196c2264a58bc4c105fe2c5a4c9c4c11bda264a7f4c2ff01e22f027e9c2fb062d3e0e5598acf154a2afc21c931c910708444414f639ec627245e94b9f8602056411c833a90eb2e9443a8f82920f2ef45cf8bd308724c3a43ac8050982466450c887504de241a7c1c4c10d1e0bfc18c91990e8e30747ee8e9b016e473c14c860710e91dd634487749ec72b942e18bb09103038444090130c693d8698c86369ea33e1c5bc49b193622f927a6c6350f8e1c6497885f10c6d2af68bf8abc9e6b2f947318b729623082c5884f3389ba029a798c66904b13cb64c5803d1d213bae2f2900e992f0ed42494b41992e1e324e3c0bd09e60ef22c5c20916210fe67758ad28443194463b421380be28ac110819c812f022c04b829b16810836031805f0116025c4e340fd8c12174413680510b1e24dc1098391244a083432c907101f9001e1b9858b000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb2255c365167111ee63e917f18e111de2df887b06ca341a023c0e1008d11be4ab8bde87e30da423b43d79dd20ee21e4c5c10b7e2b621dec9a10bca17c4720436d838201a4792435797724144368433f8d0e442a19ac57320d90b6628f8d60858f1a3c26c41e18c120d5a0d7c4c10d6505ae30a89188117022c5ec40fd8cca248206cc617103d031e40288f4817f186419f40b3a022031a04ac6871ccd01ae28c8752805f30bc72e402d8a664942003c43b058e001c016802f012a0a4c03585d10bae06ba035c007005a0c6404a802f06620a4c18e84971a4601aa04ac02d005e19d418c831b000e10ec16382ff0d1222ac04a85d7113a0b64805807501fa0db432f8985049e31d406d8109034e10d421d863b14561f1c7b28ab2812b00b4017843b058e001c31988ab063202541b6831d1a461e7c7908c31257d02562c38679063612f404a85db0822102c20a8c2d08de112c17f8bed07762c4c1bd402f88760b1c17f8007005a0c6405f80d90d1202cc017831d120a05ac79083c918c906be18c831d05fe2274030805f109626620b5c5c50af221b4450402f8d1210ec1638007005a0c6405f80d906620c6c18e81390c66161c13e84971fce3fec7e588a1005e01aa059c4c311ba092416d815e80d73c8421d86330b0e3874989402f87e240cc135821d0b2217140b5840f0fde104c2d8902d035e08e405985cf1e761eb4017806a82d716441f8903304d6012c8188e8502d641c420281af205a272c2e780b30669036621d82c7000e00b418c80bf063a078421d82c7000e00b418c80bf01b23c841de83c98c4a29cc98c8ce920d20d821dec43b058e001c0168319017e03647908c6483c3130c58e80f11bd601dc7a78e171fb6009c24383770d75036631988ab06320db444e80d903c2397c2c3436d85fe402c03a866510960b6e0b180c91e9d036617f88ab0d121714805877504b2227403b82db081e104c2d686090c1617f428f8081211a0dec0a98157067a036408383bc85b701dc2e287750d123a141e4837b1ac907865dd84db0bf648a205fc02d06320c6c18e800708760b1c17f86890c6612f404a8d41020202fc14981e1120a137c44e80611f990786198821d0272161c13e84971eee3f2c70d8fe71ff640cc7bf88a1201e09ac0b383f10476092480a8f3b00b600bc05590fe817f10ec16384bd005a0c6418d800705fe1a2445580bf0c62241426f889d20162f7403a865f0e7631d207ec075163902fe016827d0c6610ec163800706360c6404a8f211eb6205204ac4bd0b8a402c84691f70bf6231a016c00708760b1c3448cfd05260a4404a80bf03c200b43cf8f2108764c4a016c63308760b1c003868919fa0a4c1488095017e078407e85c9005a3d4c2eb84e30242273c6f58b9f03f6036c4a486350f8e1d8c3d38d090b3a4162016c63308760b1c003868919fa0a4c1488095017e078407e85c91e420bfc2c3827f0bb6208475a8411082e17ec929908b022a46cc0fd8239047635c46c98775211a053c3bd802d120e06f492641e18d1207841658f530bae138445981c71da50b2e2ed88210822105c14cc6051859078625e8689095604a48ba911911be273a07ec68919fa0a4440288f5091a120c07e820f0b1e0dcc45988b5082a078205fc0951e42001c21d82c70d1219f430f80bf05321e7c31b429988760b1c003868919fa02fc33e861f0c0e02545f0823b0eea18d43e387771f0610ec1638095000e02fc79093131e6a221c1fe40bf8d1219f43028681097a138426f8ff511650256003863308760b1c3448cfd05220a4c14183150b8a1dd404a85d1092e348c61886350f9a1bd414c8c8b257e31341eb8c49017e365a14ccd2f0c0a231a07eca1509ba100204ac5c50eea1a2467e82930ce619f434085fb0c0618c480785ad0b0e41c4349840f085e0eec5f6400788760b1c66c8007012a0b2c07e83191c0903f62e3877508761a2467e91df04ea44bc45a8299016e03f400f888114e621d2165c0070ba2025421d82cb1fc618d43e38a5315923dcc53442cb99b2427c66c8bdf16de2b7a07ec2ff1c4a30747ee4095800e10ec1638689163612f404a85c70eea403c2ff894105960c6c33c84af082203f42d142cb8d1210ec67e8275053202dc4c280db19b246f479a409588760b1c25e80070c66174404a830506320b2c66c8fe314b229b431a8e410f8e036c3968e2714a604547b982db15110b2e2c390230662133207ec2ff09fe11ec0848932812b174431985870baa174c58d82ff08761a2467e91df116a0a6405b8985067204248708db8800f10ec163800701fa171c3ba82cb063202542da84c706da2adc440c5c70eea1e7c66c843b10ea18941b090891e6921d666c8c648b6b001c21d82c701fa171c16586892452241443a40958c6610ec163800701fa171c1658319012a0c6c5d28a1509a7163c6eb42cb85fe1a2467e867d225e44e42fd83171cb103f6319843b058e001c16588810cee16d418c831d19b21a242719139081e03f4618902f14b2293455b40fd81fa134a440c43b058e001c1658689022248a443ac61f04fa18cc2c3831919b210ec43a8881149a2962440c43b063221d444081bd1fce0cc442948818876336456f487599b2343c31b45b58632025418d831d132616d476d8ddd142a163c13686e517d916d605c87e5162e) (ReplayFast.packedGroup 6 0x1c6402687f6916711ac83048ab8ea6331a356c6ad0e960d0429e8586912f2b5c52d8b8f03722c1a3cfcf810f3d22066638a350312362243dc4c3230e072c61e8449166121d608780e489373b14764849b1cd908de17c8689063208dc855486da2ee182c74f484792720e4a419c619135520860788ebd1dc5207e0788e468d97024436548158ab247223f7c2e723711fa6976907e8f9b0634606473d9eda2a6439e47ad95721e9e7228cb68f3f258c7ac92788f37029489846f18de249421e7c6f1079d1dee1d28c830c7e309a3aec27312c51d6e13e827f12c51d4e564828716a91cf620985008e73062427743d7882a0f5a294c5291911179e83f85e688ff12fc23f46e18a1a04fa254c4a909c51aee51d80e11aa919ce55c8673159d1ace0de924680171854005469d850e2b920ddc1bb21e2294a0ddc1bb038229a234dc6590cce0cf234cc0f51af51a4e1b48ba68ce710dc75945ef88520dcc24986728017002c2f685ef0f3614e2339c0f3207218866ca875b1a05179e8ea89868b9f11a48e583b88b6b137c05345a39d7a478a2cec64f175515e610480b28ad3081c42345638b8a4bd486f874906e218242c587c28ac301dc6f6454d80c2018c02f884b04ad152e9238be48a77018c65c42bf90660afa298c5370a761424741451f898245121fdc7190e5a0fea055c0ab0dc111ee09282f2816712f409380b2887715ac1d88562821f10ec08743c78c0a0f1a22cc12517950d5e20984150d01097e26f85d7120908fe235873c846f23e48f5410f832a001c1c48f9b0d12116411b810f0c3a130c3ba824b048e3fa211bc68905fe0c6467e8237239e422c178860702fe04a4491410f8c761f1c38c80070366043c3ca825f124d043e31d87c70f2a001c0d98ba108b21a241c4819505fe255c5f2847b23421714104823f06ae073408781111af200fc3308ecf02c111663448007032a0bfc260803b039a068c0d091cf125606541c4800709820bfc01d81cd034606848e7851e818f116414880c68a3f06cc31d8ba10f8e1e5438c847b0ad241f406d8bd51fba14ec1228c6108b21234107447b92ae2f9429d91a10b8a23ac828446b8052482a22cc80522ce267404f919913110fee395894707150c36186889687932c5c5b090d287130724003438791d6069c431438583f623aa1afc5090a950c4e2848e12861b0844456430b8ba214642b042b3870a281a152c3c5159d0a2e0d9838704bf24ec6b741f98c4a26d4001419583f215f40ca8aa483f307e400181b31276000c0d98d6f070d07e65d88195800606540d985bf0bd506568d385bf000606cc68b411f85462fd2087c4a51cbd000e0018d270006047c0ca82a5021e099a0cac25f023e000c1458195021e07e482e91bd1306036c3e791870f16121c1078b9b1b110a2e003800301ca06540878a11196a2e3c65f82671306498c3278651237a1f1c6588cbb18b6036c3ab84bb088a352c233917f160e121c1ad8d4915c106560878003000e097c0ca828b19da0a963278d7c85171a1c072863309ae04443c841958006043c0ca93170c9e35f4087825f077a036c32382b284bf000c5ef41958006312208fc0031ad1043e152800701ca170c2dd82b3021e047c0018ce9032a097c31c87c70fa21c643968745189211bc4228c89060e48845a5425f99d227f45178a05144a28344c19163168a3d2c18387c50fa2062c391874523a60ca414581fe832b000c67486350f8a1f443918745032a31246908eff17a9065667489fd145e2814506893b22c62d1418391d30316065435081ed210d043e1598007054a039408f8003097e001c319846f18922f54241846b0a9e14a4856810f04bd0b261b8846c8567000c4e842a5800e000c66341f9800628d20e1c36b08b106de309873f0e823bac3c6411f9a96336206ed12b0eba02b2026c0e1057a14c4804400381ba0134001857d000e03940db86250c6a1f1c3e887190e8a39340e181f91d2202b405b82832282047c19441f98afa2b641e490a88387184c2378b6a836f2d8c6b7888681bb0134001800717f618942be8b8723b23932026c5bf000615f4299836506d60d6c68b8887041e037402693168327039c6e640dd800e03943f48b651a962d7c3288f608007000c552400d91ce2a02001c00701ca000c2b791a7159a2ecc2e88ed5167a069c4804003832616fc0fc8387036e070c46d80070c660b440728533077a0d6c1b5836506be14ac06d82b3054a003431293170c6a193c3288da700061f1439182c901ba0c2c8bf923f15750c2e5418aad1556292434384b90b8a4592006c0db0386236c00380e514e2083c520917f247e352c755800d14ed0a964f389e322fe4c5c32789e883f3001c0c980e514de001c4f285bf11b64c5c28f8a450ca22a3c6a58a7e832716fc299835b06d60d9452b820f14be4c5c3278cd514c5047e18286ee81bb189431a87d10e8a1f1c38c86d5054a444c86e90bf0d361a64186830b0d3a43ac08f90fd21890136327905719aa2f4a006c0db036e236c00380e50c42238c48f87c70f9a1f4432786510daa1e8c3a2847b0af2062406e90dd217e064c1fd854d009a100c34d800d0e721d4418981f9071115e6500917f140511ee328864f15da308c6a5847a8a67184c88085e70bca47ca28fc5bf19a513669378baa83b3076484344cd973a)) (q (ReplayFast.packedGroup 6 0x193c4a18aa518de05aa0edc02d157e03345468a7b003a2a5418382d12336131c5348ab9087a1a1c4958ab303b60454260815d01b6269c552836b1591033600e82d10c5a31442b68a7b14d20a8455c862b005a2afc21e861b0c9e130417d87010b6e033430690a5156608644a18aa502d72b34564850906d605aa10cc01d019a18348528ab309820b4417d919b09b6131c3168c510ada0bac3b78ab9041e22c478682e7159a31cc0d7c6731591033617d801d05a2466c26d84dd098e123c1758a69005a2afc4308ab9087a18b430d868714f6130410c8a19014e06bc1078aa50172036c07780f1108a2acc75c80cd06c63cfa00ec01d06060d2e167822686072b4c16fc00314d206cc65e401d803a2334569401d9572313400e826685ab0d8c10742cb8a2a29ea00ec64f003a2afa115c22904564b7a163c61311a90a361568b0e85032f9c621424d91a2321200cc50d003103de2e888eb01ce081436440cd8e3e1da438b90af00ce127c37c811507be3be40ac40a99c9a367204fcf5f0c863d9a04cc3650b7e15fc0de83791c99025638c8e4c805b026401684d70d0e02547a981111efa18c400e84b90bd205f47a392570302492204cc4b909ae033404a8ee10bb21a1c0888f53013e3df4318801d05aa120c8418099096612bc0be91af0bfe029c7a388b5017204a416f8f69049e093204cc0952106135c34381110c6202642ff860d0de1026604a84d70d0e04447a9809f0c6200741fb817d1e8e2b7404c4095805a420c04f848d0a8e025400e80a90c0a0fdc8d99248815312e404a801d09ae1a1c33f82810646495c0809248812b420c054840b013e123c16380a9012a420c14687db0972135c00e80cd013e1a1c241848d23562e6407b8f690a8e02ec00a80030bbe20242c2857101e616841278e2306050b1e14680a9012a420c3ed84b9003a027c16a8687223222d48f5848f133102a626b801d051a02a43439279098a1a0430283f7235e0c3c4cc428d812a420c16384c508160a32163d083013e135c25c8605095e026604c9250851b0a042ed84c48133120c6034095813e420c00e84d70972026430285fb0c5a0b0c25783f7080a0534146848d058e025421642c7a10612e426b8605095e10143438675227e0b2a146c01d0d0e12e404e899881331a1c14084d70cfe007473880990d9612e426b84c52106102c34391aa805b12e426b848f241d00761a582c709ae1a1c04f9083003a00b4770868112d20c6c21380bb01720db2016c01d21060d2c14684d70d0e12e41e4808f078e044401685e8878f00741e480912106109c05c83c7013e0b1c1b6c48f0ae216140f481c90006214c1b643c989ae0d2c34384b923550f1e84182c704ea1ed200ed08309ae1a1c00e899d1ed61a0413a80bb1121007617f9083013e0d2c16384d705aa1a1c18e8969063624cc05d801c86970b1c26b828d0d0e12e405280930146420c2028efd08160f242ef42c789ae0a3434384b9140e0d2c22684af058e101484142c78972135c343828d140e0d2c22684af05aa0bf4163809d0bf60a0426288c70b560a4c84180b90fc50d2e503868705fa135c14682d5018e3b6c0918a0306360d2c49988a1003b042400e434b89720f1c67742c78972135c343828d140e113425782fd07a2009c097808f058e0d2c5a3444d8c0a1134703867e940f135c34384b907ee12cc28185ff089610444fe83d094071a1c4ce8efd114128067a982cb0d0127f617e809c93d7104c5a94085810a10bc0518cef1df927a622092b0866b0cd48ce8f5493cf1a2c31685471e8d00b60168dd093cb19fc3b8860e920324045ba489793be24bc0c488968a4b1a7c29284549163088c0af43c9969e0f24448c6051a5113be5b981d714d105e60c5817909dd1db63b68bbd17be2f1c4c187c70ec63a8c5d8476d8eda06545ef476d97be2f1c5d8876d06b60d94788476d93061f1c3e486231762184c44888b10eda2e8a458c8b121be158c7b1489197ca242c44849e38d3a29a24dcc1d71d39095603b8254936b17146ae49af8c323ab20eac4bd03a926868d0879d0e420adc2f88fc0933326844cc8f4d134226640dd89af15ca24ec57949af933226840dd85c11a2d26ae2608002934326648c481c9167a46a41688cf11342170493981c10e4237e432a49a1852e22ac8038ac893330a5c1fc81c90fce0b447ef454b9f82152a4c9d15913050b362f882cc8503135c26282811ed51c0e0f486310e051a6e3448fd687b7199c32c83db0d35262680190490a9240fa4c2d0050a864102366c2e91d0d0306060813b0d9a426a4abcd230ea9251e20f820e92834654603423fa3de08fa49cc03f229d1b26342862d24f21b2433e41d5825207522bcc5c50602096412980770af1237e40888df24590d1e8e18be8832f080c2ed41198542193c30c8e530caa1f5c85c804f068e1c8485782b7093e065c0198118924f196c7254921839e01b4865491f887a1eba15dc2bb24ba1c7c29c82a98ed20aa248cc7c10efa3042483c6191f0d13ee27d8dad102a0dcc47f49019416038461548f98916483a204c40914351fae629810f18911f9e3f387ea86db07244f88acb14aa29ac1b68aa68fcf23e43f392c315cd23fe641820e91f32b2c3f38b5691eb456c8af48d58caa4a2c31b48cd859e123c46647f7a5ca0a1c47f404d8ec6) (ReplayFast.packedGroup 6 0xa2c26c85c5032a0c04396871924e239340d9800c89b31c6443a85910ede2c945748af715b218945a2817923a63934376428b8c761f443a287c70e321dbc1458ae915b23934523428b90ea065431981d501ce0f1c145846f09b10a2e43a8195051602b610585c505f602b474880dd0d820a0c05b8077055e1a844ab83051785076608a83c310d905e6396830723a62004827817903b20ca2059c301097a15e401d80b287e315ec1f843098d322c7c094830910360bca3b7c10f0ebb18cc10e899886070c0c5ed471186924ac237dc0110df51c2e6c681d718811c0689382588de300a437846fb804217fa37cc6550c6e1c84625927126291bc62e285210de117e603185f8834b17140e681a50de308242fc46c98cca261c3328e430436024477446c78056206c45f41a39e46068c01546738b1e351a2ffc665039a1b022fcc5af181e16ca0ddc1bb16a917a654b89f103122b122b4c569003d177e02183b88bb31ab4057459b833e48020d1c1a30342302c84a43a5874a083a2c9c42911fd15362a684d08b17069c7d882508ac3186c31687cc8a9b104c74785830f65151e0dc81bd16a913d63278ef089df214493944eb837a15cc2cd44d789de2f8a0f5c5bf189106a60f581a904fa496a15dc1bd0b7e0dac15d44d5837a152a262c5190ab241c42d643a58e22435c1d244b9a61a071a22cc46b023a229219bc9b904fa3ec419b445183660b1c3b643038e56321216fc55909a249e2165c2750eb90afe429803685530c04332929c854b0a843ea884484b718bc49f4227860202720e5c5091c9a06f42b9889a829303840de82bd1d4e0aa438f41438b7e3f5208cc0c11e0601ba07dc0c103fa01ba060cad314f600ce5348de5006500de01b806f14d200cc06d8a7b0d8e2b4c0fe84b880df3134534803301b601bc8f28a8c80df00cc06d8a6900de2b3c32682ca80df29a401b89ef0066036c16f8ac3152a0624966814900ce050c08a806f14a60be410591771d220bc414f81b31b3501be01b89ef00d22a9201bcc4d14f629a401980db108a1c7c3b490a7006e2a3417d861913922afc0948ab9233e428455940378066036c53482a30ca2313485c4033806601bc113803712622b4a01bc03314f629a401b800680672ae416f8ac300de072c1138a9501822afc3278a6914f60a8409c82d30c32217c42d862b087a132401981190f1a1c9407d40c185f6130c4e6403380de089c0e585b7040200cc3428ad2806729a416f8ac314f601bc0e582d308a21bec8478f4b0d8e00cc06042278606089c0fe806e844f27bc16f8ac300de2a540c48489230e2afc55c84c9044e48f4182832b0e861e2c275422780de27bc53482df158629ec54a8489230e2afc55c843d0c56193c0c482a10c32060c4cb84e3060a19e42079261065616dc39f87770f72413428385930b5a2b3a0c1c1830219072e037825b15a6072c9678abe83970b7c561806f04b62b4c5468ab909922a943288a690c3212240e5820f083e31343e541cb80de31345649187157e2a94546865114d21864430864b0f7a06ec3ac845913de0fdc18081cb187a30cc15f860906b6019c11382a507d9116662682df151a1944534861915861f5c85783431571096e546865114d229ec62692e280df2acc0378ad314f6414c3e38aa5159231341b5825a80df01bc55984911b5a2b242b68583159a14245528499157101be5598a69157201bc4f780e108b112e653489ef1566038455c8459a33e1dac3908a69108a29ea037c06f152a2ae455982df041e0b3c5528beb06c64cfc3b38759189a379c7f0406f95662ae421b82df1586083c53484b9157e01bc4f78ee5151a19445528c4d268501be0c480e108b2467c3b587450db61c84196832b242e01bc15e44b985be2b0c1078ab9156613249aa8aa488c342ec422445997360d8c79c42df803a2b4c06682de889b17fc49a4255860209521fbc3010ac105b617d845882d7028c0b5408b8d1e022a08dc16d02350f7e261881e87930c042a643c7986230da1bcc76d17d10db60be87ee8613018c441425b8c2e2d02109c0630425089e2e2858a8433180c18441db85fe2f020d7c5c5162105ae0528cee81f718ac07d408b811e022a00ecab914d2123c0168abf14f606bc55984bf0a9e42c40b5848f097e483c2638a7b0c5600b455f843d0542186406689ef0c9e007438e87170e421c2c857869f25960f0c0ed8ac90a162b3c0c9825b14a607ec5eb8aa483b700b455f843d0c9e2b342fc8ac8835f29ec53480cd13de11f407090ba82d7433c42240cd819a06bc0b58ad314d225240168abf0c9e1a1c260924b0b6e123428f84ff1c2a31bc18084f4835f083c0d78ad31292076c55986390f8e2ae43b1933f1549076e00e81af15a62524309802d157e1a1c31c87c903b616dc4e441db91ba26620d7c0cd044d05ae24587d8819b03343bb8a7b10c200741688ab90c5600b455f843d0c5a1a1c260816b0916250c47c84d5159a131c5648aa50c2a14244148fd1159e1184546416b89820074168816b019a1c6453d8a69108a466c175848f01b6136c99188b082d7033438c8a7b0602294c53492731591033653d801d05a22ae4315802d157e10f4316861b0d0e1dbc5348c510542466c2b684c709b60334495879f1566076c180816b041e211c7868acd23d206ba0b5c02d157e))) (q (q (ReplayFast.packedGroup 6 0x16640d68e951e8a21dc3e689f51e820a5c78084751e5e1e9c42640538c36017402b805b00a6052c0a681b503be3cac2e6923d24f242d47a7836d004a035c744821a83bf4c7c0da814b00a6186c0ef817b0c5a48f41b683ce83bf05340a585e324f206d60a6814b00a6016402b805b036a05fc0c285cd1e0e178c4b141b58296053402981b50c5a186c2e690d323721cec012860f09c6015c02e805b1e56029420b84131ffe077c4e5414d80a6015c02e814d00b63cac103820b0b9a1b34090814b132d05360f2820b029605320f2c14b00a605ec12181e5029b05344a8424386da4c7c30d862d079d079674886ef12b622ca0efcecd03ca3c9a0a5c3010137186c342809a80a70c0430d868500a6026e0a289d480a7014c342814b0602186c02c805d00b6026c0ef84c311ba027412193211f41077e02c805b0612077c4a288fb192a228a0efc05900ba193c0ef90748613016402d893d11e6325444c41df8c2a1df40ef92d51125077e3bf87330efa18548a492d511dd026e029868500b2017447e899b114e45240a2873111ba1df483a896a80a7015430d814b0d0a014c180807700ea0b8c02c805d00b63c840ef899b0b3e26f2029c07500ee0c0425e91190136014c12184df05e20c7c05341df80aa0c0403b807505c61a1402c805d00b64c847d0824311ba077a171d17704160abc178832112ad077e30a805900ba016c79093211be21f5c87290af12e241d44cf415591d24524445414b8d0a052a0a6c05900ba016c4e989a50b76167a0a5c1530602186c066c1450cd50026004830103bd0026175814d019a109c24584c10d1613fc004815502960b8c256805700b60f4c2d28e3685c7017402b8e3c82ab122c21380090cce3b8c3f2801309821a2c27f817f0ae90536066848b09821a2c61f82e309fe05540a6817f236204320aac4c10d16122c27f82fb12860c240aa87e500261ec408643099396016402b805b1e0e173449b8f6f1e0a3c5c2a485411e1e0ebc78a42e3898209da066c0cd115d099e5a58884819b123c0ef868b00ae016c17d892b05c6033447988ed04ce18bc32288fd0ada0da438742e380b20174437886922921cc43be9075005a21ca133c2fb11da23dc02c805713961ca41c18f4302a23ee2066c05900b6480c0dc80cc810302041a589da83bf051461f4179a52e41d2040c9b7010205e44ed41d9a65e0fa20e7d179229105e678182cf092212240bc88a312fe24a44af906511f645243978765267e25120bccf03091212440ec82cf1e06124424481790efe1ccc8a49065039d07660bc87790eca227c4478899087a4a6445341cf82f21de43b288f311da10e494c88fc82f3016402e9075209a2562040c9db115e051430d8689201e20bc0fe805900ae05e40a380810dad05e6070897681031d948538845057217dc22b88c4801b07643b78b2b032a0254261861d001a21d418082271d1a02b46fd8517115205e4040820e82f305e488381df1d2105e610585c5039e19bc2d84081832a02541fb8195001a0254087887506023a340568dfb1152145c2e2885d010216b42d985c903f605e41af826705c631a45a28c1a85c721d42e28d7884cf174465441799942318c5a28c16815b112422284470de20fdc0154095801a0254056800d041e02540bc8875032a1dbc2bd86a306d218ec2f984390da21f1c3e885b70f2a1cb43a285370366307c68c8b2b03aa0c044738c6c812b076460a90530f8e30545d38095153907660ec857b08ed0766006820e82f300340878cb3021e02b464983f1194102b657a8344801b043c00680ad06122ff43b793070f8e099c0ec8afd02f22bfa0ecc77710ea0654087861305c6327c5fd84371326076462a8fd10a56149c3258b8683b307540ec8ca285c71ddc43a8195021e16fc0bc82e318ae07540ec8cae85c7241c5c44267815a0c24006810f194a05e46a240ad821e0034655810f001a21d40ca876f015a2c1448b8562815b06542618309001a21d4087876f04ce0bec17180ad17522c0a056c0ad0329076684781d92099099e2df819506120034087826721be3162184c10f001a21d40ca876f160232844888563195a2a441a242e385f63a3418440ad85f63a342b18874801b06540068875015a088608781b78c662662056c3011d1a158a006c00d0afa02b454f81950ede2cac43a81b70416075468589830f8e1d8c84c852d0a5e17ac2ce89830f8e1d8c84c852d086e1f14311876f1656184c292829f249642445d58bd117b506de4c187c70ec615f430981b70f1a14b484c8a9c836f194463640ad8afa15bc30985bf015a06dc0bc89830f8e08843c641b7955202b42df836b07e6194463d40ad90ea06543b780ad02f206dc525864f03aa039c6ad41b786d616fc1f941798c4645bc75140ad8b7e21d40ca876f015a099c69a40ad8c9e2cdc0ea80e71a75003643a81950ede00342df85331a2e06dc1b581b32626193c0bc82e3077a036c0568ee5165d02b62f280ac85c72b6c0ea8bb482f316fc299836b02f2221c3288a82851715e4102807509c216d20bcd319111a2de2006c8750b221dbc31d87c70f8a1f3c3e887230f161d1414584d90b8a00345ed931916c62ddc0bc8b45070a2eba006c28b001a18ec3e38763182a305c1b09099120e0a8c171400d90ea18ec3e387c50e461f3c3c587d10e8a) (ReplayFast.packedGroup 6 0x3b6c17f80531b0a11846294053825213040af84b3091a154201ad3032542476a019c31905fe1a2411b820b21161bbc03a82f102fe348a004c57324a90016002883b001200cc002c0d700a6002401a87c71ad6272c00280e70eda21fc09588e0800b240c457805b00a62384827872f214e002435380350f8e189431a872523a607c40418005010e015447192730dd5015602d800900a6238401a87c70c4a18d4353872523a607c442b4035806a026c0044035915e1cb48a4890301021ddc38c870700b2017406e812d006a06cc15e82b701b617dc8bf8055028a128c4a2405580b201742518872806b04b406e800901021f243bb87190e0e184c02b805b0006130c9748055028e406c435803510e5015617d80d700aa45fc0948b1f01ea03b440d9047005504b606e87570e0e017402b805b06b6270c80d886b0b7e0fb206ec0d70e32020400482f90b8a015406e81d51082000c0d992a7056e0a7c8bb912b025a19bc3aa40dd80a6002404087d10e8a1c6406b814d03660374001860d053e182c15c81af1351053638c87c90eee0adc93885f7028e254400486130b7e2724467414780b20174251899a8103020449e8081028e017402c877720ea1cb436a80d700ae2514449914922be23bc0ea8812828f270c383805300ae016c435901b0ff220e2040c0811385051602b805b046502063e48757001216fc04080950012184c01689c912bd035e0048053019b0c94072409ba0a62382029c0531239020602e80570b7e4602029c009021e270a004c081123a002406b887e80130024040806e801300240dc88ae80130a1c06689db0012016402b805b04621c2438690a70db243740a2915f02560af446988c501b6026c3238052828b0334143805700b608c438686d921ba1c1485789db0012016402e8bdb0d1600b44519075028e053444c412b8542015c02d828703723aba06bc00900ba035c0a2812b02a2208c41287fd103a1864264904d087a1de43bf90a70e6645244038803102649c483581b31a9620aa0a8c9db0256051406b808102a2054c4ca891521ba062436b86d9214e1d0c46788450656036c1828489247a060c4cb4153810224740a289db136e016402e90dd03121b4c36c90af0e860714250415180b2017402b88a311162f6c44f8189087a098a0a2c9db0d0a035c30d800900b201740a2812b097e12048b2920f098e05443bf84a1114623ec0a681ce82a3051409589db0d0a186c25f916501ae002404080590db61ccc0aa81512292099a0a8c05900ae201c0a681468257016402e812b0dae1b4c85390af02a2035c00488231146257c0708845119d04ae004812b105d054683a84a3087a2562095c97700b2015c095414d81b6014a095d15f115d035e06b89db0012020401687fd111605e45ed40d781ae276c040805900ae04ac0a8868502a623a417c814d121a457c070898e82a704ac0a989db02f343740c486db0db21e3c3a1814b86560c140a5415393b600b40a8812b00b2015c0a9871f0db2457c6a292d1028d054e016884508fa4b446a24151805a234c4ed868501ae186c0a281510976459445b41518256020445d88c521ba038436b8765233e2322095c0d713b60024403868505f205340958802829b0514420412b801200b441289db01ae201c30c805d00ae205c0a28813103a04ac248880d267e0d8c20f81d882570024409808113b61a1402e812b01ee096c79083e7041d04ae3f9805d00b6272c0d4921103ae20ac1058ff281af03344ed812b01ae00b45ed92d1039d035e095805900ae00b45ed80d71a8904ae095805900ae437410b86d321f24524442414b9bc248f2095c9db0012020402c80571016222c8a487310db2457c0a392d11219035e47a9148819b0024417409b8d1626da029c4bf08e2120c8a98f1322aa41bc27f89b30b9900264ed80810012026c4d280cd0d0a014c02c805d0c9e0514100814b0c3204ac43388c101ae23120a5c64f00b2017443288931132170c0bc412b819a1a1402981450402193c095886f127a170c4d7884882571864327805900ba41d43bc877d214e1f0443f92e50b86210a06bc5c3244d026e06682fb01350336029805900b618b434280cd01ae04ac93c814b1f4a3e140bd805900b645847d184e7136d052e2d581d08257035c06680530c5a186c0a5814d12c6054c02d80591f3a05ec2d085a7025605447c24153a0264d020a8cf99064e24720a6c0d700a603340a5814d0cf2061498f862d09c612f418881e10c36183c02d80591f4e26ec7ac8f93223a272c1a885491f3d0536066805301ae052c33c805b00b23e9c0a681450b5d053602c805b0a3214844e583511f3e15246c18f9282974c7c342862d0c3607442d58963030a12a42cc40d7819a3b3c91e90b502fa0c8a066c68500a6186c06b80cd0296014c342862d00b2017402d8fa103a209e40a681451629053602e805900b63e84029814b203206b449b8f9712aa3eb47dd89cb0d0a18b430d805900ba1f343218fb70a863ef20a5c05301ae1a14316805900ba016c4b1814b1f423ecc49b81d104f63f144d68f97034204ac7c88f891f5207b4193883e8297014c06b86850c3603360a881530199035e342862d0c36017402b805b1e5617340e880d7247a258c39d8fc5135a1aa206bc6850c5a015c02e805b1e5607442e6861b2032)) (q (ReplayFast.packedGroup 6 0x1bc32786330c2633843c886f908de24ec04341ad808e020c00d848d0006072446585c508d6047478c8d7903061162023c0031216022c0d9810f008d022e1c4868905ee0c64855801b035a18c467d808b124642140bf82f10a26000a0d6c68905ee0c64855801b03bd020e0e3801b010606b417e8689063242ac0efc1df0c0e473c00185132109077e3448e191be5011e31d87c70e32011c3b641c78036043c04186330ae2000c0d98d0f01ba4c4a0d6c10f041e18cc3f58b550eda0a846b48697006d020e31885950d12020c482867d0aca436c001408b9efa3a9418c8cfb1582022c79940838036174408783fd12163c8422880028037006c041810f19d2000c0d986130c7203743e385eb1f0e2dfa023d07d1e962fca00dc04709c2137c00d8389016706b4450401b8d12011c059890b021e33a431a87c70e3212f417f84df098e020c0168cfd067a071c44e83891c9601d406d8303003602f2059c4bd05fe011c27084df01660e2434485c523ee4824691889d0cf902ce05985c5071103b6767815d01b6490c3b640b3808e1a240598cfd0cf212f4016900f0bfa16b47678bdd071102ce1498388808f011c07681df03d60e24047881905fe171445080750e0202ca0f5c1df10321a2444e87ff0d0218146978d2283bf0f2c14c903481db1a2402381110006020c0d9810f19c2026e04d80dd88de3d2c043c1eb1831011e087823101ba04540cd80871216000c0d9893b188e28146128e2d008d0376118808303be043c4eb890b0436181430f86310c6a1f1c06e8003036608cc31b40dd8e5a1a2425e881919120e2c18280dd01da33f210dc2310106077c08786890cfe0c1410d8243103208da121c9d71216097c7908a20846f12f4182810f0106227472580db1bde322210dc90b0006086c0d98233927638b46234231821e020c4eb84cd12162bac5e241df8106043c4eb86130d12077c17f84bd010e045493385c7241219fc32a83050e66086c67f8b6c8437275c30986550e66242c98b838b17e5021e25e84b10a0612cc225841107a1020e08780870eda020c564408786320bd404392fb09c2137c34488a113b9085e737813d1c7508063138e2883df26142a0853f1ff907b62f48da10502075c60281891415079e31983c70c6a1f1439187c70e3241f40f3883d1ada2a1485b8bee83cf2fc454390b7190105360f384c90299079e6b68b7b14c210cc5b341e5a5ca46b488d41e185f60c320efc1c90005076616385e50be21c4a002c00521c505a6002816883ab001434a4089800a02220e8c0050d71073e7e78c84838b13e412587e48387136c46f41b586d606f42df82bb0bea17dc29c91c5038506be7ca858a835b47bc1e441838b0e02042c4413785d204da0bdcb9302f30d9434941558b823f020a9c17d02fe48f20a8c62d09ba13f43218c50829b2da45e78a6308662df20a2c8b50dd1026604c8d7c825f052401b409997a601bc61d8abf01323462037c06f17a63614107812f1286122c6bf8d7d0a120532097cd7d025e36042dc841d17a612446d6856d09aa2afa097cbd3028a35fc284812f090a05366d6856d157e06f40a381431a31051e32982cc828b1a142c1830a825f357c6bf85091a7e12446d6856d09323462037c06f021e35f2037cbd31dba35f4443806e825b2f4c5a488db1af904ae0488093104d035e24680c680670c64019892081530be4855408189223c0a02eccdd006d015630c86310c5a368430f86030bf6181c302803718a635d40eb82a100aa0b444dc827d034e3ec47ca870304fe079c92d830f1bd202840528681004a00a49178c911b46133c080839b058a3eac806850d1ef2407c392847305ad01563168c53054218c46d0803703ae187c02a8305058a1c9438c80a880ab0bf431686311b42314c01b8d7500aa3614327843d017e367202ac6890bf6020404380d700aa27f449084bb0c5a0de43168d57147a18b46ba80e102ea467c5fb91d10ed5015604080d7010e18b4822812b0976015453e8a6b15a227c46808ab480ab18b41bc86310c5a00b409584bb0d12015477e8357025a124c02e858707750176318862d005a020404380d7025612ec34480551dfa181426f8681082212dc768812d0f220cec2fd80a50e06028c303843f00ba2f8428981ef056101766c79045191e04bc01280130d9206cc840805c825b181402a84df0d121a0420884b723660d5c77e812b0976020406b862d010e00b4086909300820ee42f740f599060ee41074055810218c402a868901e904ae040863100aa1a2430280dd01eb0cec076c68905220a4c2ed80a709c21a0206ec4df12da1a0206bc63100aa1a242fd860519fa12f46978291013a228426f8a00810f001c0d980868137184c2f586f90ca22dfa043c62d06f2043c7a58c488103020400381b30c5a0de47a58e690bd5020e6248c9b16a90206318862d1b422fa45ae80c118a64b9438e87991f7e367202ed27112020af202dc24d17b5016690e82bc80ab2b0424b405380aa324476d880505fe13043478ddd06f2014c06d815d0242015a02acddd00a9015e18c8681116a421202ac37922ce3b6c17f84c10d1e355c02980db1dc6057408a848d1aea083c02a920900ae0e2c3978765267e34c202bc3051ed50156033841b0b6e2bec69840539aae014c64889c5005a3612029cd5722ce) (ReplayFast.packedGroup 6 0xd6059830100de025467480bf0b8a031c0308127097a40440378095003600bc31c87c70e3200d41e680dd11d603b404d81b304ae022c03a807722c2348c1bd802b1a5e0d444c682711a8d026e04a809a81db171409386830b5e2be430482551a5e46fa06ec5c5024e12f42d5820504121a0c4d1832302fa3bba01ac0bf0b8a12f4808801b096630b409186091e8e16b42d98d2303f600d406e924280c301bc04a80c7097a33a431c87c70e3202cc18080ed025a03e433680c7097a02fc030812a825b02fc2e280b282571f4c335406180de025406384bd003633a431c87c70e3201840fd80352486036c72580b281f300bc0378095018e12f400d8ce90c721f1c38c80610d96024405f80f90cfa07ec32c865d006a03b49218b1501bb036c493406180de031c00d84df09c212f405f80dd01f2348c030805f00ca3fd44258b2881bb018c06e80a681f301bc04a80c719d218e43e38719097a02fc05983010b8a03b42d840dd812a33a431c87c703f6081401a8cd9120e3222063c06f012a02fc68780dd0ada031c95f826d19c1031e03780950036331c0378095018e1f1c8298c48818f03742b680b300de02fc2e280c70e821f24829826d1895031e04a80c681bb02cc03780951a1e006c05f85c5262618ec3e387d10e8a331c063c0870e5a0c0406e81b311ce3222045c30104a60a2c732406f8036020c037830123c6031c34384c1017e089c0c986330116161438a408b811602fa063c0bf0036064c319857101171714260802d143202942ea82051aed01be045806f005a04b2037c02d230601ba045c64f0116031c3b68cd922a230d49638b3e818f33a466c92be811734d43118d4d005a022c5c5876d258e2cda045c6130c6a022c3e340b3803606da045c79507461e3432785ed1a7201bc3fd8d04810706544e84035971e2db45a28b7e805f18b41bc8083006a02cc343861f0bf600bc04580bd032a000c0d986df19bd00be041802f016600b43168d8f0c3e33642f586390f8e1d8c3e48cd9018e1edc3278d151ab201ba063c6390f8e1d8c063852f15e1031e0e086ab0da22c845918ae90a5610dc3278358806b02cc05f862d208a00b40178d9d19e600d205fc01b01c900be059802d0c5a18c40178da11a6e2efc6158d4f010a2ad205ec4c1044d00be0598687005a18b46c7861f0bf6006c07286390f8e1f2438c802f184a2edc69c9271017e2722017c01b0c3e18e43e380e501661a1c31885fb032a02f42608227041e0e8c2bd802f1ee605e4299402f805e2cca05ec0b30d0e006c0728195098217ec11383a3005a187c1ce80bd24de01ba05fc1b3074626ac1138002817b18c4316890e816702cc05e80951a9902f6059876d0166025405f80b30c3e18e43e287230f8e1c6490f80e30c5a025405e86311ad235f442c8d9718920b0c9388c8910aa2d14100890701f2474a05fc01b198d02f621c861f0c721f1c3b1877708aa36243b6864f0c3e492c6b48d2707ba4132045c6030c0e022a059c62d01060de2045d12b0cea0772041c0830c5a3672041c0830c5a2b4c31686311b4202140458437039616fc686408b8c5a35d2042c0bf0ca6072a041c62d18a5016e327896680af060c78540479b421884214858d03de262200dc689008e016c18e810f19d233f4051808f00ae006c1c4812b1dea001c72b846b048e2c7408e86390f8e1ddc04180851ea6131c927408583060e6c6a3408388d6397c6c581831a8d016e1c4804705fe006c344808300b6171405e831b010a180c90486750b5a1bec78488c3080a228400b8075221a402a042c05b017a0c6418d85c50106011c00d816b0de247dc45080a7000e031c361807503b5016e48580830836015c023801b000e06cc05983050632021430f86310c6a016c3e2909d03ce1c8c0a64085808e020c0598319000e022c0d28665010902ce3448efd016633f20d2c31b02d643a45b8889c810b011c34480c70036434c041805717ba0212041c083008e0bfc3198689011633f44508357035a04ac003846b034a16f408e41ad8cfe105c33e41a58c62161c6a340bd808e006c34485c5011633f445085d305b219f410c868081070c641828057021e011c17f801b0d12022c04180bd034a33a431c87c70eee1db41fd8c850556321a0d2c093044e348c2fd85fd038902f602380bd00ee022c041801b0cca06b406381a4838b19ec20789b4835b011c2618661021e022c04180bd00ee006c003846b039a0f540e28ce90c7206b43e341c58cea1fa20d6c1b31e42242c02384c30cc2043c02b8319003633a43f4805b0cee1db420c890706fe31fc6438c6719b60e9c63c41a58de206b2095c245000d02f6023808b01060c6418d810f05fe006c05e84c30256056406381c50662001c23581b3007e37f40d2890b07aa0f6460c893b17590716332883704b21c04874803f035b0b64015412b80360c647a780c79f36001a05ec2ff05b61af2045c2ff00c20084008805f0bfe057a041c0471142227403a80bc80af011c17f801b0d1220141c4808300ae3b6c26d88a1210a25f419d4057808e0e2404180c7100a006c34484f300ae04ac045867f02d61ffa045c047100a0e2406384f30106006c344805712ca01dc26085fb038a001a041c4c1011e028c19f80d70859011e00181b30d12006c041808b008e06b41c8810f073a)))) (q (q (q (ReplayFast.packedGroup 6 0x944260853b03f2054403981ff09b649e41eb81e680e7123c78187d90a7607c46d681f902a2199425f866904a213040fa802d0c5a024403980cb0326258c10080cf0202009406880d3042a16a404542018a7607c43328669098212fc128848f03ea3c0c3ec8dad03f201cc065810c8327080408640cb89fa1f640a88dad0c5a373c60380cb1d1e064a100c7d902a236b4316868b0ee215840c9c1dd041e03dc0c941ff814e20441f541f9898218b405c87db09e23dac93c86e31d2d07d64a18f7d06e6088c0f9c943041e3df46d6802d0c5a320c2ac84c50aaa157c4b1844d0f12022a0f8c48f0a76483c26e84db03e602440f881f5128610b417541f58eb607aa0f8c53b005a18b490784dd09b607cc6d68f030d1607c417c8e1883e7029c05c827683e31e7c0f541ef8cca3cc20f5ca2b006d079e27d92788187030c95841dfa4f2136c46b82df0abe440c226894083bb3c0c1dc880f0202076e6df8e968033120425f802d241e026426380190dc21ea421a85f7214e48d486641d9805a0262005c00b1271071e0058c98817b002c05e41c580163f4a0e0c00b0bcd06de0058fec8357002c4f441a58016089a0d1c00b13c9067e0058a988333002c39e419380161dea0c6c00b108d060e005823e813b002c04e41798016403a0b5c00b094905a60058e02829b002c613412f80161572096c00b143904960058316823b002c7b6411b8016155a088c00b0e6d041e005844081ff002c44440f9801606aa07bc00b1d7103b6005935c81cb002c8b240dd80160632063c00b0495030e00587dc8183002c83f40b1801619aa045c00b0c1d022601a8049032a03c4024800d032a006c07284c10906429441083df1d7a478c4ae8c9d0c12441c01e8cc302ba16cc71784fd04221cea024c01b198e312400d80e50b22083c03586250272030404583070c722d1415391630f8e1f143e8804902ce1cb4391874509da474c19480c304ba06640ff80b10dfa1bfc7fc90f321d6046c07f80890702304a045c0c11912022c5aa40c180361d7205ac2f9034502be1df83c121c20e341bd406b8016039405787bb0ada00d431885d110c622e405a86590cca1714088867d00062d0c209832121aa067c4ec835500d642cc172846d065e3db205ac0af0ada03941c387ba815f07e43b6404b882a0a3a005c61b0182002c06e853d01da031c30d812d01ee36f46e28dc1009604bc6eb858f015e02d407c8dca816b0d6c6e980b506fe0fd41a083b90e96041c35b8db302ce36da057c46b0c3a04746e4400b8016370c063814d224a04940d081cd0086072410e80dd01da186c6e98dbd1b56372409780af07c6375c35886ad0b1e1d7c6e5839d084615646ec414d81da186c060812d81ee27046dd40f78016370a076c61b01da161c3c88dd681db03b407b412b86f2151c01b40ed81da157c6eb40f781ee03b429e80c70c36375c2ad858f1bb204ac1da8dd48257374c6e58dc906821d3c3c0826081ef03b4063800b0cc6197c7088e0d0abe382c07b812d0016031c0768e110abe382c70680f7029a37da07bc00b0c363a2c2cd81c91c12378c10e85d881db002c6e1800b0cc6197c01b81f302d236ea063cdd50256186c2c080c70016198c32f83ad01ee03b4096c1a704a103b6063861b0c3a00d407640f7825615b42fe85fb0c3603da095c12d0255053630d87e7000e2662095c61b09a5031e09580c6825f002c0f88dc2818f04bc30d8791018e04bc0a683ad1ba905362b6814c82d3067c0d38b0f039105362fe85fb23ba451c2b3412f818e04b66eb83b71ba9031e1078925018e101c23583928257010c30e846b06f5004655a836b154d002e008800b0c3616046eb40c79bae372c1d08dc880232494005c00b0022018c010805f1322477a005c00b018e074c6da856d0bfa197c0d382710b5e0494095812f0259052e37981f4825f0a0c30d861d0c2235d41bc87eb1aae368c0de862b054210dc326850b03ea1bd436e412d8c363674095c0c721b2001c6da41258c360302063c0c701bb36d40c1800a818f371406e86611432002c06380f987623752063c00b018e028c0478db5066214f407c842f0772041c6e98db7109e372c6e38dbd07ea09a40b487510682372207cc61b0c3a325c6ea40c78c3a00d407c861b018e367207ccdb50662002c2fd86570ab219f2063cdb50bfa17ec30d856b018e1f9c14989f2818f36d4198800b0ada17ec32b861b23d206b482280c71b4a152a06ec5fb0cae037207bc5670f2103b63f38dba8017197c005861b1bae0e1c3c8400b8c3a00d430d90450c3a186c6eb91a91aae03b430d80371b3a06f41b5800a81db186c69840dd84e62d6a063d1ef1142072204dc53d066d021e5e48bda80b3171407b404d9aa60134107836917ca01642bf89ed19d629e202cc369147204bc5f2404d809a354c01a8be50d7635cc9068058809b02046a9804d006a368a026ca3917ca0134107836919d6313a026cb27010e00d482280870ca62f9482a88951b2201340c4873f0f0e052a043cbe50c2a021c38e8721214e1e6432a8ce70bda0dac29a81bd1545021e5f2808701c20aca043cbe5108a0af40de8a78810724ec04381d8806b00d40414095855a411a01ac01b006a06dc045c0bf003618cc07385870f7601be1688eca80c30bec02f807500ee0b8c092812112ad) (ReplayFast.packedGroup 6 0x88e24a90d2813312c404c42218966026210fc4b50131086e25b80988247048c04c4219879a026210bc4e10131084e26f80988423129c04c412982520262106c44b0131082625e8098840b12ec04c42018b060b7a0fac66703e907fe31490b68003000425c41dd85f607720fcc64f123107d633288b082d705ac72f41f38ba218c434d41f1831207920f6c20f06ca13ba0f5c365041d079e3c18aef06e5077e2b9833483bb0abc23d41db85f20a32057c38f015d001e00186b5000e2e120e8c4f70131009e0c480268007000c6ce41c3800607b2023c003008d0156001805480a7000c02941a380060d1a0cec0031b41066e0018ef2832f000c2f7419580062a820c9c0030c4106460018cf2830b000c6654183800621c20bcc00307f105de001922e82cb000c8c5415b80060d9a0a8c0031ae9052e0018ccc827f000c686413180063082093c003165904660018d12821f000c69840fb800628f2079c0031b45035e0018d9481a7000c62140bf80063242059c003154d025e0018a0a8113000c6ab408389821a1c17d808306420c7c4bd4083a1161a047a9819680d7000c82240498006314a01ac00316b9006e0938098801b111404c40038166000c01a801b017e0c0404b85630111000e00d806b0eda012401b800d188a000c2bb81b30105033e1438c02809302cc05f85c5001a012428c801b006a18c42e8838701ce34f48f4843b0756463c26240ad888a111c30485c50bf202b2006c00d0b7e00d43b6888701f503368bf8098801b00340878caa801b065411080cd0b8a0c04092800c819747bc10640c782f2026205dc4af013102d60cd8098812316fc81d408b89163c0a008c8cd1bba035c0088073811203ca008c0d71bba0dcc46685810b1e3b5a003c1b3000e36744b781bd0021018e2438b9b041d009e013822f25bd014618c89ce807700944724027845a485c36b86d9214e1d0c15e822b0659008e2e3812480433b9404c401d8c321f5a00cc0611d210016247862d0d163c0c3ec8dad003a0014013834d069e008400c84c1097e13c46df81a31d2d00666d6801d00420ecc002802900460064345854f129a0514216809121da07aa010c005004e1f64781801d02a204041758dad0d1611c40ed400580761f64002802105d605440694021800a007401084dd00a2145c0804051803a0014958810c804300740028dad0fb23c0c316868b1ed6279c8318321212e44b40808e96800b0014010404b9e060a5c0f5403b803a36b41ca8349019e49e2016cae501c22cda00ec005003a0086345825b003204643ad8f03052e28aa00ec0191b5a3c0c002801d004248f44b184c70b920a547c08a2b1d761eb42c488ab0ba200b4031804b033900b6002802d013200ec5288b95148d008600e87d902b60064045801d1b5a1f640ad8019004200ec75d856d1e0600143168119145603fc3ad805111562d6457287ed15e500ee75d80191b5a1f64781862d007602e40fc920f0196012e749821f1d6d00ee75d8e93045238fa010c02121de084a00ecdad0fb205440f382eb01ea033c40a802703be15d200cc1c9000b1a2c039848f1e061f646d6804b000a017c0fc80c6800b012c039802d0d16006493c84f108d600142e2809d047a3c242d84005803249e44b1818500e6123c3ec8dad1f3604048f7802d0096136c26390db0ada3c0c0d980990c5a1a2c05d825b142e3c8418f8e9712ca036c0c18435000a007401d82bd0e3a1c5c3cc90af093e14a475f91a11b3d00ee5f284d702962f7a002c073091e1f646d68f9b003249e44b18185005a012c8f7862d21b6131c26d846b019e040483d803b0176285c18f89651e0609e474b86c30322060c21a80db0d16359c04c84e5000a070c05a4005800a39d474c8ea11cd627dc3738e34817702ec01f810c81770734060844d0b110016718826b109e059405d813103a200143c09133042d04c61ff84031db102ee73b8e7f051239f201dc3b32275006605d8679009613c426e84c7091e36b403985c90ada00b4316868b08d6006410785890ba200ec08c802d1f3604c423591ef013202d409f87f1086a060a01dc30112ca02c401d8241115904fe0d98099026202d43f8803f0d8e3c8409f8f2117ca366464684ab1a5904fe09f8d2718da28b45d8413f827e0f142f0804e816b287c51a8a27172a28e200cc0bb09ba01cc2478f9b009611ac8f784c70b9200b4316868b04b6285c2ea819301b600fc0c184350c1a41dc0bb80b50386287c51b89ff003228e20e1c02d01323c84039848f1b5a15b40d9864f038620cc5c141c3822e2c3424f8be50ef21e5c75f8bde832701cc24780bb09ba3e6c2ba40bb891e36b4025840b00e61f64781862d0d163dac85a84ff02b61994334870108421b0c05d84270d5e3a5a05dc48f0d1613fc0258dad0fb218b47b5815b00e611ac7cd88370b1221dc3c4874d0235012e05d848f00e636b423580cf009649e2067c68b0a9902ee039848f01ea010c2358277097e0dea039c48f00e6033c05b80bb0126023c316868b0fb236b43008277234619a425f82570326096c0e18c0d03b9070e25f8027180e15d20c9d1a301a6235c88181f281a7083c13b84bf1906425c5cc8574819f01cc165848f1e060a6a065c02d09ba070a039c48f00e6093c045c1a703d501ce2478dad0fb23c0c0f886650cd2)) (q (ReplayFast.packedGroup 6 0x1864000865103064204003803506f200046688036800f035c0ec843d0d0e00041bc82a30c32043c3288007017a03cc00183c50a16006c395871d0e2e1eac857869f163220a430f87f48037035c0038023021d001e06b81d9087a00041bc8619030603ec08b91e50346120c25f920f098e016a000c001017e043c01b801f000e060c1bc801b0c9a0144079401b806a18640dc8235135e025a003c283210a05e2000c01b017e03cc1bc8007005e4214148800100aa37d2000c37920ca42141498319000218c4023869b13e605fc10b81dd139d00be079802f06f219340c18064805f00bc07980db000e0de430c864d03061f043be878b021e00cc07d80d70296018c11583c5045900ce06d800703b20f1400190e503f612fc2418f130a9e1834672402f81e6060c00383790c9a012200dc01b017e0de4073819d030600bc001401b83b2171405f801b05f2039c0d787910b0e00cc1688e9d03863f2a019c5c523ee00ca035c1930f09019e10f93410131012602481a30a29019628a804880bf032409a8f1f2325014e01282ad212a068469286908047076406d84c1004603cc035805f078a3af441090a507be0574033843506b604541f691290945008e06d84c1003e008c0448ebd104242941ef848302ba02b439d8cc309f9008e00f84c100a610e4032806f00e201cc32e8023022a01e428f82d523b501e606d815900ce106c06c8002804710e424f84c709fe1234011407381b613040b1815d022a127c26381250cb221f427f87e5091a004c200822280e30c042e2812480cb0194037c5b7030a0c0409240658c2e014c833405f803e03cc035808901b6185c02980bf0fae043c85787a52656045491980350aa6000a029c64f03b101464cc8185006a00dc0dc80030116014402440478d1219ec2eb87fe808b130c04484c1098608240878d8f008a035c327849c808b130410480d709920542011c2d5251d007e023804506f2008c003801f00061704024803700a3072c0f9819c8057064c2c0802a8047001c17d8023133207cc029402b8b1e10a409581c91fe1006e00382fb024a007c015812904120254058805100be0194777801a80bf082409482fb016e087c338807880a3083410c821e8057001c0c280070c9e00aa023c007133100ae001804906f20654952401b83c200ac338801a808b001c01a402f8a12186432787d7009213d40a8401d835a1b12003c0071bd6011401784c7000601bc28585b90c9a0de430a81150252011c08c801d078a2fe2003c007005e0c8418f806f05f6014409482090426057c027c05f1c550116003802f0ce219dc190831f05f6130426d804523c6029c03a8e4b02be0b9c0b4804f09e6285426081990ce5013e26d80a700ea13043388677084a1d1c0cc858f138d0116003831f064200bc33885a303b500be022868720c60114343802f0cf6172426082fb23c6483c0e281d9000e0c7c001806f0a16164450a887d02b605b40398373081606040fa8083022a0b9c0848171033e40848138f7b08ea0462022c06f05f6013c02881290412026405b801b041a01943638cf520860112028c0030c9a18542dc87c10ed206446d78088809f000c037850b0b720de430a81d102a2011e326843d008e0f143db804f0f5e13240694047826218ac729400780de164417d807d0d1200442b4908503c6001c97d908b005e08ec3ba40078d124194842829300de16440088569149e011c450842f01fa04843ba805100e2065c5cf85c9021203bc057856d03f6001a023c1ad082e104c3028631005e011c2618ce280fb000c03785b9014a07ec0b08239044202e426381c700fa04540948b3b1bbe04fa03ec2fb014a058411c800300de142c2dc8615045e01f489b422f8412057a0e3c06f06f2000c17d84c3038e04a40af4221814a0bec03783790c0e0bbc0ee8128817302e43414161814a080c0fd8a4f00de0de400182fb01720774094820905de183414f86070132087c33e8213042e0f0c32c80a720f201d43d4825902c2429c15a41dd800607ec0e341db88fe25720e3c50b0b72193430a87b721ca0f14098891f023102e6001806f0b72142c05281fb0b92185470f40a5800601bc28585b905f60bc41768115024204a43068607014a02e432c81da817319fc33e81ad098e17244848b3b027e429436240a585f60bb430382f102520454001806f0a16029432c867f0cfa131c2e480b8814b0bec09282ed0c0e183417881290242077405282d12296253c08887bf1dee042a052c0a504ea1b14341406f81e6039c00c87910b0e47bc019806e8173242408740b782520824110408b8c9602fa03ec3c5021d014e0018183006e067402984eb06f101c6017867c80a708bc029834b0345014e06d807100221a3c26082ff1fba140405c9167046201f441a801500a6022c321894b03c60afa029c05300e3001406d8fdd046e02dc0388093046613cc260822f1b6200bc84281c7031a19ca11bc0db046608bc7ee823d091a004486880110b1e160409591d7046d08f611984f305d508de0398fea84673f7471284c105fe05740bf80110fca004c2ba4231867a02c405b824907b508be06d8544837f1a1491e81bf0f260284362422d81ae41340a840bb840a02ea115c00d040a119a0f5c1eb11e1083e2bf820e84530e0c1074227892a113a099c4950265) (ReplayFast.packedGroup 6 0x39ec7608e391cb625d4018816701550046000803b005e004421482ff0d1a0cf414983c9067209cc01980130462055c08586af005618b44f5839e8057425c0c04013800200ec01782ff0d1a0cf419c80330092036c0748013009608ec8cb814f06e6000417f868d067a00bc11d804300760044214829307920ce413980331e060e7c7858045102a1cd431e802b1dce1dca025c001007600bc008842907920bfc346833d06720c14020803304ae17144258373022a05f4450839f1bde105420681cf07b2165c635401380020bfc3468339005e0124074803b002210a4019801304ae212c1b9812905ce0e7c785802b0b11004e000802f062a00cc78182ff0d1a0ce402480e9002600ec0088429034e1e24103805d0c7a03dc096839e8093058c0ac810b026e0aa2017c00100761a3417f833d006644e44a58373005e18bc832818d073d00be01d803306e600ba023c03b0066004c1ba9065000218b40834045873e01141be849a80270004009868d05fe0ce40778181021501163728409073d010e000868d018d0106000808100020d2c5ed82cf00660dcc0208bc908524092020c03302f6398201fc037041e2f7a01dc081000100e645e8be4806707f4000402f87320e7a015c0010c5e0374113812e802f00046d680010fb2000400b802f0cb6096c31f802b08ba00e2015c0010c7e00bc00b865b04b600ac019845f007303e401c4033806611a201cc0010392012a01acfb5000100ae000863f09863c0c00b802f0392336414b865b04b6081432784bf0142023c0518ef503d201fc07a80ed07360a7c4b980db02a600ac739803505ba27fa01acb351c6500ae0e4889713be39e485c8ddb147e01a452e401d9e8e007488486c4802f000432d802f04b6130c25f802b002e112422e845f021a04040518ef50b9d00ae000865b0c9218140158463022500be01784c3097e10a401c8017088e117422f80348073000432d90730c9100d607a8393014600ce2e5810c805f00bc25f8d890066130c01a84bf08522d540008037128e3c0c14b8287203900d601b8a1f1762307c0f88b2a8067000425f84291e06330465580011e060a5c4a388ab203900be000856d040a193c26184bf1e060724214802f15ae00cc5828bdb194a07b45ff403380023c0c7f78947195500be2148cd903921854019802f13be3f040438fee806733645ed892f1f8100be0009261060a48f42638a28802f005c0178001039a18b4060402f8002005c01584bf08c6196c01782050cd219944c380351dd2455404780930066043201ac001002e00ac32d86650cd2261c25f8463005e08147818259021a3c6c88b879b00671b14080851704b6438431f851d0a4616a493c402f800219a43328f030c0e07040e6810d01a20404047911700f607ba015c00108ca19a4332919508d22604781802b0fb63c6c38086c304b100ae00087d9000200ac23484650cb600d4019802e806b000423483c1006718fc088402b8002119432d802b0c8a18bc1e083a48057000401580330c5e18fc07a8d1f073100ce01580f5006604bc0a64033800200ac23280f5102a1cd400b89810cd219944c3860b0b5a1e244b1402b800211943328981002e19a44c3820508d2196c8ca825b0066333c047809301ea00ac1cd40338002119432d825b0cca260400b8669130e08148ca8f0303de445c3cd80f50736000412d802b9f1618fc06e81b713160b940df401780023c0c00b88310cca196c334802b04b60dc4234803f007207bc12b826f0d9e1e6c1cd80f48057000441884bf0cd2199400b8f03006611a401f8039005607bc12b839304de44c2019c831097e10a400088310cca010c334803d04ae07bc10284bf0cb63c0c0178033222e1e6c36280010cb648f443b89050f12046a019c8310cb61624017c0010c8a18bc1d2402b8082164a011c037037a322200fc0050001006e3068d251eba0bca003c487088e1f0c07582c88007014c00680c08003007c000810f06f20224151800701e600dc0b78002800f054400f8089086e0de400086510306001c5cb80fa800f060c003801f1b1e0544000801b0d120de402881a504120224328810f0992127200fc15100361a2400f8b1d004603c406684c305fe0574091800d0e921dd4589829d19fa0c6c017800709ca00aa017c00d009e441c10980ba8047007c26180f100360bfc0ae8eb1163a1dd4344800700020b4c0118077049233f44968fdb04461d2401d4023898603c417f815d022a139443d848700d5007e00f843d000e132400083790c32060c71080fa803f00041bc801b0d120b4c102800d003e0bf404e802300361a2417e8003013a03cc28580010546186432881830f6e4aac0de80b30b0207aa011c00d040a121c115846506de017c033401f806a0004328818306f2186400f87b7214e33440cd401f86f2186400080070ca2060c3db90a7003e049c66880b2803f431c3ac84e523ca036c11580cd090e0d6c0c983ee803700043288183021e0de430c87b70eca006c04481511d46000a00dc01b000e13941bc80010306194415190b901b61864115801f098e121c0c987ca803f006c1bc80010306194416986190fae43e405a811502ee0e2a00dc00709ca0de400081830ca20a8c85c80db0c321f5c857810f02a208b41a183c501f603cc022805102ca07e2003c15106f2))) (q (q (ReplayFast.packedGroup 6 0x7c21480af010e032454d800d003a0004066818901860a7c007401d80961c44016400f8ada000405284431b21003603c8046801701bc006800f00da005c00280b9000e0094005810d01e2031a007c06f005e005c007808f012642b40c6801d014d003e006800f011a031a007c05d000a02e40568589005e005c28d80ab001a01bc08385170016043405f800f14550036037800d004600bc28b800b003b06ac086400d8046007c0378073005e02b400b8465005a0034066842b0039008e037807300fe01b400b80050172001c012802900163034053835b021a036c01b806f012a15b408f80c1057206f4011809f0e2e312487b805e8183047c15b871d0e2e1e6439185311892322402f8d97060e07fa053c017003e01bc039846501ea003477a801c813f00dc0de8d968117050c60f40779dbe49c201dc077007501c6038803a8103042401d404b809600ea01ac2090349009e2f680b28023175c209808a801701cc77d4005805e00dc0028141001a193c0058051009200ac04f89ae8017001401b80d3009e02b40e48009819600d2002c0c7001600dc017801f015a15b40028047188236243fb82a1088613bc0e9870b1b220d6c8f480550059001601d80050206036c056800b006e00bc0278011004e014415081b9057a1c743cc856d003e01bc02f809f08860024218808100ae0d6c045805508520302013c0d108f2009a008c037037215b40278063141203443fb8333058207247b84005801600dc002801113fd00160058037000a00460dc80ad005e005c23681c906b615b40278035002213bc053400b806e013c0248ae513f2007c0568b510ada0624005864f1656050c5aa400b815a01bc017822b001a002c73c80ff1f0201f2069c02f0282003432780d113c602b42b68b2b0286029a068c287006d033601d80f500962b5203dcf21034a336203cc94700cd00ee01d807b019a01e401b803b005e35145ed80cf988236240678d62819b00dc0668079007600bc2148ec7128e344460f8d27010e342c067cb0b10f23932066c07b007501e603c803a819740a40dd405d81760172064ca31128e287a01ec6170c3200f2000c56d0001031e00289fe8183005c07a84650826183408e40af9d8e393c0848eec805b005c232802d088e02ba05fc0f1000a2782032cb0b05aa0192008c011019d0076008801c8003177400040bd83ce000205dc2cb000102e600880ca816f054c00040b5828a0002059c147000102be100800080b300040088058815b1e0c00040ab800200443cf40a7802222aa052c0111101028e008911681431d6c000409f80222f3204dc8d70001026646c8000812f00447a3409598720002046d2d30001022e93c8000811348f400040839b5a0002040c01112c101fe82f800080fb258c000407b8922000203cc48f000101de320800080e71a1400040718c7e0002037c62d000101b6242800080d700446624069802232ca033c011195501960088ca680c70044509405f8022331a02ec0110535016e0088b8e80af004466440558b060002029c011180101460088c02809f004414b404b8c860002024c0111611011e0088cc0808b004462e404395de0002020c013144500f600989fa80771f640004033802e0be404e846708da1834223844911520ddc01e8163021a006c8d9818104060852018c0291036081c92d402f89120002016c01721ae0e5a002c011172200040178031000a00dc0438011000200145ed8189011a1afc182869d247a01642638be50c9a00b2018c0010d0a417a017cbe3002200bc5c84007800e338a017c001000a2f6c2448dad0ada06245ef846f005e0c1400086850c5a19f42e4846f0a1218540028bdb031200dc5b98bb10dee0d743ef8ae50f422e0c05489b0805f185400b92610656193c39f800d0f2a350c232402d9fb228a430a8bde805700445c8401398522ef400880010542007c0098cb31a8a0624577856d1a9a00dc0f28443037a013438d8305060e48f463b806d166d004e008801f1a8a32cc0c48c29006e3534008800119662ef40f28b37054206f4107871b0fda0c14183804d247a01b463b401180020b3c000803b00663c2c00280110086004c603912d040210a41cf4013800200c40e4803b002600ac785802f013e3f94020803301c2416c016404380ae0002009c013128e010401580331a1603848328c6d02ea3442018c013008600ec4a380308087254c000802f05fa18b43468ed1063a010c60f8265006e228404d931f13d6084c5c68d2a808701140209065023e010c7c791fe808b00cc6854043808200ac01980e11a1500c601880010c5a0bf40198041005603844bc8ed1063a30a4017906500221a3413280371142026c98f89eb1f9235445c6813b042604cc7d74031800200bc17e802b20ca3c2c008868d04ca0ce418e809f1f92464c7d7813d18123cda017c0011e1600147e38f0280570004785856d20ca00440158a0f0ca200ec51a80010066288c21b800500822c2c88f9099009a1d9c3b087991e7a27e40b58a09062628da015c011144d004e000801100260014518401380020104002803320ca32146a280e1226a1c7c3b48457086e358a008c03b002610a4008401386960002008c04700020bfc346833d0022063c01d81391e06004c08291b302b1004e1cf8735002611ac268401387b2) (ReplayFast.packedGroup 5 0x5c00a853d000e012c001864f0ca2193401a8c87188e06a40eb8e0080070004039800700e2012c00b80b9002a35340098009006e14f430c801d1892075c0508003254a195476181b30d4a32240ff8019060a0c9c3c980bb1fed000e0398d270c520a844df818b030e186403d820908c210e407180df00060a1419381ff0e4a1c9c3b187b90f1636bc287851107c2075426584e880073c8478e821d1a4e075c003804b018a3fdc64480a3016a082c030800307ca3ca200ec007009614f462481d701423f0a00dc0011a99004e0008073000e15b409c80130012038401b8017002a312431481d708fa0a9438e8305060e1e8c03e85c91a3636640548c88802f00dc00a8009000e15b400b801b03ae1fdc02f401b802a312200bcb55002b002400a8037000206f42b98e511341005601b8573002a1424003804b001206f4059808a802b002401b85090ae606f403b808503ae06f42b982a108a607da004c009006d00462c4800680132f7c008804f039200ac4f18009000d004600080070022015405080150076012c2b688bd17ca171426b8b7317c611bc48981df0c9e19446ff85c9006a2e0c1d583b3101e3cb410585df15f1005681e800117790046000817b000e16242b680590071003e02a80068017019c2df805e800f010c002c0050c9e00dc0038b731892083c045400780020014003801f00162f6c5de8bdf09922c2c04390c28017000400280370c9e002c6a6820f0286342a005c00b05aa2c2c693400b800a001c00f8037019e13243158daf105a1dac1bf82290e4239346cb928f11723c82003c001006e001469a8d69178e30d45858ae31c99001600f8429000a02f46a3400581060204039806f01361cd4008818d023a008414f801501aa00141708225098e084405885b7000e002c000803d003e001c00780171616116c0438cf6802f000401e8b4d0f1a021c5ed805b0f0e1ce200ac00101060204037809b00220634010803d07260d4c39a801f0436087c2638665070e3c84003800b001e005416a8065161628a468e401581360044037811d053e020c1d4808108b600fc7ab400f800200f400f8a3101921f2a005c001003e19345f2804d00d628cc0b98d86800f00040204005811201cc03782e7016e025a000c0010159000e7a490010fc2405a000c04b002e002c00080050172001c00a80250062060448d800b0096005c0008071000a02e4003801500620c1410382ad00e603942db82f9013a01fc0d4856d0006006c0d8846508ce141c1ad80db018e003c14180371d4e33e428a8a9300a5003e01b804b145500060258017000a002c039803301e2036c17c809d00e2)) (q (ReplayFast.packedGroup 3 0x2c00080051e423f52002c007006e00242b68fd500b23362000c01f000a001c02580010852362469382d5128e40e2005c011000e00dc02580090016003467c80590ea6013c707400d8bda06f405940058022002400d80050ada012c01b81bd004e1acc0de815500260164006400180020dca009c0011aa500360008b368017000c005800700aa015a005c00100e6017c034800916160034003800b00ce15b40258037037a05240da8b390122018c06d80450f3a130402882fb0e4214144a6927302c610b403a8048801b00041b9805f00d22c2c003800d08520262001c01500be007c0098015146a00546c48073006e) (ReplayFast.packedGroup 1 0x1001e000c0048d97000e15b40258037001a050c69540018022001c01b856d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28651 : (runProg 6 (evenMask 217) (s28651,get4 s28651 0) p28651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h44 h46 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u91 91),(R Z7623 u44 44),(R u1 Z5 1)⟩,⟨Z1049,(R Z4956 u91 91),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5437 u91 91) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6435 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4244 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z5104 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,Z5561,Z2280,Z2280⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R (R Z6789 u4 4) u44 44) u68 68) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4410 u56 56) u120 120),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5238 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u80 80),Z5703,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3524,Z6911,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R Z4592 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R Z5336 u90 90),Z1770,Z1770⟩,⟨Z2686,(R (R Z5832 u56 56) u120 120),Z2686,Z2686⟩,⟨Z3756,(R Z7287 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4090,(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨Z1079,Z5017,Z1079,Z1079⟩,⟨Z2045,(R (R Z5462 u91 91) u102 102),Z2045,Z2045⟩,⟨(R u57 Z3020 57),Z6595,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4282 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2319 u46 46),(R (R Z5599 u102 102) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3333,(R (R Z6810 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z628,Z4476,Z628,Z628⟩,⟨(R u127 Z1595 127),(R (R Z5259 u102 102) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2551 121),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z6950,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),Z4636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5359 u90 90),Z1821,Z1821⟩,⟨Z2748,(R (R Z5866 u56 56) u120 120),Z2748,Z2748⟩,⟨Z3786,Z7337,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),Z7826,(R u65 Z70 65)⟩,⟨Z1109,(R (R Z5058 u84 84) u91 91),Z1109,Z1109⟩,⟨(R u57 Z2099 57),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3115,(R (R Z6731 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4327 u91 91) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5172 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R (R Z5635 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3417,(R (R (R Z6840 u4 4) u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z4518 u102 102) u107 107),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5283 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z5766,Z2620,Z2620⟩,⟨Z3616,Z7016,Z3616,Z3616⟩⟩,⟨⟨Z882,(R (R (R Z4682 u56 56) u114 114) u120 120),Z882,Z882⟩,⟨(R Z1870 u68 68),(R (R Z5382 u90 90) u107 107),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u62 Z2790 62),(R (R Z5982 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,(R Z7409 u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5532 u102 102),Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R (R Z6758 u4 4) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R (R (R Z4359 u56 56) u91 91) u120 120),Z459,Z459⟩,⟨Z1479,(R Z5201 u90 90),Z1479,Z1479⟩,⟨(R u127 Z2443 127),Z5670,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3470,(R (R Z6867 u4 4) u68 68),Z3470,Z3470⟩⟩,⟨⟨Z703,Z4560,Z703,Z703⟩,⟨Z1720,(R (R Z5315 u90 90) u91 91),Z1720,Z1720⟩,⟨Z2660,(R Z5794 u107 107),Z2660,Z2660⟩,⟨Z3707,Z7150,Z3707,Z3707⟩⟩,⟨⟨Z943,(R (R Z4905 u84 84) u90 90),Z943,Z943⟩,⟨Z1936,(R (R Z5406 u90 90) u114 114),Z1936,Z1936⟩,⟨(R u57 Z2935 57),Z6055,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3878,Z7513,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4070,Z7637,(R u1 Z15 1)⟩,⟨Z1056,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R (R Z5445 u91 91) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4262 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1194,(R (R Z5109 u84 84) u114 114),Z1194,Z1194⟩,⟨(R u76 Z2284 76),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6795 u4 4) u68 68),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4422,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1555,(R (R Z5244 u56 56) u120 120),Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R Z5713 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6921,Z3530,Z3530⟩⟩,⟨⟨Z774,(R (R Z4600 u107 107) u114 114),Z774,Z774⟩,⟨Z1787,(R Z5342 u90 90),Z1787,Z1787⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z5840 u56 56) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3760,(R Z7301 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,(R Z7752 u28 28),(R u65 Z33 65)⟩,⟨Z1088,(R Z5027 u107 107),Z1088,Z1088⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z3033 57),Z6667,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4294 u90 90),Z334,Z334⟩,⟨(R u57 Z1250 57),(R (R Z5148 u84 84) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2332,(R Z5603 u102 102),Z2332,Z2332⟩,⟨Z3372,(R (R (R Z6814 u4 4) u44 44) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z635,Z4483,Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5264 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2567,(R (R Z5741 u102 102) u114 114),Z2567,Z2567⟩,⟨Z3579,(R Z6967 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),Z4642,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1846,Z1846⟩,⟨Z2758,Z5947,Z2758,Z2758⟩,⟨Z3805,Z7347,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4151 u84 84),Z7848,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5063 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,(R (R Z6740 u4 4) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4335 u91 91) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R (R Z5644 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3441,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4528 u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5289 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z5774 u114 114),Z2632,Z2632⟩,⟨Z3644,(R Z7027 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4698 u56 56) u120 120),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1909,(R (R Z5388 u90 90) u107 107),Z1909,Z1909⟩,⟨Z2825,(R (R Z5998 u4 4) u68 68),Z2825,Z2825⟩,⟨Z3860,(R (R Z7448 u28 28) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z267,Z4199,Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R Z5537 u102 102),Z2186,Z2186⟩,⟨(R u126 Z3209 126),(R (R Z6765 u4 4) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4371,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1487,(R (R Z5211 u91 91) u102 102),Z1487,Z1487⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5683,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3491,(R (R Z6872 u4 4) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),(R Z4566 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R (R Z5319 u90 90) u91 91),Z1726,Z1726⟩,⟨Z2664,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z2664,Z2664⟩,⟨Z3713,(R Z7173 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z4913 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1946 u46 46),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2940 57),(R Z6195 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3919,Z7537,Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u102 102),(R Z7647 u28 28),(R u65 Z20 65)⟩,⟨Z1067,(R Z4985 u114 114),Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R Z5450 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2965,Z6526,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z321 71),(R Z4268 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5118 u84 84) u107 107),Z1210,Z1210⟩,⟨(R u76 Z2288 76),(R (R Z5584 u56 56) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3317,(R (R Z6801 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z4436 u107 107),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R Z1577 u63 63),Z5250,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2522 57),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3545,Z6926,Z3545,Z3545⟩⟩,⟨⟨Z811,(R (R (R Z4612 u56 56) u107 107) u120 120),Z811,Z811⟩,⟨Z1797,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1797,Z1797⟩,⟨Z2719,(R (R Z5847 u56 56) u120 120),Z2719,Z2719⟩,⟨Z3767,Z7314,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4112 u56 56) u120 120),(R Z7766 u28 28),(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R (R Z5039 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2081 u120 120),(R (R Z5476 u91 91) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5153 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2344 u125 125),(R Z5611 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3380,(R (R Z6818 u4 4) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z647,(R Z4491 u114 114),Z647,Z647⟩,⟨Z1637,(R Z5271 u114 114),Z1637,Z1637⟩,⟨Z2579,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2579,Z2579⟩,⟨Z3595,(R Z6988 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z859,Z4658,Z859,Z859⟩,⟨Z1852,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1852,Z1852⟩,⟨(R Z2769 u125 125),(R (R Z5959 u4 4) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3824,(R Z7359 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5069 u84 84),Z1124,Z1124⟩,⟨Z2136,(R Z5504 u91 91),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6744 u4 4) u44 44) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4340 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5188 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2412,(R (R Z5657 u102 102) u114 114),Z2412,Z2412⟩,⟨Z3447,(R (R Z6856 u4 4) u68 68),Z3447,Z3447⟩⟩,⟨⟨Z686,(R (R (R Z4543 u56 56) u102 102) u120 120),Z686,Z686⟩,⟨(R u65 Z1698 65),(R (R Z5295 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,(R (R Z5780 u56 56) u120 120),Z2638,Z2638⟩,⟨Z3651,Z7059,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4710 u56 56) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1920 u102 102),(R Z5393 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2862 127),(R (R Z6007 u4 4) u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3864,(R (R Z7470 u44 44) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z284,(R Z4220 u107 107),Z284,Z284⟩,⟨(R u71 Z1161 71),(R (R Z5092 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,Z5544,Z2202,Z2202⟩,⟨(R u127 Z3247 127),(R (R Z6773 u4 4) u68 68),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4382,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1497 u125 125),(R Z5218 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2482,(R (R Z5690 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3506,(R (R (R Z6878 u4 4) u44 44) u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),Z4575,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5323 u90 90) u91 91),Z1753,Z1753⟩,⟨Z2669,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2669,Z2669⟩,⟨Z3719,Z7204,Z3719,Z3719⟩⟩,⟨⟨Z977,(R Z4919 u84 84),Z977,Z977⟩,⟨Z1977,(R Z5423 u91 91),Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6271,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4050 u84 84),Z7559,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R Z7691 u28 28),(R u65 Z25 65)⟩,⟨Z1074,(R (R Z4999 u56 56) u120 120),Z1074,Z1074⟩,⟨Z2024,(R (R (R Z5458 u91 91) u102 102) u114 114),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6559 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4275 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5132 u84 84) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2308,(R Z5592 u114 114),Z2308,Z2308⟩,⟨Z3323,(R (R Z6806 u4 4) u68 68),Z3323,Z3323⟩⟩,⟨⟨Z620,(R Z4446 u114 114),Z620,Z620⟩,⟨(R u127 Z1583 127),Z5254,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2544 121),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,(R Z6934 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z4626 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z5355 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2738,(R (R (R Z5857 u56 56) u114 114) u120 120),Z2738,Z2738⟩,⟨Z3780,Z7332,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4127 u84 84) u90 90),(R Z7808 u44 44),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5051 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R (R Z5482 u91 91) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4318 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R Z5623 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R Z6833 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨Z652,(R (R Z4504 u56 56) u120 120),Z652,Z652⟩,⟨(R Z1655 u80 80),(R Z5278 u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2585,(R Z5762 u114 114),Z2585,Z2585⟩,⟨Z3611,(R Z6998 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z875,Z4666,Z875,Z875⟩,⟨(R Z1866 u68 68),(R Z5377 u90 90),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u62 Z2777 62),(R (R (R Z5971 u4 4) u68 68) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,(R Z7379 u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R Z5074 u84 84) u90 90),Z1128,Z1128⟩,⟨(R Z2161 u46 46),Z5513,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3201 126),(R (R Z6752 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,(R Z4350 u91 91),Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5197 u90 90) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2431,(R Z5663 u107 107),Z2431,Z2431⟩,⟨Z3456,(R (R Z6863 u4 4) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z699 u80 80),(R Z4555 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5307 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R (R Z5790 u107 107) u114 114),Z2645,Z2645⟩,⟨Z3675,(R (R Z7078 u44 44) u80 80),Z3675,Z3675⟩⟩,⟨⟨Z932,(R (R Z4722 u56 56) u120 120),Z932,Z932⟩,⟨Z1925,(R Z5399 u90 90),Z1925,Z1925⟩,⟨(R u127 Z2869 127),(R (R Z6026 u4 4) u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z3874,Z7506,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z294,Z4227,Z294,Z294⟩,⟨(R u71 Z1169 71),(R (R Z5098 u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u44 44),(R (R Z5553 u107 107) u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3257 127),(R (R (R Z6782 u4 4) u68 68) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z509,Z4390,Z509,Z509⟩,⟨(R u126 Z1535 126),Z5231,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2497,Z2497⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨Z728,(R (R Z4580 u56 56) u120 120),Z728,Z728⟩,⟨(R Z1762 u114 114),(R Z5330 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2676,(R (R Z5820 u56 56) u120 120),Z2676,Z2676⟩,⟨Z3737,(R Z7248 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R (R Z4934 u56 56) u120 120),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u7 Z1987 7),(R Z5431 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R Z6363 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4056,(R Z7590 u28 28),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4063 u91 91),Z7625,(R u1 Z12 1)⟩,⟨Z1051,(R Z4958 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6443,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4254 u90 90) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5105 u84 84),Z1182,Z1182⟩,⟨(R u76 Z2281 76),Z5562,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R (R Z6791 u4 4) u68 68) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4411 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1547 u90 90),Z5239,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2505 u80 80),(R (R Z5705 u56 56) u120 120),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3525,Z6918,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z749 71),(R Z4594 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1773,Z1773⟩,⟨Z2700,Z5833,Z2700,Z2700⟩,⟨Z3757,(R Z7294 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4091,(R Z7742 u28 28),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5018 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z2053 u56 56),(R Z5466 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3021 57),Z6622,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R Z5144 u84 84) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R Z5600 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R (R Z6811 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z629,(R Z4478 u107 107),Z629,Z629⟩,⟨(R Z1600 u91 91),(R Z5260 u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2556 u114 114),(R Z5736 u102 102),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3572,(R Z6955 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4638 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1824,Z1824⟩,⟨Z2749,(R (R Z5869 u56 56) u120 120),Z2749,Z2749⟩,⟨Z3789,Z7338,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4147 u84 84) u102 102),(R Z7828 u44 44),(R u65 Z71 65)⟩,⟨Z1112,(R Z5059 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2102 57),(R Z5492 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3117,(R (R (R Z6733 u4 4) u68 68) u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R Z4330 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2393 126),(R Z5638 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4520 u102 102) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5285,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z5770,Z2623,Z2623⟩,⟨Z3618,(R Z7018 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z884,(R (R (R Z4683 u56 56) u114 114) u120 120),Z884,Z884⟩,⟨Z1871,(R (R Z5383 u90 90) u107 107),Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R (R Z5986 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R (R Z7419 u44 44) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R (R Z5533 u102 102) u107 107),Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R (R Z6759 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,(R (R (R Z4360 u56 56) u91 91) u120 120),Z460,Z460⟩,⟨Z1481,(R Z5204 u90 90),Z1481,Z1481⟩,⟨(R Z2449 u107 107),(R Z5676 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3471,(R (R Z6869 u4 4) u68 68),Z3471,Z3471⟩⟩,⟨⟨(R Z704 u80 80),Z4563,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1723,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1723,Z1723⟩,⟨Z2661,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2661,Z2661⟩,⟨Z3708,Z7153,Z3708,Z3708⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z4906 u84 84) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z6058,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3879,(R Z7518 u44 44),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R Z7639 u44 44),(R u1 Z16 1)⟩,⟨Z1058,(R Z4964 u91 91),Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z5446 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6506,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z5111 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2285,(R (R Z5578 u56 56) u120 120),Z2285,Z2285⟩,⟨(R u126 Z3302 126),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z4430,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1558,(R Z5247 u102 102),Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R Z6922 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z778,(R Z4602 u107 107),Z778,Z778⟩,⟨Z1788,(R (R Z5343 u90 90) u107 107),Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z5841 u114 114),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3762,(R (R Z7303 u44 44) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4107,(R Z7754 u28 28),(R u65 Z34 65)⟩,⟨Z1089,Z5032,Z1089,Z1089⟩,⟨(R Z2078 u102 102),(R Z5471 u91 91),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3034 57),Z6683,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4300 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R Z5149 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2334,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2334,Z2334⟩,⟨Z3373,(R (R Z6815 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z641,Z4488,Z641,Z641⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5265 u56 56) u102 102) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2570,Z2570⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z4650 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,(R (R Z5365 u90 90) u102 102),Z1847,Z1847⟩,⟨Z2761,(R (R Z5954 u4 4) u68 68),Z2761,Z2761⟩,⟨Z3806,(R Z7353 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5064 u84 84) u107 107),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3123,(R (R Z6741 u4 4) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4336 u91 91) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R (R Z5181 u84 84) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2403,(R (R Z5647 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3443,(R (R (R Z6846 u4 4) u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4537 u102 102),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5290,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z5775 u114 114),Z2634,Z2634⟩,⟨Z3645,Z7037,Z3645,Z3645⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4699 u56 56) u120 120),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1911,(R Z5390 u90 90),Z1911,Z1911⟩,⟨(R Z2848 u56 56),(R (R Z6002 u4 4) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3861,(R (R Z7451 u28 28) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z268,(R Z4211 u102 102),Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z5538 u102 102),Z2187,Z2187⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z6766 u4 4) u68 68),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4374,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1490,(R (R Z5213 u91 91) u107 107),Z1490,Z1490⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5684 u56 56) u120 120),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3498,(R (R Z6873 u4 4) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R Z4567 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5320 u90 90) u91 91),Z1729,Z1729⟩,⟨Z2665,(R (R Z5805 u107 107) u114 114),Z2665,Z2665⟩,⟨Z3715,(R Z7178 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4915 u84 84) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1948 u46 46),(R (R Z5420 u91 91) u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2941 57),(R Z6219 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3927,Z7544,Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4079 u102 102),(R Z7649 u28 28),(R u65 Z21 65)⟩,⟨Z1070,(R (R Z4988 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6543 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4271 u90 90) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5121 u84 84) u114 114),Z1222,Z1222⟩,⟨(R Z2289 u107 107),(R Z5587 u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3318,(R (R (R Z6802 u4 4) u44 44) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z4438,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R Z1579 u63 63),Z5251,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2524 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,(R Z6928 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z4614 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R Z5352 u90 90) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2725,Z5848,Z2725,Z2725⟩,⟨Z3775,Z7320,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R Z7768 u28 28),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R Z5043 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5477 u91 91) u107 107),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3071,(R (R Z6717 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R Z4306 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1296,Z1296⟩,⟨(R Z2345 u125 125),(R (R Z5614 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3382,(R (R Z6820 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z649,Z4494,Z649,Z649⟩,⟨Z1639,Z5272,Z1639,Z1639⟩,⟨Z2581,(R Z5757 u107 107),Z2581,Z2581⟩,⟨Z3596,(R Z6993 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z864,Z4659,Z864,Z864⟩,⟨Z1856,(R (R Z5371 u90 90) u102 102),Z1856,Z1856⟩,⟨(R Z2770 u125 125),(R (R Z5962 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3825,Z7364,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨Z2145,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2145,Z2145⟩,⟨(R u62 Z3181 62),(R (R Z6745 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4343 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨(R Z2427 u63 63),(R Z5658 u102 102),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3451,(R (R Z6858 u4 4) u68 68),Z3451,Z3451⟩⟩,⟨⟨Z687,(R (R (R Z4544 u56 56) u102 102) u120 120),Z687,Z687⟩,⟨(R u65 Z1700 65),(R Z5299 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,(R (R Z5783 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3653,(R Z7064 u44 44),Z3653,Z3653⟩⟩,⟨⟨Z917,(R (R Z4711 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1921 u102 102),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u127 Z2865 127),(R (R Z6010 u4 4) u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z3866,Z7489,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z285,Z4223,Z285,Z285⟩,⟨(R u71 Z1163 71),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R Z5545 u114 114),Z2204,Z2204⟩,⟨(R u127 Z3254 127),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4383,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1498 u125 125),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2485,Z5691,Z2485,Z2485⟩,⟨Z3509,(R (R (R Z6879 u4 4) u44 44) u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),Z4576,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2670,(R Z5812 u107 107),Z2670,Z2670⟩,⟨Z3722,Z7213,Z3722,Z3722⟩⟩,⟨⟨Z983,(R Z4921 u90 90),Z983,Z983⟩,⟨(R u7 Z1981 7),(R (R Z5425 u91 91) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6307 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4051 u84 84),(R Z7574 u44 44),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4086 u107 107),(R Z7694 u28 28),(R u65 Z26 65)⟩,⟨Z1075,Z5000,Z1075,Z1075⟩,⟨Z2030,(R (R Z5459 u91 91) u102 102),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6562 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4276 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2310,Z5593,Z2310,Z2310⟩,⟨Z3325,(R (R Z6807 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z621,(R (R Z4458 u56 56) u120 120),Z621,Z621⟩,⟨(R u127 Z1588 127),(R (R Z5255 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2547 121),(R Z5730 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z6937 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),(R Z4627 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R Z5356 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,(R Z5858 u114 114),Z2740,Z2740⟩,⟨Z3782,(R Z7333 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4131 u84 84) u91 91),(R Z7813 u44 44),(R u65 Z67 65)⟩,⟨Z1106,Z5052,Z1106,Z1106⟩,⟨(R u57 Z2091 57),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z6724 u4 4) u68 68),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4319 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),(R Z5165 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5626 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R (R (R Z6835 u4 4) u44 44) u68 68),Z3390,Z3390⟩⟩,⟨⟨Z653,Z4506,Z653,Z653⟩,⟨(R Z1656 u80 80),(R (R Z5279 u107 107) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2586,Z5763,Z2586,Z2586⟩,⟨Z3613,(R Z6999 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z877,(R Z4674 u114 114),Z877,Z877⟩,⟨(R Z1867 u68 68),(R Z5378 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u62 Z2780 62),(R (R Z5974 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,(R Z7384 u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5515 u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,(R Z4354 u91 91),Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5198 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2435 127),(R Z5666 u114 114),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3458,(R (R Z6864 u4 4) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z700 u80 80),(R Z4556 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨Z2646,(R Z5791 u107 107),Z2646,Z2646⟩,⟨Z3677,Z7093,Z3677,Z3677⟩⟩,⟨⟨Z935,(R (R Z4723 u56 56) u120 120),Z935,Z935⟩,⟨Z1928,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1928,Z1928⟩,⟨(R Z2874 u120 120),(R Z6041 u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3875,(R Z7508 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4228,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z512,Z4391,Z512,Z512⟩,⟨(R u126 Z1536 126),Z5235,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2501,(R Z5696 u114 114),Z2501,Z2501⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),Z4582,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5331 u90 90) u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2680,(R Z5824 u114 114),Z2680,Z2680⟩,⟨Z3738,(R Z7249 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z1023,(R Z4942 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z5432 u91 91) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6379,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4058 u90 90),(R Z7595 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4064 u91 91),Z7626,(R u1 Z13 1)⟩,⟨Z1053,(R (R Z4960 u91 91) u114 114),Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R Z5441 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6455 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4255 u90 90) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1187,(R (R Z5106 u84 84) u107 107),Z1187,Z1187⟩,⟨Z2282,(R (R Z5569 u56 56) u120 120),Z2282,Z2282⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6793 u4 4) u68 68),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4412 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R Z2506 u80 80),(R Z5709 u102 102),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3527,Z6919,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z751 71),(R Z4596 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5340 u90 90),Z1779,Z1779⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z5835 u56 56) u120 120),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3758,(R Z7295 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4095,(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨Z1083,(R (R Z5023 u107 107) u114 114),Z1083,Z1083⟩,⟨Z2061,(R (R Z5467 u91 91) u114 114),Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R Z6639 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4284 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2323,(R Z5601 u102 102),Z2323,Z2323⟩,⟨Z3339,(R (R Z6812 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z631,(R Z4480 u107 107),Z631,Z631⟩,⟨Z1606,(R Z5261 u102 102),Z1606,Z1606⟩,⟨Z2563,(R (R Z5739 u102 102) u114 114),Z2563,Z2563⟩,⟨Z3574,Z6957,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4639 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5361 u90 90),Z1830,Z1830⟩,⟨Z2755,Z5899,Z2755,Z2755⟩,⟨Z3801,Z7340,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4148 u84 84) u102 102),(R Z7833 u44 44),(R Z87 u68 68)⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R Z5494 u91 91) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3118,(R (R Z6735 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z405 1),(R Z4331 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),(R Z5176 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2396 u102 102),(R Z5639 u114 114),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3425,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4523 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R Z5286 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,(R (R Z5771 u56 56) u120 120),Z2625,Z2625⟩,⟨Z3619,Z7024,Z3619,Z3619⟩⟩,⟨⟨Z887,(R (R (R Z4684 u56 56) u114 114) u120 120),Z887,Z887⟩,⟨Z1879,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3858,(R Z7438 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z5534 u102 102),Z2183,Z2183⟩,⟨(R u126 Z3207 126),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4362 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1484,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1484,Z1484⟩,⟨Z2454,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2454,Z2454⟩,⟨Z3472,(R (R (R Z6870 u4 4) u44 44) u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),Z4564,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R (R Z5317 u90 90) u91 91),Z1724,Z1724⟩,⟨Z2662,(R Z5800 u107 107),Z2662,Z2662⟩,⟨Z3710,Z7155,Z3710,Z3710⟩⟩,⟨⟨(R Z966 u84 84),(R Z4908 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1940,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1940,Z1940⟩,⟨(R u57 Z2938 57),Z6079,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,(R Z7526 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4075,(R Z7643 u28 28),(R u1 Z18 1)⟩,⟨Z1062,(R Z4973 u114 114),Z1062,Z1062⟩,⟨(R u71 Z2016 71),(R Z5447 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6514,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4266 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2286 76),(R (R Z5581 u56 56) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3303 126),(R (R Z6797 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),Z4431,(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1559,Z5248,Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z5715 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3533,Z6923,Z3533,Z3533⟩⟩,⟨⟨(R Z779 u12 12),(R Z4604 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1792,(R Z5344 u90 90),Z1792,Z1792⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5844 u56 56) u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3763,Z7308,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4110 u56 56) u120 120),(R Z7761 u28 28),(R u1 Z40 1)⟩,⟨Z1092,Z5034,Z1092,Z1092⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5473 u91 91) u107 107),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6691 u44 44),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5150 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z5608 u107 107),Z2336,Z2336⟩,⟨Z3375,(R (R Z6816 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z644,(R Z4489 u114 114),Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5266 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2572,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2572,Z2572⟩,⟨Z3591,(R Z6978 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4651 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1849,(R (R (R Z5367 u90 90) u102 102) u114 114),Z1849,Z1849⟩,⟨(R Z2766 u125 125),(R (R Z5957 u4 4) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3820,(R Z7356 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4155 u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5065 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z5501 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6742 u4 4) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4338 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1367,Z1367⟩,⟨Z2406,(R (R Z5650 u56 56) u120 120),Z2406,Z2406⟩,⟨Z3445,(R (R Z6850 u4 4) u68 68),Z3445,Z3445⟩⟩,⟨⟨Z684,(R Z4539 u102 102),Z684,Z684⟩,⟨(R u65 Z1694 65),(R Z5292 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R (R Z5776 u56 56) u114 114) u120 120),Z2635,Z2635⟩,⟨Z3647,Z7055,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4700 u56 56) u120 120),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1914,(R (R Z5391 u90 90) u114 114),Z1914,Z1914⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z6005 u4 4) u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3862,(R Z7455 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z269,Z4214,Z269,Z269⟩,⟨(R u7 Z1149 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R (R (R Z5539 u56 56) u102 102) u120 120),Z2188,Z2188⟩,⟨(R u127 Z3245 127),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z473,Z4375,Z473,Z473⟩,⟨(R Z1495 u125 125),(R Z5215 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5687 u114 114),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3500,(R (R (R Z6874 u4 4) u44 44) u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R Z4568 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1732,Z1732⟩,⟨Z2666,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2666,Z2666⟩,⟨Z3716,(R (R Z7198 u44 44) u80 80),Z3716,Z3716⟩⟩,⟨⟨Z971,(R Z4917 u84 84),Z971,Z971⟩,⟨(R Z1949 u46 46),(R Z5421 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2942 57),Z6227,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3947,Z7555,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u102 102),(R Z7650 u28 28),(R u65 Z22 65)⟩,⟨Z1072,(R Z4993 u107 107),Z1072,Z1072⟩,⟨(R u71 Z2022 71),(R (R Z5454 u91 91) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6554 u28 28) u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4272 u90 90) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z5588,Z2295,Z2295⟩,⟨Z3319,(R (R Z6803 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4439,Z599,Z599⟩,⟨Z1581,(R Z5252 u114 114),Z1581,Z1581⟩,⟨(R u57 Z2525 57),(R (R Z5726 u102 102) u114 114),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3550,Z6930,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z4623,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5353 u90 90),Z1814,Z1814⟩,⟨Z2726,(R (R Z5850 u56 56) u120 120),Z2726,Z2726⟩,⟨Z3776,(R Z7322 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),(R Z7791 u44 44),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5044 u56 56) u114 114) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z2083,Z2083⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6718 u4 4) u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4314 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5155 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),(R (R Z5619 u107 107) u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3384,(R (R Z6823 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z650,(R (R Z4502 u56 56) u120 120),Z650,Z650⟩,⟨Z1643,Z5273,Z1643,Z1643⟩,⟨Z2582,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2582,Z2582⟩,⟨Z3608,(R Z6995 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z869,(R (R Z4662 u56 56) u120 120),Z869,Z869⟩,⟨Z1858,(R Z5374 u90 90),Z1858,Z1858⟩,⟨(R Z2771 u125 125),(R (R Z5963 u4 4) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3830,Z7375,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4166 u84 84) u114 114),Z194,Z194⟩,⟨Z1126,(R Z5071 u84 84),Z1126,Z1126⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5510 u102 102),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6748 u4 4) u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4346 u91 91) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5193 u90 90) u91 91),Z1461,Z1461⟩,⟨Z2429,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2429,Z2429⟩,⟨Z3452,(R (R (R Z6859 u4 4) u44 44) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z695,(R Z4546 u102 102),Z695,Z695⟩,⟨(R u65 Z1701 65),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z5784,Z2642,Z2642⟩,⟨Z3656,(R Z7070 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z922,(R (R Z4712 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1922 u102 102),(R Z5395 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2866 127),(R (R (R Z6014 u4 4) u44 44) u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z3868,Z7499,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z287,Z4224,Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5547,Z2207,Z2207⟩,⟨(R u127 Z3255 127),(R (R (R Z6780 u4 4) u68 68) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z484,(R Z4386 u107 107),Z484,Z484⟩,⟨(R Z1499 u125 125),(R Z5220 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2488,(R Z5693 u114 114),Z2488,Z2488⟩,⟨Z3512,(R (R Z6881 u4 4) u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4578 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u102 102),(R (R Z5325 u90 90) u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2674,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2674,Z2674⟩,⟨Z3733,(R Z7217 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z992 u28 28),(R Z4931 u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R (R Z6335 u44 44) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4052 u84 84),Z7582,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4087 u107 107),(R Z7723 u44 44),(R u65 Z27 65)⟩,⟨Z1076,(R Z5008 u102 102),Z1076,Z1076⟩,⟨Z2032,(R (R Z5460 u91 91) u102 102),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6563 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4278 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5138 u84 84) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R (R Z5595 u56 56) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,(R (R (R Z6808 u4 4) u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z623,(R (R Z4459 u56 56) u120 120),Z623,Z623⟩,⟨(R u127 Z1589 127),Z5256,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2548 121),(R (R Z5732 u102 102) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R (R Z6942 u44 44) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),Z4630,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R (R Z5357 u90 90) u114 114),Z1818,Z1818⟩,⟨Z2741,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2741,Z2741⟩,⟨Z3783,Z7334,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4134 u84 84),(R Z7823 u44 44),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5054 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u57 Z2095 57),(R Z5486 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3105,(R (R Z6725 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4321 u91 91),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5168 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z5628,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,(R (R Z6836 u4 4) u68 68),Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4515 u102 102),Z654,Z654⟩,⟨(R Z1658 u80 80),(R Z5281 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2613,Z5764,Z2613,Z2613⟩,⟨Z3614,Z7011,Z3614,Z3614⟩⟩,⟨⟨Z879,(R Z4679 u114 114),Z879,Z879⟩,⟨(R Z1868 u68 68),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u62 Z2781 62),(R (R Z5978 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,Z7386,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,(R (R Z5518 u56 56) u120 120),Z2167,Z2167⟩,⟨(R u126 Z3203 126),(R (R Z6756 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z446,(R Z4356 u91 91),Z446,Z446⟩,⟨(R Z1472 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u127 Z2437 127),Z5668,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3465,(R (R (R Z6865 u4 4) u44 44) u68 68),Z3465,Z3465⟩⟩,⟨⟨(R Z701 u80 80),Z4558,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1713,(R (R Z5310 u56 56) u120 120),Z1713,Z1713⟩,⟨Z2647,(R Z5792 u107 107),Z2647,Z2647⟩,⟨Z3689,Z7122,Z3689,Z3689⟩⟩,⟨⟨Z938,(R (R Z4724 u56 56) u120 120),Z938,Z938⟩,⟨Z1930,(R (R Z5404 u90 90) u114 114),Z1930,Z1930⟩,⟨(R u57 Z2933 57),(R Z6043 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3876,Z7509,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4240,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5100 u84 84) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2213 u44 44),Z5559,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z6786 u4 4) u68 68) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4399 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1541 126),(R Z5236 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2502 u80 80),(R (R Z5699 u56 56) u120 120),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3521,(R Z6897 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z4590 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5332 u90 90),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2681,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2681,Z2681⟩,⟨Z3739,(R Z7250 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z1032,(R (R Z4946 u90 90) u114 114),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z5434 u91 91) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6395,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4059 u90 90),Z7613,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4067,(R Z7627 u44 44),(R u1 Z14 1)⟩,⟨Z1054,(R Z4962 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R (R Z5443 u91 91) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z6487,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4258 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,(R Z5107 u84 84),Z1193,Z1193⟩,⟨(R u76 Z2283 76),(R Z5573 u114 114),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6794 u4 4) u68 68),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4414,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,(R Z5241 u114 114),Z1554,Z1554⟩,⟨Z2507,(R (R Z5711 u102 102) u114 114),Z2507,Z2507⟩,⟨Z3528,Z6920,Z3528,Z3528⟩⟩,⟨⟨Z768,(R (R Z4598 u107 107) u114 114),Z768,Z768⟩,⟨Z1782,(R (R Z5341 u90 90) u102 102),Z1782,Z1782⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z5839 u114 114),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3759,(R Z7298 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4098 u114 114),(R Z7745 u28 28),(R u65 Z32 65)⟩,⟨Z1086,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1086,Z1086⟩,⟨Z2074,(R Z5469 u91 91),Z2074,Z2074⟩,⟨(R u57 Z3032 57),Z6647,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4291 u90 90) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5146 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,(R (R Z5602 u102 102) u114 114),Z2325,Z2325⟩,⟨Z3341,(R (R Z6813 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z632,Z4482,Z632,Z632⟩,⟨Z1614,(R (R Z5262 u102 102) u114 114),Z1614,Z1614⟩,⟨Z2566,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),Z2566,Z2566⟩,⟨Z3578,Z6965,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4640 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u44 44),(R (R Z5363 u90 90) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2757,(R Z5915 u28 28),Z2757,Z2757⟩,⟨Z3803,Z7342,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R Z4150 u84 84),(R Z7844 u44 44),Z88⟩,⟨Z1115,(R (R Z5062 u84 84) u102 102),Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R (R Z5495 u91 91) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,(R (R Z6739 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4334 u91 91) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R (R Z5179 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R (R Z5640 u56 56) u114 114) u120 120),Z2401,Z2401⟩,⟨Z3427,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4524 u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),Z5288,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2629,Z5772,Z2629,Z2629⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4686 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1908,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1908,Z1908⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R Z5994 u4 4) u68 68),(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩,⟨Z3859,(R (R Z7446 u28 28) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,(R Z4195 u91 91),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R (R Z5536 u102 102) u114 114),Z2185,Z2185⟩,⟨(R u126 Z3208 126),(R (R (R Z6764 u4 4) u68 68) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4370,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,(R Z5206 u90 90),Z1485,Z1485⟩,⟨Z2463,(R Z5681 u114 114),Z2463,Z2463⟩,⟨Z3473,(R (R Z6871 u4 4) u68 68),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),(R Z4565 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1725,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1725,Z1725⟩,⟨Z2663,(R (R Z5803 u107 107) u114 114),Z2663,Z2663⟩,⟨Z3712,(R Z7163 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z4911 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1945 u46 46),(R Z5413 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2939 57),Z6095,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3899,(R Z7529 u28 28),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R Z7646 u28 28),(R u65 Z19 65)⟩,⟨Z1064,(R (R Z4976 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u71 Z2018 71),(R (R Z5448 u91 91) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6519 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4267 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),(R Z5117 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2287 76),Z5582,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3306 126),(R (R Z6800 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4434 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1564,(R Z5249 u107 107),Z1564,Z1564⟩,⟨(R u57 Z2521 57),(R (R Z5721 u102 102) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3534,Z6925,Z3534,Z3534⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1794,(R (R Z5346 u90 90) u114 114),Z1794,Z1794⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z5845,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3764,Z7309,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4111 u56 56) u120 120),(R Z7762 u28 28),(R u1 Z41 1)⟩,⟨Z1095,(R Z5036 u114 114),Z1095,Z1095⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5475 u91 91) u107 107) u114 114),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z3046 121),Z6711,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R (R Z5151 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),Z5609,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3378,(R (R Z6817 u4 4) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z646,(R Z4490 u114 114),Z646,Z646⟩,⟨Z1633,Z5269,Z1633,Z1633⟩,⟨Z2576,(R Z5748 u102 102),Z2576,Z2576⟩,⟨Z3593,Z6986,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),Z4654,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1850,(R (R Z5368 u90 90) u102 102),Z1850,Z1850⟩,⟨(R Z2767 u125 125),(R (R Z5958 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3823,(R Z7357 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R Z5066 u84 84),Z1123,Z1123⟩,⟨(R Z2131 u107 107),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6743 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4339 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2408,(R Z5655 u102 102),Z2408,Z2408⟩,⟨Z3446,(R (R Z6853 u4 4) u68 68),Z3446,Z3446⟩⟩,⟨⟨Z685,(R (R (R Z4542 u56 56) u102 102) u120 120),Z685,Z685⟩,⟨(R u65 Z1695 65),Z5294,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,(R Z5777 u114 114),Z2637,Z2637⟩,⟨Z3649,Z7056,Z3649,Z3649⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4702,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1919 u102 102),(R Z5392 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2851 u63 63),(R (R Z6006 u4 4) u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3863,(R Z7466 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z270,Z4215,Z270,Z270⟩,⟨(R u71 Z1158 71),(R (R Z5089 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,Z5543,Z2200,Z2200⟩,⟨(R u127 Z3246 127),(R (R Z6772 u4 4) u68 68),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4379 u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1496 u125 125),(R (R Z5216 u91 91) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5688,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3505,(R (R Z6876 u4 4) u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4570,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R (R Z5322 u90 90) u91 91),Z1740,Z1740⟩,⟨Z2668,(R Z5809 u107 107),Z2668,Z2668⟩,⟨Z3718,Z7203,Z3718,Z3718⟩⟩,⟨⟨Z974,(R (R (R Z4918 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨(R Z1950 u46 46),(R (R Z5422 u91 91) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2943 57),Z6245,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3967,(R Z7557 u44 44),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R Z7678 u44 44),(R u65 Z23 65)⟩,⟨Z1073,Z4997,Z1073,Z1073⟩,⟨(R u71 Z2023 71),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6555 u28 28) u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4274 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5125 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2306,Z5590,Z2306,Z2306⟩,⟨Z3321,(R (R Z6804 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z609,Z4444,Z609,Z609⟩,⟨Z1582,Z5253,Z1582,Z1582⟩,⟨Z2530,(R Z5728 u102 102),Z2530,Z2530⟩,⟨Z3563,Z6931,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z821 1),(R Z4625 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1815 u107 107),(R (R Z5354 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2735,Z2735⟩,⟨Z3778,Z7326,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4126 u84 84) u90 90),(R Z7799 u44 44),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z5048 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R (R Z5479 u91 91) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6719 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4315 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,(R (R (R Z6825 u4 4) u44 44) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z651,(R (R Z4503 u56 56) u120 120),Z651,Z651⟩,⟨Z1654,(R (R Z5274 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2584,(R Z5759 u107 107),Z2584,Z2584⟩,⟨Z3610,(R Z6996 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z873,(R (R Z4663 u56 56) u120 120),Z873,Z873⟩,⟨Z1861,(R (R Z5376 u90 90) u114 114),Z1861,Z1861⟩,⟨Z2772,(R (R (R Z5970 u4 4) u68 68) u80 80),Z2772,Z2772⟩,⟨Z3833,Z7377,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4167 u84 84) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1127,Z1127⟩,⟨(R (R Z2159 u44 44) u46 46),Z5511,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3200 126),(R (R (R Z6749 u4 4) u68 68) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4348 u91 91) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5195 u90 90),Z1464,Z1464⟩,⟨(R u127 Z2430 127),(R Z5661 u102 102),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3454,(R (R Z6861 u4 4) u68 68),Z3454,Z3454⟩⟩,⟨⟨Z696,(R Z4554 u107 107),Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z5301 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R (R Z5786 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3672,(R Z7073 u80 80),Z3672,Z3672⟩⟩,⟨⟨Z926,Z4714,Z926,Z926⟩,⟨Z1923,(R (R Z5397 u90 90) u114 114),Z1923,Z1923⟩,⟨(R u127 Z2868 127),(R (R Z6022 u4 4) u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3873,Z7503,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z290,Z4225,Z290,Z290⟩,⟨(R u71 Z1167 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,(R (R Z5548 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u127 Z3256 127),(R (R (R Z6781 u4 4) u68 68) u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4387 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),(R Z5224 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2491,(R Z5694 u114 114),Z2491,Z2491⟩,⟨Z3515,(R (R Z6882 u4 4) u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4579 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5329 u90 90) u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2675,Z5819,Z2675,Z2675⟩,⟨Z3735,Z7225,Z3735,Z3735⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),Z4933,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1986 7),(R Z5429 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6358,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4054,(R Z7584 u44 44),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4088 u107 107),(R Z7734 u28 28),(R u65 Z28 65)⟩,⟨Z1077,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1077,Z1077⟩,⟨Z2041,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z2041,Z2041⟩,⟨Z3018,(R Z6587 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4279 u90 90) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R Z5598 u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3327,(R (R Z6809 u4 4) u68 68),Z3327,Z3327⟩⟩,⟨⟨Z625,Z4462,Z625,Z625⟩,⟨(R u127 Z1594 127),(R Z5258 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2550 121),(R Z5734 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,Z6947,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),Z4635,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z5358 u90 90),Z1819,Z1819⟩,⟨Z2744,(R (R Z5863 u56 56) u120 120),Z2744,Z2744⟩,⟨Z3784,Z7336,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u84 84),Z7825,(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5057 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R Z5490 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3106,(R (R (R Z6727 u4 4) u44 44) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1353,Z1353⟩,⟨(R u126 Z2386 126),(R Z5632 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R (R Z6837 u4 4) u68 68),Z3415,Z3415⟩⟩,⟨⟨Z657,(R Z4516 u102 102),Z657,Z657⟩,⟨Z1659,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1659,Z1659⟩,⟨Z2619,(R (R Z5765 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3615,(R Z7012 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z881,(R (R (R Z4681 u56 56) u114 114) u120 120),Z881,Z881⟩,⟨(R Z1869 u68 68),(R Z5380 u90 90),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u62 Z2789 62),(R (R Z5979 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,(R Z7399 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2169,(R (R Z5529 u56 56) u120 120),Z2169,Z2169⟩,⟨(R u126 Z3204 126),(R (R Z6757 u4 4) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z450,(R (R (R Z4358 u56 56) u91 91) u120 120),Z450,Z450⟩,⟨Z1476,(R Z5200 u90 90),Z1476,Z1476⟩,⟨(R u127 Z2441 127),(R (R Z5669 u56 56) u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3469,(R (R Z6866 u4 4) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R Z702 u80 80),Z4559,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1718,(R (R Z5313 u90 90) u91 91),Z1718,Z1718⟩,⟨Z2649,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2649,Z2649⟩,⟨Z3696,(R Z7132 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨Z1931,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2934 57),Z6047,(R u57 Z2934 57),(R u57 Z2934 57)⟩,⟨Z3877,(R Z7512 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4243 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5102 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2279,(R Z5560 u114 114),Z2279,Z2279⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z6787 u4 4) u68 68) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4402,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1542 126),Z5237,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2503 u80 80),(R (R Z5702 u56 56) u120 120),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3522,Z6901,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R Z4591 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5334 u90 90) u114 114),Z1765,Z1765⟩,⟨Z2682,(R (R Z5829 u56 56) u120 120),Z2682,Z2682⟩,⟨Z3741,(R Z7255 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z1046,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5436 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6419,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4060 u90 90),(R Z7614 u44 44),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28651 ok28651)
